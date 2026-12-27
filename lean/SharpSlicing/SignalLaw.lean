-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.GammaMass
public import SharpSlicing.Transport

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

/-- A real-valued density with respect to a specified reference measure. -/
def weighted {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : α → ℝ) : Measure α :=
  μ.withDensity (fun x => ENNReal.ofReal (p x))

section Weight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}

theorem integral_weighted (hm : Measurable p) (hp : ∀ x, 0 ≤ p x) (g : α → ℝ) :
    (∫ x, g x ∂weighted μ p) = ∫ x, g x * p x ∂μ := by
  rw [weighted, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul, mul_comm]

theorem integrable_weighted (hm : Measurable p) (hp : ∀ x, 0 ≤ p x) {g : α → ℝ} :
    Integrable g (weighted μ p) ↔ Integrable (fun x => g x * p x) μ := by
  rw [weighted, integrable_withDensity_iff hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _)]

theorem prob_weighted (hm : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (h : (∫ x, p x ∂μ) = 1) : IsProbabilityMeasure (weighted μ p) := by
  have he := integral_weighted (μ := μ) hm hp (fun _ => 1)
  simpa only [isProbabilityMeasure_iff_real, integral_const, smul_eq_mul, mul_one,
    one_mul, h] using he

theorem pos_weighted (μ : Measure α) (hm : Measurable p) :
    ∀ᵐ x ∂weighted μ p, 0 < p x := by
  rw [weighted, ae_withDensity_iff hm.ennreal_ofReal]
  exact ae_of_all _ fun _ h => ENNReal.ofReal_pos.mp (pos_of_ne_zero h)

end Weight

/-- The gamma noise has shape 11 + 1 and rate one. -/
def noise : Measure ℝ := weighted volume (gammaDensity 11)

theorem gamma_meas (k : ℕ) : Measurable (gammaDensity k) := measurable_gammaPDFReal _ _

theorem gamma_nonneg (k : ℕ) (x : ℝ) : 0 ≤ gammaDensity k x :=
  gammaPDFReal_nonneg (by positivity) zero_lt_one _

theorem gamma_formula (k : ℕ) (x : ℝ) :
    gammaDensity k x = if 0 ≤ x then x ^ k / k.factorial * Real.exp (-x) else 0 := by
  simp only [gammaDensity, gammaPDFReal, Real.one_rpow, Real.Gamma_nat_eq_factorial,
    add_sub_cancel_right, Real.rpow_natCast, one_mul, div_eq_mul_inv]
  ring_nf

theorem gamma_le_one (k : ℕ) (x : ℝ) : gammaDensity k x ≤ 1 := by
  rw [gamma_formula]
  split_ifs with hx
  · rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr (Real.pow_div_factorial_le_exp x hx k)
  · exact zero_le_one

instance prob_noise : IsProbabilityMeasure noise :=
  prob_weighted (gamma_meas _) (gamma_nonneg _) (gamma_mass _)

/-- The potential can have atoms. Its law is used directly as the first factor. -/
def input {n : ℕ} (f : Density n) : Measure ℝ := (densityMeasure f).map (potential f)

theorem prob_input {n : ℕ} {f : Density n} (hf : Law f) : IsProbabilityMeasure (input f) := by
  have : IsProbabilityMeasure (densityMeasure f) :=
    prob_weighted hf.upper.measurable hf.nonneg hf.mass
  unfold input
  infer_instance

theorem integral_input {n : ℕ} {f : Density n} (hf : Law f) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ u, g u ∂input f) = avg f (fun x => g (potential f x)) := by
  have hm : Measurable (potential f) := measurable_const.sub hf.upper.measurable.log
  rw [input, integral_map hm.aemeasurable hg.aestronglyMeasurable]
  exact integral_weighted hf.upper.measurable hf.nonneg _

theorem integrable_input {n : ℕ} {f : Density n} (hf : Law f) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable g (input f) ↔ Integrable (fun x => g (potential f x) * f x) := by
  have hm : Measurable (potential f) := measurable_const.sub hf.upper.measurable.log
  rw [input, integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable]
  exact integrable_weighted hf.upper.measurable hf.nonneg

def observe (z : ℝ × ℝ) : ℝ × ℝ := (z.1, z.1 + z.2)

theorem observe_meas : Measurable observe := by unfold observe; fun_prop

/-- Law of (U,U+R) where U has law μ and R is independent gamma noise. -/
def joint (μ : Measure ℝ) := (μ.prod noise).map observe

/-- Product of the two marginal laws. -/
def independent (μ : Measure ℝ) := μ.prod ((joint μ).map Prod.snd)

def kernel (z : ℝ × ℝ) : ℝ := gammaDensity 11 (z.2 - z.1)

def output (μ : Measure ℝ) (a : ℝ) : ℝ := ∫ u, kernel (u,a) ∂μ

theorem kernel_meas : Measurable kernel :=
  (gamma_meas 11).comp (measurable_snd.sub measurable_fst)

theorem kernel_nonneg (z : ℝ × ℝ) : 0 ≤ kernel z := gamma_nonneg _ _

theorem output_input {n : ℕ} {f : Density n} (hf : Law f) :
    output (input f) = observation f 11 1 := by
  funext a
  unfold output observation
  rw [integral_input hf (g := fun u => kernel (u,a))
    (kernel_meas.comp (measurable_id.prodMk measurable_const))]
  simp only [kernel, one_mul]

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

instance prob_joint : IsProbabilityMeasure (joint μ) := by unfold joint; infer_instance

instance prob_independent : IsProbabilityMeasure (independent μ) := by
  unfold independent
  infer_instance

omit [IsProbabilityMeasure μ] in
theorem fst_joint : (joint μ).map Prod.fst = μ := by
  rw [joint, Measure.map_map measurable_fst observe_meas]
  change (μ.prod noise).map Prod.fst = μ
  simp

omit [IsProbabilityMeasure μ] in
theorem independent_eq : independent μ =
    ((joint μ).map Prod.fst).prod ((joint μ).map Prod.snd) := by
  rw [fst_joint]
  rfl

theorem output_meas : Measurable (output μ) :=
  kernel_meas.stronglyMeasurable.integral_prod_left'.measurable

omit [IsProbabilityMeasure μ] in
theorem output_nonneg (a : ℝ) : 0 ≤ output μ a :=
  integral_nonneg fun _ => kernel_nonneg _

theorem output_le_one (a : ℝ) : output μ a ≤ 1 := by
  simpa [output] using integral_mono_of_nonneg (μ := μ) (f := fun u => kernel (u,a))
    (ae_of_all _ fun _ => kernel_nonneg _) (integrable_const (1:ℝ))
    (ae_of_all _ fun _ => gamma_le_one _ _)

theorem int_kernel (a : ℝ) : Integrable (fun u => kernel (u,a)) μ := by
  refine (integrable_const (μ := μ) (1:ℝ)).mono'
    (kernel_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  exact ae_of_all _ fun u => by
    rw [Real.norm_of_nonneg (kernel_nonneg _)]
    exact gamma_le_one _ _

/-- The shear sends the independent noise density to the translated density. -/
theorem joint_density : joint μ = weighted (μ.prod volume) kernel := by
  have hs : MeasurePreserving observe (μ.prod volume) (μ.prod volume) :=
    measurePreserving_prod_add μ volume
  unfold joint noise weighted
  rw [prod_withDensity_right (gamma_meas 11).ennreal_ofReal]
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ observe_meas, lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (gammaDensity 11 z.2)) from
      (gamma_meas 11).ennreal_ofReal.comp measurable_snd)
    (show Measurable (fun z => φ (observe z)) from hφ.comp observe_meas),
    lintegral_withDensity_eq_lintegral_mul _ kernel_meas.ennreal_ofReal hφ]
  conv_rhs => rw [← hs.map_eq, lintegral_map (kernel_meas.ennreal_ofReal.mul hφ) observe_meas]
  simp only [Pi.mul_apply, observe, kernel, add_sub_cancel_left]

theorem snd_joint : (joint μ).map Prod.snd = weighted volume (output μ) := by
  rw [joint_density]
  unfold weighted
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hm : Measurable (fun z : ℝ × ℝ => φ z.2) := hφ.comp measurable_snd
  rw [lintegral_map hφ measurable_snd, lintegral_withDensity_eq_lintegral_mul _
    kernel_meas.ennreal_ofReal hm,
    lintegral_withDensity_eq_lintegral_mul _ (output_meas μ).ennreal_ofReal hφ,
    lintegral_prod_symm' _ (kernel_meas.ennreal_ofReal.mul hm)]
  refine lintegral_congr fun a => ?_
  simp only [Pi.mul_apply, output]
  rw [ofReal_integral_eq_lintegral_ofReal (int_kernel μ a)
    (ae_of_all _ fun _ => kernel_nonneg _), lintegral_mul_const _ (by
      exact kernel_meas.ennreal_ofReal.comp (measurable_id.prodMk measurable_const))]

theorem independent_density :
    independent μ = weighted (μ.prod volume) (fun z => output μ z.2) := by
  rw [independent, snd_joint, weighted, prod_withDensity_right (output_meas μ).ennreal_ofReal]
  rfl

end SharpSlicing.Signal

end
