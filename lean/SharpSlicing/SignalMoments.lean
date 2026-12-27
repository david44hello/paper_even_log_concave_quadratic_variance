-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SignalLaw
public import SharpSlicing.Moments

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

/-- Pair each exact expectation with its integrability justification. -/
structure HasMean {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ) (m : ℝ) : Prop where
  int : Integrable g μ
  eq : (∫ x, g x ∂μ) = m

namespace HasMean

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {g h : α → ℝ} {k : β → ℝ} {a b : ℝ}

theorem congr (hg : HasMean μ g a) (he : ∀ x, g x = h x) (hab : a = b) : HasMean μ h b :=
  hab ▸ funext he ▸ hg

theorem add (hg : HasMean μ g a) (hh : HasMean μ h b) :
    HasMean μ (fun x => g x + h x) (a+b) :=
  ⟨hg.int.add hh.int, by rw [integral_add hg.int hh.int, hg.eq, hh.eq]⟩

theorem scale (hg : HasMean μ g a) (c : ℝ) :
    HasMean μ (fun x => c * g x) (c*a) :=
  ⟨hg.int.const_mul _, by rw [integral_const_mul, hg.eq]⟩

theorem const (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) :
    HasMean μ (fun _ => c) c := ⟨integrable_const _, by simp⟩

theorem prod [SFinite μ] [SFinite ν] (hg : HasMean μ g a) (hk : HasMean ν k b) :
    HasMean (μ.prod ν) (fun z => g z.1 * k z.2) (a*b) :=
  ⟨hg.int.mul_prod hk.int, by rw [integral_prod_mul, hg.eq, hk.eq]⟩

theorem fst [SFinite μ] (hg : HasMean μ g a) (ν : Measure β) [IsProbabilityMeasure ν] :
    HasMean (μ.prod ν) (fun z => g z.1) a :=
  (hg.prod (const ν 1)).congr (fun _ => mul_one _) (mul_one _)

theorem snd (hk : HasMean ν k b) (μ : Measure α) [IsProbabilityMeasure μ] [SFinite ν] :
    HasMean (μ.prod ν) (fun z => k z.2) b :=
  ((const μ 1).prod hk).congr (fun _ => one_mul _) (one_mul _)

theorem map {T : α → β} (hT : Measurable T) (hk : Measurable k)
    (hg : HasMean μ (fun x => k (T x)) a) : HasMean (μ.map T) k a :=
  ⟨(integrable_map_measure hk.aestronglyMeasurable hT.aemeasurable).mpr hg.int,
    (integral_map hT.aemeasurable hk.aestronglyMeasurable).trans hg.eq⟩

end HasMean

/-- The raw noise moments follow by shifting the shape once and twice. -/
theorem noise_first : HasMean noise (fun r => r) 12 := by
  have h : (∫ r, r ∂noise) = 12 := by
    rw [noise, integral_weighted (gamma_meas _) (gamma_nonneg _)]
    have he : (fun r => r * gammaDensity 11 r) = fun r => 12 * gammaDensity 12 r := by
      funext r
      rw [gamma_formula, gamma_formula]
      split_ifs <;> norm_num [Nat.factorial]
      ring
    rw [he, integral_const_mul, gamma_mass, mul_one]
  exact ⟨Integrable.of_integral_ne_zero (h.trans_ne (by norm_num)), h⟩

theorem noise_second : HasMean noise (fun r => r ^ 2) 156 := by
  have h : (∫ r, r ^ 2 ∂noise) = 156 := by
    rw [noise, integral_weighted (gamma_meas _) (gamma_nonneg _)]
    have he : (fun r => r ^ 2 * gammaDensity 11 r) = fun r => 156 * gammaDensity 13 r := by
      funext r
      rw [gamma_formula, gamma_formula]
      split_ifs <;> norm_num [Nat.factorial]
      ring
    rw [he, integral_const_mul, gamma_mass, mul_one]
  exact ⟨Integrable.of_integral_ne_zero (h.trans_ne (by norm_num)), h⟩

theorem noise_centered : HasMean noise (fun r => r - 12) 0 :=
  (noise_first.add (HasMean.const noise (-12))).congr (by intro r; ring) (by norm_num)

theorem noise_variance : HasMean noise (fun r => (r - 12)^2) 12 :=
  ((noise_second.add (noise_first.scale (-24))).add (HasMean.const noise 144)).congr
    (by intro r; ring) (by norm_num)

variable {n : ℕ} {f : Density n}

theorem input_first (hf : Law f) : HasMean (input f) (fun u => u) (meanV f) :=
  ⟨(integrable_input hf measurable_id').mpr hf.first_integrable, integral_input hf measurable_id'⟩

theorem input_centered (hf : Law f) : HasMean (input f) (fun u => u - meanV f) 0 := by
  have := prob_input hf
  exact ((input_first hf).add (HasMean.const (input f) (-(meanV f)))).congr
    (fun _ => (sub_eq_add_neg _ _).symm) (by ring)

theorem input_centered_pow (hf : Law f) (k : ℕ) :
    HasMean (input f) (fun u => (u - meanV f)^k) (avg f (fun x => centered f x ^ k)) := by
  have hm : Measurable (fun u : ℝ => (u - meanV f)^k) := by fun_prop
  constructor
  · rw [integrable_input hf hm]
    refine (hf.int_centered_pow k).mono' (((hm.comp
      (show Measurable (potential f) from measurable_const.sub hf.upper.measurable.log)).mul
        hf.upper.measurable).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hf.nonneg x), hf.centered_eq,
      le_refl]
  · rw [integral_input hf hm]
    simp only [hf.centered_eq]

theorem input_variance (hf : Law f) :
    HasMean (input f) (fun u => (u - meanV f)^2) (varV f) := by
  rw [← hf.centered_second]
  exact input_centered_pow hf 2

theorem output_first (hf : Law f) :
    HasMean ((joint (input f)).map Prod.snd) (fun a => a) (meanV f + 12) := by
  have := prob_input hf
  apply HasMean.map measurable_snd measurable_id'
  apply HasMean.map observe_meas (show Measurable (fun z : ℝ × ℝ => z.2) from measurable_snd)
  exact ((input_first hf).fst noise).add (noise_first.snd (input f))

theorem output_variance (hf : Law f) :
    HasMean ((joint (input f)).map Prod.snd)
      (fun a => (a - (meanV f + 12))^2) (varV f + 12) := by
  have := prob_input hf
  apply HasMean.map measurable_snd (by fun_prop)
  apply HasMean.map observe_meas (by fun_prop)
  exact ((((input_variance hf).fst noise).add
    (((input_centered hf).prod noise_centered).scale 2)).add
      (noise_variance.snd (input f))).congr (by intro z; unfold observe; dsimp; ring) (by ring)

/-- Test of dependence between U and A. -/
def test (f : Density n) (z : ℝ × ℝ) : ℝ := (z.1 - meanV f) * (z.2 - (meanV f + 12))

theorem test_joint (hf : Law f) :
    HasMean (joint (input f)) (test f) (varV f) := by
  have := prob_input hf
  apply HasMean.map observe_meas (by unfold test; fun_prop)
  exact (((input_variance hf).fst noise).add ((input_centered hf).prod noise_centered)).congr
    (by intro z; simp only [observe, test]; ring) (by ring)

theorem test_independent (hf : Law f) :
    HasMean (independent (input f)) (test f) 0 := by
  have := prob_input hf
  have hm := output_first hf
  exact ((input_centered hf).prod
    (hm.add (HasMean.const _ (-(meanV f + 12))))).congr
      (by intro z; simp only [test, sub_eq_add_neg]) (by ring)

theorem test_sq_joint (hf : Law f) :
    HasMean (joint (input f)) (fun z => test f z ^ 2)
      (avg f (fun x => centered f x ^ 4) + 12 * varV f) := by
  have := prob_input hf
  apply HasMean.map observe_meas (by unfold test; fun_prop)
  exact ((((input_centered_pow hf 4).fst noise).add
    (((input_centered_pow hf 3).prod noise_centered).scale 2)).add
      ((input_variance hf).prod noise_variance)).congr
        (by intro z; simp only [observe, test]; ring) (by ring)

theorem test_sq_independent (hf : Law f) :
    HasMean (independent (input f)) (fun z => test f z ^ 2)
      (varV f * (varV f + 12)) := by
  have := prob_input hf
  exact ((input_variance hf).prod (output_variance hf)).congr
    (by intro z; simp only [test, mul_pow]) rfl

end SharpSlicing.Signal

end
