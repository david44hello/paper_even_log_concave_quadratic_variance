-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SignalMoments
public import SharpSlicing.SignalKL

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

/-- Change the reference measure from the common base to the second law.
Positivity of q is only needed almost everywhere under the first law. -/
theorem weighted_llr {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} (hp : Measurable p) (hq : Measurable q) (hq₀ : ∀ x, 0 ≤ q x)
    [IsProbabilityMeasure (weighted μ q)] (hpos : ∀ᵐ x ∂weighted μ p, 0 < q x) :
    weighted μ p ≪ weighted μ q ∧
    llr (weighted μ p) (weighted μ q) =ᵐ[weighted μ p]
      fun x => Real.log (p x) - Real.log (q x) := by
  have hr : Measurable (fun x => ENNReal.ofReal (p x / q x)) := (hp.div hq).ennreal_ofReal
  have he : weighted μ p = (weighted μ q).withDensity (fun x => ENNReal.ofReal (p x / q x)) := by
    rw [weighted, weighted, ← withDensity_mul μ hq.ennreal_ofReal hr]
    apply withDensity_congr_ae
    rw [weighted, ae_withDensity_iff hp.ennreal_ofReal] at hpos
    filter_upwards [hpos] with x hx
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hq₀ x)]
    by_cases h : ENNReal.ofReal (p x) = 0
    · rcases (hq₀ x).eq_or_lt with he | he
      · simp [← he, h]
      · rw [mul_div_cancel₀ _ he.ne']
    · rw [mul_div_cancel₀ _ (hx h).ne']
  have hac : weighted μ p ≪ weighted μ q := he.symm ▸
    (withDensity_absolutelyContinuous (weighted μ q) (fun x => ENNReal.ofReal (p x / q x)))
  have hder : (weighted μ p).rnDeriv (weighted μ q) =ᵐ[weighted μ q]
      fun x => ENNReal.ofReal (p x / q x) := by
    rw [he]
    exact Measure.rnDeriv_withDensity _ hr
  refine ⟨hac, ?_⟩
  filter_upwards [hac.ae_le hder, hpos, pos_weighted μ hp] with x hx hxq hxp
  rw [llr, hx, ENNReal.toReal_ofReal (div_pos hxp hxq).le, Real.log_div hxp.ne' hxq.ne']

/-- A translated Gaussian bounds the small-density part of the entropy. -/
theorem log_integrable {p : ℝ → ℝ} (hm : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (hu : ∀ x, p x ≤ 1) {m : ℝ}
    (hs : Integrable (fun x => (x-m)^2) (weighted volume p)) :
    Integrable (fun x => Real.log (p x)) (weighted volume p) := by
  rw [integrable_weighted hm hp] at hs ⊢
  have he : Integrable (fun x : ℝ => Real.exp (-(x-m)^2)) := by
    simpa only [Function.comp_def, sub_eq_add_neg, neg_one_mul] using
      (measurePreserving_add_right (volume : Measure ℝ) (-m)).integrable_comp_of_integrable
        (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1))
  refine (hs.add he).mono' (hm.log.mul hm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs,
    abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (hp x) (hu x)) (hp x))]
  rcases (hp x).eq_or_lt with hz | hz
  · simpa [← hz] using (Real.exp_pos (-(x-m)^2)).le
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-(x-m)^2)) hz)
  rw [Real.log_div (Real.exp_pos _).ne' hz.ne', Real.log_exp] at h
  have hb := mul_le_mul_of_nonneg_right h hz.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hz.ne'] at hb
  linarith

theorem log_mean {p : ℝ → ℝ} (hm : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (hu : ∀ x, p x ≤ 1) {m : ℝ}
    (hs : Integrable (fun x => (x-m)^2) (weighted volume p)) :
    HasMean (weighted volume p) (fun x => Real.log (p x)) (-entropyR p) := by
  refine ⟨log_integrable hm hp hu hs, ?_⟩
  rw [integral_weighted hm hp, entropyR, neg_neg]
  simp only [mul_comm]

theorem log_noise :
    HasMean noise (fun r => Real.log (gammaDensity 11 r)) (-entropyR (gammaDensity 11)) :=
  log_mean (gamma_meas _) (gamma_nonneg _) (gamma_le_one _) noise_variance.int

variable {n : ℕ} {f : Density n}

theorem log_kernel_joint (hf : Law f) :
    HasMean (joint (input f)) (fun z => Real.log (kernel z)) (-entropyR (gammaDensity 11)) := by
  have := prob_input hf
  apply HasMean.map observe_meas kernel_meas.log
  simpa only [observe, kernel, add_sub_cancel_left] using log_noise.snd (input f)

theorem log_output_joint (hf : Law f) :
    HasMean (joint (input f)) (fun z => Real.log (output (input f) z.2))
      (-entropyR (observation f 11 1)) := by
  have := prob_input hf
  have h : HasMean ((joint (input f)).map Prod.snd)
      (fun a => Real.log (output (input f) a)) (-entropyR (output (input f))) := by
    have hi := (output_variance hf).int
    rw [snd_joint] at hi ⊢
    exact log_mean (output_meas _) (output_nonneg _) (output_le_one _) hi
  rw [← output_input hf]
  have hm := (output_meas (input f)).log.aestronglyMeasurable
    (μ := (joint (input f)).map Prod.snd)
  exact ⟨(integrable_map_measure hm measurable_snd.aemeasurable).mp h.int,
    (integral_map measurable_snd.aemeasurable hm).symm.trans h.eq⟩

theorem joint_llr (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    joint μ ≪ independent μ ∧ llr (joint μ) (independent μ) =ᵐ[joint μ]
      fun z => Real.log (kernel z) - Real.log (output μ z.2) := by
  have hq : ∀ᵐ a ∂(joint μ).map Prod.snd, 0 < output μ a := by
    rw [snd_joint]
    exact pos_weighted _ (output_meas _)
  have hp := ae_of_ae_map measurable_snd.aemeasurable hq
  have : IsProbabilityMeasure (weighted (μ.prod volume) (fun z => output μ z.2)) := by
    rw [← independent_density]
    infer_instance
  rw [joint_density] at hp ⊢
  rw [independent_density]
  exact weighted_llr kernel_meas ((output_meas μ).comp measurable_snd)
    (fun _ => output_nonneg _ _) hp

theorem llr_mean (hf : Law f) : HasMean (joint (input f))
    (llr (joint (input f)) (independent (input f))) (information f 11 1) := by
  have := prob_input hf
  have he := (joint_llr (input f)).2
  have hp := log_kernel_joint hf
  have hq := log_output_joint hf
  refine ⟨(hp.int.sub hq.int).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub hp.int hq.int, hp.eq, hq.eq, information]
  ring

/-- The information in the project is the finite relative entropy of the joint
law of (U,A) against the product of its two marginals. -/
theorem information_eq_klDiv (hf : Law f) :
    information f 11 1 = (klDiv (joint (input f)) (independent (input f))).toReal := by
  have := prob_input hf
  rw [toReal_klDiv_of_measure_eq (joint_llr (input f)).1 (by simp)]
  exact (llr_mean hf).eq.symm

theorem klDiv_finite (hf : Law f) :
    klDiv (joint (input f)) (independent (input f)) ≠ ⊤ := by
  have := prob_input hf
  exact klDiv_ne_top (joint_llr _).1 (llr_mean hf).int

theorem information_nonneg (hf : Law f) : 0 ≤ information f 11 1 := by
  rw [information_eq_klDiv hf]
  exact ENNReal.toReal_nonneg

/-- Exact equality in the extended nonnegative reals, retaining finiteness. -/
theorem klDiv_joint_marginals (hf : Law f) :
    let P := joint (input f)
    klDiv P ((P.map Prod.fst).prod (P.map Prod.snd)) =
      ENNReal.ofReal (information f 11 1) := by
  dsimp only
  rw [← independent_eq, information_eq_klDiv hf, ENNReal.ofReal_toReal (klDiv_finite hf)]

/-- Lemma 10.1 up to the fourth moment and scalar estimates. -/
theorem variance_sq_le_information (hf : Law f) :
    varV f ^ 2 ≤ 2 * (avg f (fun x => centered f x ^ 4) + 24 * varV f + varV f ^ 2) *
      information f 11 1 := by
  have := prob_input hf
  have h := moment_le_klDiv (joint_llr (input f)).1 (llr_mean hf).int
    (test_joint hf).int (test_independent hf).int (test_sq_joint hf).int
    (test_sq_independent hf).int
  rw [(test_joint hf).eq, (test_independent hf).eq, (test_sq_joint hf).eq,
    (test_sq_independent hf).eq, ← information_eq_klDiv hf, sub_zero] at h
  convert h using 1
  ring

end SharpSlicing.Signal

end
