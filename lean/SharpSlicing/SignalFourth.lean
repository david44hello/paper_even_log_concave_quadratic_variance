-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SignalFourthLayer

/-!
## The fourth moment and the unconditional signal bound

Use exponential noise at all variances. Its upper tail is the sum of the
strict input tail and the noisy density. The increasing hazard thus transfers
geometric decay to the input even in the presence of an atom. For the lower
tail use log-concavity of the strict distribution function. At twice the
radius, doubling the distance decreases the tail by a factor of at least 32.
This absorbs the factor 16 from fourth powers in the layer cake bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

theorem expDensity_input {n : ℕ} {f : Density n} (hf : Law f) :
    expDensity (input f) = observation f 0 1 := by
  funext s
  unfold expDensity observation
  rw [integral_input hf (g := fun u => gammaDensity 0 (s-u))
    ((gamma_meas _).comp (measurable_const.sub measurable_id'))]
  simp only [one_mul]

theorem geometric_tail {n : ℕ} {f : Density n} (hf : Law f) {t : ℝ}
    (ht : 2 * tailRadius (varV f) ≤ t) :
    32 * (input f).real {u | 2*t < |u - meanV f|} ≤
      (input f).real {u | t < |u - meanV f|} := by
  have := prob_input hf
  exact double_tail (input_lower_shape hf) (expDensity_shape hf) (input_variance hf)
    (tailRadius_le hf.var_nonneg) (by rw [tailRadius_sq hf.var_nonneg]; linarith) ht

/-- Section 10, equation (fourth). A single scale sqrt(1+v) and a geometric
tail contraction suffice in every variance regime. -/
theorem fourth_moment {n : ℕ} {f : Density n} (hf : Law f) :
    avg f (fun x => centered f x ^ 4) ≤ 32768 * varV f * (1 + varV f) := by
  have := prob_input hf
  have h := fourth_of_double_tail (input_variance hf) (input_centered_pow hf 4).int
    (R := tailRadius (varV f)) (fun _ ht => geometric_tail hf ht)
  rw [(input_centered_pow hf 4).eq, tailRadius_sq hf.var_nonneg] at h
  linarith only [h]

/-- Lemma 10.1 pointwise, with an explicit uniform positive constant. -/
theorem signal_pointwise {n : ℕ} {f : Density n} (hf : Law f) :
    signalConstant 32768 entropyConstant 0 * Real.log (1 + varV f) ≤ information f 11 1 :=
  signal_of_fourth hf (fourth_moment hf)

/-- Unconditional Lemma 10.1, in the exact form needed by lift_of_estimates. -/
theorem signal_unconditional :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f →
      c * Real.log (1 + varV f) ≤ information f 11 1 :=
  signal (C := 32768) (fun {_} _ _ hf => fourth_moment hf)

end SharpSlicing.Signal

end
