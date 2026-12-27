-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SignalObservation

/-!
## The signal bound in Lemma 10.1

`signal` takes just the uniform fourth moment estimate from the first part of
the lemma. `variance_sq_le_information` is the moment comparison before that
input. `information_entropy_lower` gives the other estimate for all variances.
The proof uses the true law of (U,A), so it allows atoms in the potential.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

/-- The constant does not depend on the dimension or on the particular law.
T is an optional threshold for the entropy estimate. -/
def signalConstant (C D T : ℝ) : ℝ :=
  min (1/4) (2 * (|C| + 24) * (1 + max T (Real.exp (4*D))))⁻¹

theorem signalConstant_pos (C D T : ℝ) : 0 < signalConstant C D T := by
  unfold signalConstant
  have : 0 < max T (Real.exp (4*D)) := lt_max_of_lt_right (Real.exp_pos _)
  exact lt_min (by norm_num) (by positivity)

/-- This estimate includes the degenerate case v = 0. -/
theorem small_variance {v w I C : ℝ} (hv : 0 ≤ v) (hI : 0 ≤ I)
    (hw : w ≤ C * v * (1 + v))
    (h : v^2 ≤ 2 * (w + 24 * v + v^2) * I) :
    v ≤ 2 * (|C| + 24) * (1 + v) * I := by
  rcases hv.eq_or_lt with hv | hv
  · rw [← hv]
    positivity
  have hC : w ≤ |C| * v * (1 + v) := hw.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hv.le)
      (by positivity))
  have hle : 2 * (w + 24*v + v^2) ≤ 2 * (|C| + 24) * (1 + v) * v := by
    nlinarith only [hC, sq_nonneg v]
  apply le_of_mul_le_mul_right _ hv
  calc
    v * v = v^2 := (sq v).symm
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_right hle hI)
    _ = _ := by ring

/-- Combine the Hellinger estimate on a bounded interval with the large variance
entropy bound, keeping all constants uniform. -/
theorem scalar_signal {v I C D T : ℝ} (hv : 0 ≤ v) (hI : 0 ≤ I)
    (hsmall : v ≤ 2 * (|C| + 24) * (1+v) * I)
    (hlarge : T ≤ v → Real.log (v+12) / 2 - D ≤ I) :
    signalConstant C D T * Real.log (1+v) ≤ I := by
  have hlog := Real.log_nonneg (show 1 ≤ 1 + v by linarith)
  rcases le_total v (max T (Real.exp (4*D))) with h | h
  · let B := 2 * (|C| + 24) * (1 + max T (Real.exp (4*D)))
    have hB : 0 < B := by unfold B; have := hv.trans h; positivity
    have hlogv : Real.log (1+v) ≤ v := by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+v)]
    calc
      _ ≤ B⁻¹ * Real.log (1+v) := mul_le_mul_of_nonneg_right (min_le_right _ _) hlog
      _ ≤ I := by
        rw [inv_mul_le_iff₀ hB]
        refine hlogv.trans (hsmall.trans ?_)
        unfold B
        gcongr
  · obtain ⟨hT, he⟩ := max_le_iff.mp h
    have hD : 4 * D ≤ Real.log (1+v) := by
      rw [← Real.exp_le_exp, Real.exp_log (by positivity : 0 < 1+v)]
      linarith only [he]
    have hm := Real.log_le_log (by positivity : 0 < 1+v) (show 1+v ≤ v+12 by linarith)
    exact (mul_le_mul_of_nonneg_right (min_le_left (1/4:ℝ) _) hlog).trans
      (by linarith only [hm, hD, hlarge hT])

theorem signal_of_bounds {n : ℕ} {f : Density n} (hf : Law f) {C D T : ℝ}
    (hfourth : avg f (fun x => centered f x ^ 4) ≤ C * varV f * (1 + varV f))
    (hlarge : T ≤ varV f → Real.log (varV f + 12) / 2 - D ≤ information f 11 1) :
    signalConstant C D T * Real.log (1 + varV f) ≤ information f 11 1 :=
  scalar_signal hf.var_nonneg (information_nonneg hf)
    (small_variance hf.var_nonneg (information_nonneg hf) hfourth
      (variance_sq_le_information hf)) hlarge

/-- The rational lower bound alone does not use log-concavity of the observation. -/
theorem information_fraction {n : ℕ} {f : Density n} (hf : Law f) {C : ℝ}
    (hfourth : avg f (fun x => centered f x ^ 4) ≤ C * varV f * (1 + varV f)) :
    varV f / (2 * (|C| + 24) * (1 + varV f)) ≤ information f 11 1 := by
  have hv := hf.var_nonneg
  rw [div_le_iff₀ (by positivity), mul_comm (information f 11 1)]
  exact small_variance hv (information_nonneg hf) hfourth (variance_sq_le_information hf)

/-- Pointwise form with the same explicit constant for every law. -/
theorem signal_of_fourth {n : ℕ} {f : Density n} (hf : Law f) {C : ℝ}
    (hfourth : avg f (fun x => centered f x ^ 4) ≤ C * varV f * (1 + varV f)) :
    signalConstant C entropyConstant 0 * Real.log (1 + varV f) ≤ information f 11 1 :=
  signal_of_bounds hf hfourth (fun _ => information_entropy_lower hf)

/-- Lemma 10.1 in the form consumed by lift_of_estimates. The two hypotheses
are the fourth moment and large variance entropy steps of the paper. -/
theorem signal_of_estimates {C D T : ℝ}
    (hfourth : ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f →
      avg f (fun x => centered f x ^ 4) ≤ C * varV f * (1 + varV f))
    (hlarge : ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f → T ≤ varV f →
      Real.log (varV f + 12) / 2 - D ≤ information f 11 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f →
      c * Real.log (1 + varV f) ≤ information f 11 1 :=
  ⟨_, signalConstant_pos C D T, fun {_} hn f hf =>
    signal_of_bounds hf (hfourth hn f hf) (hlarge hn f hf)⟩

/-- Lemma 10.1 with the fourth moment step of Section 10 as the only remaining input. -/
theorem signal {C : ℝ}
    (hfourth : ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f →
      avg f (fun x => centered f x ^ 4) ≤ C * varV f * (1 + varV f)) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f →
      c * Real.log (1 + varV f) ≤ information f 11 1 :=
  ⟨_, signalConstant_pos C entropyConstant 0, fun {_} hn f hf =>
    signal_of_fourth hf (hfourth hn f hf)⟩

end SharpSlicing.Signal

end
