-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SmallGainTest

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.SmallGain

/-! The analytic part of Lemma 10.2. All moment and differential estimates below
follow from Law in positive dimension. The only input to the final implication is
the comparison with a body, which is separate from the log-MGF estimate. -/

variable {n : ℕ} {f : Density n} {t : ℝ}

theorem logMGF_deriv (hf : Law f) (ht : t < 1) :
    deriv (logMGF f) t = tiltedMean f t :=
  (logMGF_hasDerivAt hf ht).deriv

theorem logMGF_second (hf : Law f) (ht : t < 1) :
    deriv (deriv (logMGF f)) t = tiltedVariance f t := by
  have he : deriv (logMGF f) =ᶠ[𝓝 t] tiltedMean f := by
    filter_upwards [gt_mem_nhds ht] with s hs using logMGF_deriv hf hs
  exact he.deriv_eq.trans (tiltedMean_hasDerivAt hf ht).deriv

theorem logMGF_third (hf : Law f) (ht : t < 1) :
    deriv (deriv (deriv (logMGF f))) t = tiltedThird f t := by
  have he : deriv (deriv (logMGF f)) =ᶠ[𝓝 t] tiltedVariance f := by
    filter_upwards [gt_mem_nhds ht] with s hs using logMGF_second hf hs
  exact he.deriv_eq.trans (tiltedVariance_hasDerivAt hf ht).deriv

/-- The differential inequality on the full half-line t < 1. -/
theorem logMGF_third_le (hn : 1 ≤ n) (hf : Law f) (ht : t < 1) :
    deriv (deriv (deriv (logMGF f))) t ≤
      (((n : ℝ) + 2) / (1 - t) - deriv (logMGF f) t) * deriv (deriv (logMGF f)) t := by
  rw [logMGF_third hf ht, logMGF_deriv hf ht, logMGF_second hf ht]
  exact third_le_of_cross hf ht (cross_le hn (law_power hf (sub_pos.mpr ht)).2)

theorem differentialData (hn : 1 ≤ n) (hf : Law f) :
    DifferentialData n (logMGF f) (tiltedMean f) (tiltedVariance f) (meanV f) (varV f) :=
  differentialData_of_cross hf fun _ ht =>
    cross_le hn (law_power hf (sub_pos.mpr (ht.2.trans_lt (s₀_lt_one n)))).2

theorem logMGF_second_le (hn : 1 ≤ n) (hf : Law f) (ht : t ∈ Icc 0 (s₀ n)) :
    deriv (deriv (logMGF f)) t ≤ 32 * varV f := by
  rw [logMGF_second hf (ht.2.trans_lt (s₀_lt_one n))]
  exact (differentialData hn hf).second_le ht

theorem logMGF_upper (hn : 1 ≤ n) (hf : Law f) (ht : t ∈ Icc 0 (s₀ n)) :
    logMGF f t ≤ meanV f * t + 16 * varV f * t ^ 2 :=
  (differentialData hn hf).upper ht

/-- The lower bound on the comparison expression, independent of the body. -/
theorem logMGF_gain (hn : 1 ≤ n) (hf : Law f) (hv : varV f ≤ meanV f / 64) :
    meanV f / ((n : ℝ) + 3) ≤ 2 * meanV f - ((n : ℝ) + 2) * logMGF f (s₀ n) :=
  (differentialData hn hf).gain hv

/-- The low-variance input to lift_of_estimates, conditional only on the body
comparison of Lemma 10.2 for this density. -/
theorem low_variance_of_comparison (hn : 1 ≤ n) (hf : Law f) (hv : varV f ≤ meanV f / 64)
    (hcomp : ∃ L : Set (Vec n), Body L ∧
      2 * meanV f - ((n : ℝ) + 2) * logMGF f (s₀ n) ≤ gap f - gap (uniform L)) :
    ∃ L : Set (Vec n), Body L ∧ meanV f / ((n : ℝ) + 3) ≤ gap f - gap (uniform L) := by
  obtain ⟨L, hL, h⟩ := hcomp
  exact ⟨L, hL, (logMGF_gain hn hf hv).trans h⟩

end SharpSlicing.SmallGain

end
