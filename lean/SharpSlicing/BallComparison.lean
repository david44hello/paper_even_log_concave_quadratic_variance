-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.BallComparisonCovariance
public import SharpSlicing.BallComparisonPrimitive

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.SmallGain

/-! Section 10, Lemma 10.2. BallNorm proves the BallTheorem5 hypothesis.
All comparisons are first proved for any body satisfying
the radial formula, before invoking the existence result. -/

variable {n : ℕ} {f : Density n} {L : Set (Vec n)}

theorem volume_le_tilted_integral (hn : 1 ≤ n) (hf : Law f) (hL : Body L)
    (h : BallRadii f L) : volume.real L ≤ ∫ x, tiltedProfile f x := by
  have hs := solid_integrable hL
  have hi := tiltedProfile_integrable hf
  rw [← solid_integral hL, polar_formula hn hs, polar_formula hn hi]
  apply integral_mono_ae (rayIntegral_integrable hn hs) (rayIntegral_integrable hn hi)
  filter_upwards [ray_integrable_ae hn hi] with θ hθ
  obtain ⟨R, hR, hmem, he⟩ := h θ
  rw [solid_rayIntegral hn θ hR hmem, div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  exact radius_le_tilted_mass hn hf θ hR he hθ

/-- The volume ratio is bounded by the moment generating function at s₀. -/
theorem volume_comparison (hn : 1 ≤ n) (hf : Law f) (hL : Body L) (h : BallRadii f L) :
    f 0 * volume.real L ≤ avg f (fun x => Real.exp (s₀ n * potential f x)) := by
  refine (mul_le_mul_of_nonneg_left (volume_le_tilted_integral hn hf hL h) hf.pos_zero.le).trans_eq ?_
  rw [← integral_const_mul, avg]
  apply integral_congr_ae
  filter_upwards with x
  rw [tiltedProfile, profile, ← mul_div_assoc, mul_div_cancel₀ _ hf.pos_zero.ne']

theorem gap_comparison (hn : 1 ≤ n) (hf : Law f) (hL : Body L) (h : BallRadii f L) :
    2 * meanV f - ((n:ℝ) + 2) * logMGF f (s₀ n) ≤ gap f - gap (uniform L) := by
  rw [gap_identity hn hf hL h, logMGF]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Real.log_le_log (mul_pos hf.pos_zero hL.vol_pos) (volume_comparison hn hf hL h))
    (by positivity)) _

theorem ball_comparison (ball : BallTheorem5) (hn : 1 ≤ n) (hf : Law f) :
    ∃ L : Set (Vec n), Body L ∧
      2 * meanV f - ((n:ℝ) + 2) * logMGF f (s₀ n) ≤ gap f - gap (uniform L) := by
  obtain ⟨L, hL, h⟩ := ball hn f hf
  exact ⟨L, hL, gap_comparison hn hf hL h⟩

/-- Lemma 10.2 with the argument order of lift_of_estimates. -/
theorem low_variance (ball : BallTheorem5) {n : ℕ} (hn : 1 ≤ n) (f : Density n) (hf : Law f)
    (hv : varV f ≤ meanV f / 64) :
    ∃ L : Set (Vec n), Body L ∧ meanV f / ((n : ℝ) + 3) ≤ gap f - gap (uniform L) :=
  low_variance_of_comparison hn hf hv (ball_comparison ball hn hf)

end SharpSlicing.SmallGain

end
