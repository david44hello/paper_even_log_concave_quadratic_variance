-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationContinuityEnvelope

@[expose] public section
noncomputable section

namespace SharpSlicing.ScalarFluxBounds

open MeasureTheory Filter Set Observation ObservationContinuity
open scoped Topology

variable {n k : ℕ} {f : Density n} {t a : ℝ}

/-! Endpoint decay for the boundary terms of Section 7. -/

theorem envelope_tendsto_zero (hk : 1 ≤ k) (m : ℕ) :
    Tendsto (envelope k m) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : Tendsto (fun a : ℝ => 1+a) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using h0.const_add 1
  have hp : Tendsto (fun a : ℝ => a^k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by omega : k ≠ 0)] using h0.pow k
  have hl : Tendsto (fun a : ℝ => |Real.log a * a^k|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.rpow_natCast, abs_zero] using
      (tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ) < k by exact_mod_cast (show 0 < k by omega))).abs
  have h := (h1.pow m).mul ((((h1.mul hp).add hl).div_const (k.factorial : ℝ)).mul h0.neg.rexp)
  simp only [mul_zero, add_zero, zero_div, zero_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simp only [envelope, logScale, ObservationEnd.gamma_eq k ha.le, abs_mul,
    abs_of_pos (pow_pos ha k)]
  ring

theorem envelope_tendsto_atTop (k m : ℕ) :
    Tendsto (envelope k m) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m+k+1)).const_mul
    ((2:ℝ)^m * 3 / k.factorial)
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop (1:ℝ)] with a ha
  have ha' := zero_lt_one.trans_le ha
  have hs : logScale a ≤ 3*a := by
    rw [logScale, abs_of_nonneg (Real.log_nonneg ha)]
    linarith [Real.log_le_self ha'.le]
  rw [Real.norm_of_nonneg (envelope_nonneg k m ha'), envelope,
    ObservationEnd.gamma_eq k ha'.le]
  calc
    _ ≤ (2*a)^m * (a^k / k.factorial * Real.exp (-a) * (3*a)) := by
      have := logScale_pos ha'
      gcongr
      linarith
    _ = _ := by rw [mul_pow, pow_succ, pow_add]; ring

private theorem weighted_tendsto (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1)
    (m : ℕ) {L : Filter ℝ} (hL : ∀ᶠ a in L, 0 < a)
    (h : Tendsto (envelope k (n+m)) L (𝓝 0)) :
    Tendsto (fun a => (1+a)^m * logScale a * observation f k t a) L (𝓝 0) := by
  have he := h.const_mul (1 * Real.exp 1)
  rw [mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [hL] with a ha
  apply weighted_bound hf hk ht ha zero_le_one
  rw [one_mul, abs_of_nonneg (mul_nonneg (by positivity) (logScale_pos ha).le)]

theorem weighted_tendsto_zero (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (m : ℕ) :
    Tendsto (fun a => (1+a)^m * logScale a * observation f k t a) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  weighted_tendsto hf hk ht m self_mem_nhdsWithin (envelope_tendsto_zero hk _)

theorem weighted_tendsto_atTop (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (m : ℕ) :
    Tendsto (fun a => (1+a)^m * logScale a * observation f k t a) atTop (𝓝 0) :=
  weighted_tendsto hf hk ht m (eventually_gt_atTop _) (envelope_tendsto_atTop _ _)

end SharpSlicing.ScalarFluxBounds

end
