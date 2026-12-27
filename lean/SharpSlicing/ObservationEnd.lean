-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationEndBounds

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open SharpSlicing.Observation

namespace SharpSlicing.ObservationEnd

/-! Section 7. The covariance blocks come from the vertical cube
sections. The entropy chain rule uses translation in the noise coordinate.
The logarithmic bounds at this endpoint only require second moments and
a dimension-dependent volume bound after whitening. -/

variable {n k : ℕ} {f : Density n}

/-- Expected gap of the actual uniform fiber. The constant term comes from
the vertical covariance factor 1/3 and the full dimension n+k. -/
theorem expected_gap_formula (hf : Law f) (hk : 1 ≤ k) :
    IntegrableOn (fun a => gap (uniform (fiber f k a)) * observation f k 1 a) (Ioi 0) ∧
    expectedGap f k =
      2 * (entropy f - information f k 1 +
        k * (Real.log 2 + ∫ r, Real.log r * gammaDensity k r)) -
      horizontal f k 1 - k * vertical f k 1 +
      (k * Real.log 3 - (n+k:ℕ) * Real.log 12) := by
  let d := observation f k 1
  let H := fun a => Real.log (cov (cond f k 1 a)).det * d a
  let V := fun a => Real.log (widthSecond f k 1 a) * d a
  let E := fun a => entropy (uniform (fiber f k a)) * d a
  let c := k * Real.log 3 - (n+k:ℕ) * Real.log 12
  have hd : IntegrableOn d (Ioi 0) := (density_int hf k).integrableOn
  have hH : IntegrableOn H (Ioi 0) := (block_log_int hf hk).1
  have hV : IntegrableOn V (Ioi 0) := (block_log_int hf hk).2
  have hE : IntegrableOn E (Ioi 0) := (expected_fiber_entropy hf hk).1
  have ha : IntegrableOn (fun a => 2 * E a - H a) (Ioi 0) := (hE.const_mul 2).sub hH
  have hb : IntegrableOn (fun a => 2 * E a - H a - k * V a) (Ioi 0) :=
    ha.sub (hV.const_mul (k:ℝ))
  have he : EqOn (fun a => gap (uniform (fiber f k a)) * observation f k 1 a)
      (fun a => 2 * E a - H a - k * V a + c * d a) (Ioi 0) := by
    intro a h
    dsimp only [gap, phi, E, H, V, d, c]
    rw [log_cov_det hf hk h]
    ring
  refine ⟨(hb.add (hd.const_mul c)).congr_fun he.symm measurableSet_Ioi, ?_⟩
  rw [expectedGap, setIntegral_congr_fun measurableSet_Ioi he, integral_add hb (hd.const_mul c),
    integral_sub ha (hV.const_mul _), integral_sub (hE.const_mul _) hH,
    integral_const_mul, integral_const_mul, integral_const_mul]
  unfold E d
  rw [(expected_fiber_entropy hf hk).2, observation_mass hf k zero_le_one, mul_one]
  rfl

/-- Section 7, equation (pathend). No chain-rule, moment, or integrability
premises remain. This also applies in the positive dimensions below k = 3. -/
theorem flow_one (hf : Law f) (hk : 1 ≤ k) :
    flow f k 1 = gap f - expectedGap f k := by
  have h12 : Real.log 12 = Real.log 3 + 2 * Real.log 2 := by
    rw [show (12:ℝ) = 3 * 2^2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Nat.cast_ofNat]
  rw [flow, gap, phi, (expected_gap_formula hf hk).2, Nat.cast_add, h12]
  ring

end SharpSlicing.ObservationEnd

end
