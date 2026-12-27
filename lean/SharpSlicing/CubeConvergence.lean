-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.CubeConvergenceMoments
public import SharpSlicing.ObservationEndMoments

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.CubeConvergence

variable {n k : ℕ} {f : Density n}

open Observation ObservationEnd

/-- Translate the potential based at the mode to the actual logarithm of the density. -/
def level (f : Density n) (k : ℕ) := (k : ℝ) + Real.log (f 0)

theorem cubeFiber_eq (f : Density n) (k : ℕ) :
    Published.cubeFiber f k = fiber f k (level f k) := by
  ext z
  simp only [Published.cubeFiber, fiber, mem_ofPred_eq, potential, level]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  constructor <;> intro h <;> linarith

theorem eventually_level_pos (f : Density n) : ∀ᶠ k in atTop, 0 < level f k := by
  have h : ∀ᶠ k : ℕ in atTop, -Real.log (f 0) < (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [h] with k hk
  unfold level
  linarith

theorem residual_eq (f : Density n) (k : ℕ) (x : Vec n) :
    residual f 1 (level f k) x = (k : ℝ) + Real.log (f x) := by
  unfold Observation.residual level potential
  ring

theorem sectionMass_eq (f : Density n) (hk : 1 ≤ k) (x : Vec n) :
    sectionMass f k (level f k) x =
      (2 * (k : ℝ)) ^ k * weight f k x / volume.real (fiber f k (level f k)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : max ((k : ℝ) + Real.log (f x)) 0 = (k : ℝ) * max (1 + Real.log (f x) / k) 0 := by
    rw [mul_max_of_nonneg _ _ hk'.le, mul_add, mul_one, mul_div_cancel₀ _ hk'.ne', mul_zero]
  by_cases hx : 0 < f x
  · rw [sectionMass, sectionHeight, weight, ite_eq_left hx, ite_eq_left hx, residual_eq, hb,
      ← mul_assoc, mul_pow (2 * (k : ℝ)), ← div_eq_mul_inv]
  · simp [sectionMass, sectionHeight, weight, hx]

theorem volume_formula (hf : Law f) (hk : 1 ≤ k) (ha : 0 < level f k) :
    volume.real (fiber f k (level f k)) = (2 * (k : ℝ)) ^ k * mass f k := by
  have h := section_total hf hk ha
  simp_rw [sectionMass_eq f hk, integral_div, integral_const_mul] at h
  exact ((div_eq_one_iff_eq (fiber_body hf hk ha).vol_pos.ne').mp h).symm

theorem cond_eq (hf : Law f) (hk : 1 ≤ k) (ha : 0 < level f k) :
    Observation.cond f k 1 (level f k) = normalized f k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  funext x
  rw [cond_eq_section hf hk ha, sectionMass_eq f hk, volume_formula hf hk ha,
    mul_div_mul_left _ _ (by positivity : (2 * (k : ℝ)) ^ k ≠ 0)]
  rfl

theorem widthSecond_eq (hf : Law f) (hk : 1 ≤ k) (ha : 0 < level f k) :
    widthSecond f k 1 (level f k) = (k : ℝ) ^ 2 * widthRatio f k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm := cond_mass hf hk ha
  rw [cond_eq hf hk ha] at hm
  have hi₀ : Integrable (normalized f k) :=
    Affine.integrable_of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hi₁ := integrable_normalized hf hk hf.upper.measurable.log (integrable_log hf)
  have hi₂ := integrable_normalized hf hk (hf.upper.measurable.log.pow_const 2)
    (integrable_log_sq hf)
  have he (x : Vec n) : residual f 1 (level f k) x ^ 2 * normalized f k x =
      (k : ℝ) ^ 2 * normalized f k x +
      (2 * k) * (Real.log (f x) * normalized f k x) +
      Real.log (f x) ^ 2 * normalized f k x := by
    rw [residual_eq]
    ring
  rw [widthSecond, cond_eq hf hk ha, widthRatio]
  simp only [avg, he]
  have hi₀₁ : Integrable (fun x => (k : ℝ) ^ 2 * normalized f k x +
      (2 * k) * (Real.log (f x) * normalized f k x)) :=
    (hi₀.const_mul ((k : ℝ) ^ 2)).add (hi₁.const_mul (2 * (k : ℝ)))
  rw [integral_add hi₀₁ hi₂,
    integral_add (hi₀.const_mul _) (hi₁.const_mul _), integral_const_mul, integral_const_mul, hm]
  field_simp
  ring

theorem cube_volume (hf : Law f) (hk : 1 ≤ k) (ha : 0 < level f k) :
    volume.real (Published.cubeFiber f k) = (2 * (k : ℝ)) ^ k * mass f k := by
  rw [cubeFiber_eq, volume_formula hf hk ha]

/-- Fubini for the translated cube fibers, with the horizontal marginal normalized
by its own mass and the vertical covariance in the original coordinates. -/
theorem cube_cov_blocks (hf : Law f) (hk : 1 ≤ k) (ha : 0 < level f k) :
    (cov (uniform (Published.cubeFiber f k))).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (cov (normalized f k)) 0 0
        (Matrix.diagonal (fun _ : Fin k => (k : ℝ) ^ 2 * widthRatio f k / 3)) := by
  rw [cubeFiber_eq, cov_blocks hf hk ha, cond_eq hf hk ha, widthSecond_eq hf hk ha]

theorem cube_cov_det (hf : Law f) (hk : 1 ≤ k) (ha : 0 < level f k) :
    (cov (uniform (Published.cubeFiber f k))).det =
      (cov (normalized f k)).det * ((k : ℝ) ^ 2 * widthRatio f k / 3) ^ k := by
  rw [cubeFiber_eq, cov_det hf hk ha, cond_eq hf hk ha, widthSecond_eq hf hk ha]

private theorem cancel_scale (hk : 1 ≤ k) (D R Z : ℝ) :
    (12 : ℝ) ^ k * ((D * ((k : ℝ) ^ 2 * R / 3) ^ k) / ((2 * (k : ℝ)) ^ k * Z) ^ 2) =
      D * R ^ k / Z ^ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : 12 * ((k : ℝ) ^ 2 * R / 3) = (2 * (k : ℝ)) ^ 2 * R := by ring
  rw [← mul_div_assoc, mul_left_comm _ D, ← mul_pow, hc, mul_pow _ R,
      mul_pow _ Z, ← pow_mul (2 * (k : ℝ)) k, Nat.mul_comm k 2, pow_mul,
      mul_left_comm D, mul_div_mul_left _ _ (by positivity : ((2 * (k : ℝ)) ^ 2) ^ k ≠ 0)]

theorem cube_ratio (hf : Law f) (hk : 1 ≤ k) (ha : 0 < level f k) :
    (12 : ℝ) ^ k * ((cov (uniform (Published.cubeFiber f k))).det /
      volume.real (Published.cubeFiber f k) ^ 2) =
      (cov (normalized f k)).det * widthRatio f k ^ k / mass f k ^ 2 := by
  rw [cube_cov_det hf hk ha, cube_volume hf hk ha, cancel_scale hk]

/-- The cube limit of Fradelizi and Marín Sola for unit-mass even laws.
Only the eventual identities need positive level. The limit uses every original fiber. -/
theorem cubeLimit : Published.CubeLimit := by
  intro n _ f hf
  have h := ((tendsto_cov_det hf).mul (tendsto_widthRatio_pow hf)).div
    ((tendsto_mass hf).pow 2) (by norm_num)
  rw [one_pow, div_one, Real.exp_neg, ← div_eq_mul_inv] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_level_pos f] with k hk ha
  exact (cube_ratio hf hk ha).symm

end SharpSlicing.CubeConvergence

end
