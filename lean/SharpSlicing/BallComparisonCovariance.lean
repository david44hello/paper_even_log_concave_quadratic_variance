-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.BallComparisonPolar

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.SmallGain

variable {n : ℕ} {f : Density n} {L : Set (Vec n)} {R : ℝ}

def solid (L : Set (Vec n)) : Density n := L.indicator (fun _ => 1)

theorem solid_eq (hL : Body L) (x : Vec n) :
    solid L x = uniform L x * volume.real L := by
  by_cases hx : x ∈ L
  · simp [solid, uniform, hx, hL.vol_pos.ne']
  · simp [solid, uniform, hx]

theorem solid_integrable (hL : Body L) : Integrable (solid L) := by
  simp_rw [show solid L = (fun x => uniform L x * volume.real L) from funext (solid_eq hL)]
  exact hL.uniform_law.int.mul_const _

theorem solid_integral (hL : Body L) : (∫ x, solid L x) = volume.real L := by
  rw [solid, integral_indicator hL.compact.measurableSet, setIntegral_const, smul_eq_mul, mul_one]

theorem solid_moment (θ : Direction n) (hR : 0 < R)
    (hθ : ∀ r : ℝ, 0 ≤ r → (r • θ.val ∈ L ↔ r ≤ R)) (k : ℕ) :
    (∫ r in Ioi (0:ℝ), r ^ k * solid L (r • θ.val)) = R ^ (k+1) / ((k:ℝ)+1) := by
  calc
    _ = ∫ r in Ioi (0:ℝ), (Iic R).indicator (fun t : ℝ => t ^ k) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      by_cases h : r ≤ R
      · simp [solid, (hθ r (le_of_lt hr)).mpr h, h]
      · simp [solid, mt (hθ r (le_of_lt hr)).mp h, h]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
        ← intervalIntegral.integral_of_le hR.le]
      simp

theorem solid_rayIntegral (hn : 1 ≤ n) (θ : Direction n) (hR : 0 < R)
    (hθ : ∀ r : ℝ, 0 ≤ r → (r • θ.val ∈ L ↔ r ≤ R)) :
    rayIntegral (solid L) θ = R ^ n / n := by
  simpa only [rayIntegral, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
    using solid_moment θ hR hθ (n-1)

theorem radial_second_moment (h : BallRadii f L) (θ : Direction n) :
    (∫ r in Ioi (0:ℝ), r ^ (n+1) * profile f (r • θ.val)) =
      ∫ r in Ioi (0:ℝ), r ^ (n+1) * solid L (r • θ.val) := by
  obtain ⟨R,hR,hθ,he⟩ := h θ
  rw [solid_moment θ hR hθ, eq_div_iff (by positivity)]
  push_cast
  rw [show (n:ℝ) + 1 + 1 = n + 2 by ring, he, mul_comm]

private theorem ray_pair (hn : 1 ≤ n) (F : Density n) (θ : Direction n) (i j : Fin n) :
    rayIntegral (fun x : Vec n => x i * x j * F x) θ =
      θ.val i * θ.val j * ∫ r in Ioi (0:ℝ), r ^ (n+1) * F (r • θ.val) := by
  rw [rayIntegral, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show n + 1 = (n-1)+2 by omega, pow_add]
  ring

/-- Pairwise equality of the unnormalized second moments by polar integration. -/
theorem second_moment_eq (hn : 1 ≤ n) (hf : Law f) (hL : Body L) (h : BallRadii f L)
    (i j : Fin n) :
    (∫ x : Vec n, x i * x j * profile f x) = ∫ x : Vec n, x i * x j * solid L x := by
  have hi : Integrable (fun x : Vec n => x i * x j * profile f x) := by
    simp_rw [profile, ← mul_div_assoc]
    exact (hf.int_coord_pair i j).div_const _
  have hj : Integrable (fun x : Vec n => x i * x j * solid L x) := by
    simp_rw [solid_eq hL, ← mul_assoc]
    exact (hL.uniform_law.int_coord_pair i j).mul_const _
  rw [polar_formula hn hi, polar_formula hn hj]
  apply integral_congr_ae
  filter_upwards with θ
  rw [ray_pair hn, ray_pair hn, radial_second_moment h]

theorem cov_eq_smul (hn : 1 ≤ n) (hf : Law f) (hL : Body L) (h : BallRadii f L) :
    cov f = (f 0 * volume.real L) • cov (uniform L) := by
  ext i j
  have he := second_moment_eq hn hf hL h i j
  simp only [profile, solid_eq hL, ← mul_div_assoc, ← mul_assoc, integral_div,
    integral_mul_const] at he
  simp only [cov, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, avg]
  rw [(div_eq_iff hf.pos_zero.ne').mp he]
  ring

/-- Since Z = 1 / f(0), the volume ratio in Lemma 10.2 is f(0) times the body's volume. -/
theorem gap_identity (hn : 1 ≤ n) (hf : Law f) (hL : Body L) (h : BallRadii f L) :
    gap f - gap (uniform L) =
      2 * meanV f - ((n:ℝ) + 2) * Real.log (f 0 * volume.real L) := by
  have hv := hL.vol_pos
  have h0 := hf.pos_zero
  rw [gap, gap, phi, phi, hL.entropy_uniform, hf.mean_entropy, cov_eq_smul hn hf hL h,
    Matrix.det_smul, Fintype.card_fin, Real.log_mul (by positivity)
      hL.uniform_law.posDef.det_pos.ne', Real.log_pow, Real.log_mul h0.ne' hv.ne']
  ring

end SharpSlicing.SmallGain

end
