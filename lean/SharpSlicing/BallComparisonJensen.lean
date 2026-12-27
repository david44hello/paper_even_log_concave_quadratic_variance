-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.BallComparisonPolar

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.SmallGain

/-! Volume comparison via the tilted primitive. Write g = f/f(0) and let
J(r) = n ∫₀ʳ t^(n-1) g(tθ) exp(s₀ V(tθ)) dt. A tangent line to exp gives
J(r) ≥ r^n exp(-n V(rθ)/(n+3)). This lets us work with the power (n+2)/n
of J, whose derivative is regular even at zero. -/

variable {n : ℕ} {f : Density n} {r : ℝ}

def tiltedProfile (f : Density n) (x : Vec n) :=
  Real.exp (s₀ n * potential f x) * profile f x

theorem tiltedProfile_integrable (hf : Law f) : Integrable (tiltedProfile f) := by
  change Integrable (fun x => tiltedProfile f x)
  simp_rw [tiltedProfile, profile, ← mul_div_assoc]
  exact (exp_integrable hf (s₀_lt_one n)).div_const _

theorem tiltedProfile_nonneg (hf : Law f) (x : Vec n) : 0 ≤ tiltedProfile f x :=
  mul_nonneg (Real.exp_pos _).le (div_nonneg (hf.nonneg x) hf.pos_zero.le)

theorem profile_pos_eq (hf : Law f) {x : Vec n} (hx : 0 < f x) :
    profile f x = Real.exp (-potential f x) := by
  rw [potential, neg_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log hf.pos_zero, profile]

theorem tiltedProfile_pos_eq (hf : Law f) {x : Vec n} (hx : 0 < f x) :
    tiltedProfile f x =
      Real.exp (-(((n:ℝ) + 1) / ((n:ℝ) + 3)) * potential f x) := by
  rw [tiltedProfile, profile_pos_eq hf hx, ← Real.exp_add, s₀]
  congr 1
  field_simp
  ring

private theorem tiltedProfile_lower (hf : Law f) {x : Vec n} (hx : 0 < f x)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-(((n:ℝ) + 1) / ((n:ℝ) + 3)) * (u * potential f x)) ≤
      tiltedProfile f (u • x) := by
  have hy := sublevel_mix hf (a := potential f x) (b := 0) (x := x) (y := 0)
    ⟨hx, le_rfl⟩ ⟨hf.pos_zero, by simp [potential]⟩ hu (sub_nonneg.mpr hu1)
      (add_sub_cancel _ _)
  simp only [smul_zero, add_zero, mul_zero] at hy
  rw [tiltedProfile_pos_eq hf hy.1, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left hy.2 (neg_nonpos.mpr (by positivity))

def tiltedIntegrand (f : Density n) (θ : Direction n) (t : ℝ) :=
  (n:ℝ) * (t^(n-1) * tiltedProfile f (t • θ.val))

def tiltedPrimitive (f : Density n) (θ : Direction n) (r : ℝ) :=
  ∫ t in (0:ℝ)..r, tiltedIntegrand f θ t

private def tangent (n : ℕ) (r v t : ℝ) :=
  let c := (n:ℝ) / ((n:ℝ) + 3) * v
  let d := ((n:ℝ) + 1) / ((n:ℝ) + 3) * v / r
  ((n:ℝ) * (Real.exp (-c) * (1+c))) * t^(n-1) -
    ((n:ℝ) * (Real.exp (-c) * d)) * t^n

private theorem tangent_integral (hn : 1 ≤ n) (hr : 0 < r) (v : ℝ) :
    (∫ t in (0:ℝ)..r, tangent n r v t) =
      r^n * Real.exp (-((n:ℝ) / ((n:ℝ) + 3) * v)) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  unfold tangent
  dsimp only
  rw [intervalIntegral.integral_sub
    ((intervalIntegral.intervalIntegrable_pow _).const_mul _)
    ((intervalIntegral.intervalIntegrable_pow _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one,
    sub_add_cancel, zero_pow (Nat.ne_of_gt hn), zero_pow (Nat.succ_ne_zero _),
    sub_zero, sub_zero, pow_succ r n]
  field_simp
  ring

private theorem tangent_le (hf : Law f) (hn : 1 ≤ n) (θ : Direction n) (hr : 0 < r)
    (hx : 0 < f (r • θ.val)) {t : ℝ} (ht : t ∈ Icc 0 r) :
    tangent n r (potential f (r • θ.val)) t ≤ tiltedIntegrand f θ t := by
  let v := potential f (r • θ.val)
  let c := (n:ℝ) / ((n:ℝ) + 3) * v
  let d := ((n:ℝ) + 1) / ((n:ℝ) + 3) * v / r
  have he : Real.exp (-c) * (c - d*t + 1) ≤ tiltedProfile f (t • θ.val) := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, show -c + (c - d*t) =
      -(((n:ℝ) + 1) / ((n:ℝ) + 3)) * (t/r * v) by unfold d; ring]
    have hh := tiltedProfile_lower hf hx (div_nonneg ht.1 hr.le) ((div_le_one hr).mpr ht.2)
    rwa [smul_smul, div_mul_cancel₀ _ hr.ne'] at hh
  have hle := mul_le_mul_of_nonneg_left he (pow_nonneg ht.1 (n-1))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n))
  change (n:ℝ) * (Real.exp (-c) * (1+c)) * t^(n-1) -
    (n:ℝ) * (Real.exp (-c) * d) * t^n = _
  rw [show t^n = t^(n-1)*t by rw [← pow_succ, Nat.sub_add_cancel hn]]
  ring

theorem primitive_lower (hn : 1 ≤ n) (hf : Law f) (θ : Direction n) (hr : 0 < r)
    (hi : IntervalIntegrable (tiltedIntegrand f θ) volume 0 r) (hx : 0 < f (r • θ.val)) :
    r^n * Real.exp (-((n:ℝ) / ((n:ℝ) + 3) * potential f (r • θ.val))) ≤
      tiltedPrimitive f θ r := by
  rw [← tangent_integral hn hr, tiltedPrimitive]
  exact intervalIntegral.integral_mono_on hr.le
    (by apply Continuous.intervalIntegrable; unfold tangent; fun_prop)
    hi (fun _ ht => tangent_le hf hn θ hr hx ht)

theorem primitive_nonneg (hf : Law f) (θ : Direction n) (hr : 0 ≤ r) :
    0 ≤ tiltedPrimitive f θ r := by
  apply intervalIntegral.integral_nonneg hr
  exact fun _ ht => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg ht.1 _)
    (tiltedProfile_nonneg hf _))

/-- The pointwise estimate that drives the comparison of the two radial integrals. -/
theorem primitive_power_lower (hn : 1 ≤ n) (hf : Law f) (θ : Direction n) (hr : 0 < r)
    (hi : IntervalIntegrable (tiltedIntegrand f θ) volume 0 r) :
    r^2 * profile f (r • θ.val) ≤
      tiltedPrimitive f θ r ^ (2 / (n:ℝ)) * tiltedProfile f (r • θ.val) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rcases (hf.nonneg (r • θ.val)).eq_or_lt with hz | hx
  · simp [tiltedProfile, profile, ← hz]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (primitive_lower hn hf θ hr hi hx)
      (by positivity : 0 ≤ 2 / (n:ℝ))) (tiltedProfile_nonneg hf _))
  rw [profile_pos_eq hf hx, tiltedProfile_pos_eq hf hx, Real.mul_rpow
    (pow_nonneg hr.le _) (Real.exp_pos _).le, ← Real.rpow_natCast_mul hr.le,
    mul_div_cancel₀ _ hn'.ne', Real.rpow_ofNat, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

end SharpSlicing.SmallGain

end
