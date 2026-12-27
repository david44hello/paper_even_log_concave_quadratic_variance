-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.BallComparisonJensen

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.SmallGain

/-! Compare a radial integral with a power of a second radial integral. On compact
intervals the increasing power of the primitive dominates the integral of its
almost-everywhere derivative. This also covers densities with a jump at the
boundary of the support. -/

private theorem interval_of_ray {B : ℝ → ℝ} {R : ℝ} (hB : IntegrableOn B (Ioi 0)) (hR : 0 ≤ R) :
    IntervalIntegrable B volume 0 R :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr (hB.mono_set Ioc_subset_Ioi_self)

private theorem compact_comparison {A B : ℝ → ℝ} {q R : ℝ} (hq : 1 ≤ q) (hR : 0 ≤ R)
    (hA : IntegrableOn A (Ioi 0)) (hB : IntegrableOn B (Ioi 0)) (h0 : ∀ x > 0, 0 ≤ B x)
    (h : ∀ x > 0, A x ≤ B x * q * (∫ t in (0:ℝ)..x, B t) ^ (q-1)) :
    (∫ t in (0:ℝ)..R, A t) ≤ (∫ t in (0:ℝ)..R, B t) ^ q := by
  let J := fun x => (∫ t in (0:ℝ)..x, B t) ^ q
  have hq0 := zero_lt_one.trans_le hq
  have hmono : MonotoneOn J (uIcc 0 R) := by
    rw [uIcc_of_le hR]
    intro x hx y hy hxy
    apply Real.rpow_le_rpow _ _ hq0.le
    · rw [intervalIntegral.integral_of_le hx.1]
      exact setIntegral_nonneg measurableSet_Ioc (fun t ht => h0 t ht.1)
    apply intervalIntegral.integral_mono_interval le_rfl hx.1 hxy _ (interval_of_ray hB hy.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using h0 t ht.1
  have hd : A ≤ᵐ[volume.restrict (Icc 0 R)] deriv J := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(interval_of_ray hB hR).ae_hasDerivAt_integral,
      (show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff])] with x hx hx0
    intro hxr
    have hh := (hx (by rwa [uIcc_of_le hR]) 0 (by simp)).rpow_const (Or.inr hq)
    rw [show deriv J x = _ from hh.deriv]
    exact h x (hxr.1.lt_of_ne' hx0)
  have hle := intervalIntegral.integral_mono_ae_restrict hR (interval_of_ray hA hR)
    hmono.intervalIntegrable_deriv hd
  have hmem := hmono.intervalIntegral_deriv_mem_uIcc
  have hz : J 0 = 0 := by simp [J, Real.zero_rpow hq0.ne']
  have hJR : 0 ≤ J R := hz ▸ hmono (by simp) (by simp) hR
  rw [hz, sub_zero, uIcc_of_le hJR] at hmem
  exact hle.trans hmem.2

private theorem integral_comparison {A B : ℝ → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hA : IntegrableOn A (Ioi 0)) (hB : IntegrableOn B (Ioi 0)) (h0 : ∀ x > 0, 0 ≤ B x)
    (h : ∀ x > 0, A x ≤ B x * q * (∫ t in (0:ℝ)..x, B t) ^ (q-1)) :
    (∫ t in Ioi (0:ℝ), A t) ≤ (∫ t in Ioi (0:ℝ), B t) ^ q := by
  have hl := intervalIntegral_tendsto_integral_Ioi 0 hA tendsto_id
  have hr := intervalIntegral_tendsto_integral_Ioi 0 hB tendsto_id
  apply le_of_tendsto_of_tendsto hl (hr.rpow_const (Or.inr (zero_le_one.trans hq)))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR using compact_comparison hq hR hA hB h0 h

variable {n : ℕ} {f : Density n} {R : ℝ}

private theorem integrand_comparison (hn : 1 ≤ n) (hf : Law f) (θ : Direction n)
    (hi : IntegrableOn (tiltedIntegrand f θ) (Ioi 0)) (r : ℝ) (hr : 0 < r) :
    ((n:ℝ) + 2) * (r^(n+1) * profile f (r • θ.val)) ≤
      tiltedIntegrand f θ r * (((n:ℝ) + 2) / n) *
      tiltedPrimitive f θ r ^ (((n:ℝ) + 2) / n - 1) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh := primitive_power_lower hn hf θ hr (interval_of_ray hi hr.le)
  rw [show ((n:ℝ) + 2) / n - 1 = 2 / (n:ℝ) by field_simp; ring]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ ((n:ℝ) + 2) * r^(n-1))).trans_eq ?_)
  · rw [show n + 1 = (n-1)+2 by omega, pow_add]
    ring
  · unfold tiltedIntegrand
    field_simp

/-- On each ray, Ball's radius to the n-th power is bounded by n times the
tilted radial mass. The radius identity itself guarantees the original moment
is integrable on the ray. -/
theorem radius_le_tilted_mass (hn : 1 ≤ n) (hf : Law f) (θ : Direction n)
    (hR : 0 < R)
    (he : R^(n+2) = ((n:ℝ)+2) * ∫ r in Ioi (0:ℝ), r^(n+1) * profile f (r • θ.val))
    (hi : IntegrableOn (fun r : ℝ => r^(n-1) * tiltedProfile f (r • θ.val)) (Ioi 0)) :
    R^n ≤ (n:ℝ) * rayIntegral (tiltedProfile f) θ := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hq : 1 ≤ ((n:ℝ)+2) / n := by rw [le_div_iff₀ hn']; linarith
  let A := fun r : ℝ => ((n:ℝ)+2) * (r^(n+1) * profile f (r • θ.val))
  have ha : (∫ r in Ioi (0:ℝ), A r) = R^(n+2) := by
    rw [he]
    exact integral_const_mul _ _
  have hA : IntegrableOn A (Ioi 0) :=
    Integrable.of_integral_ne_zero (ha.trans_ne (pow_pos hR _).ne')
  have hB : IntegrableOn (tiltedIntegrand f θ) (Ioi 0) := hi.const_mul _
  have h0 (r : ℝ) (hr : 0 < r) : 0 ≤ tiltedIntegrand f θ r :=
    mul_nonneg hn'.le (mul_nonneg (pow_nonneg hr.le _) (tiltedProfile_nonneg hf _))
  have hc := integral_comparison hq hA hB h0 (integrand_comparison hn hf θ hB)
  have hb : 0 ≤ ∫ r in Ioi (0:ℝ), tiltedIntegrand f θ r :=
    setIntegral_nonneg measurableSet_Ioi h0
  rw [ha] at hc
  have hrpow : (R ^ n) ^ (((n:ℝ)+2) / n) = R^(n+2) := by
    rw [← Real.rpow_natCast_mul hR.le, mul_div_cancel₀ _ hn'.ne',
      ← Real.rpow_natCast R (n+2)]
    push_cast
    rfl
  rw [← hrpow, Real.rpow_le_rpow_iff (pow_nonneg hR.le _) hb (by positivity)] at hc
  unfold tiltedIntegrand at hc
  rw [integral_const_mul] at hc
  exact hc

end SharpSlicing.SmallGain

end
