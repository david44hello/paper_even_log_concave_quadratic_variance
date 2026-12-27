-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.WidthPower
public import SharpSlicing.WidthDuality
public import SharpSlicing.ObservationEnd
public import SharpSlicing.DualDensity

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Observation
open WidthMoments

variable {n k : ℕ} {f : Density n} {t a : ℝ}

theorem conditional_width (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) : WidthDual.WidthLaw (Observation.cond f k t a) (normWidth f k t a) := by
  have hg := cond_law hf hk ht.1 ht.2 ha
  have hm : Measurable (normWidth f k t a) := by
    unfold normWidth residual
    exact (measurable_const.sub (measurable_const.mul
      (ObservationEnd.potential_meas hf))).div_const _
  refine ⟨hg,avg_normWidth hf hk ht.1 ha,?_,?_,?_⟩
  · rw [densityMeasure,ae_withDensity_iff hg.upper.measurable.ennreal_ofReal]
    filter_upwards [normWidth_pos hf hk ht.1 ha] with x hx using
      fun h => hx (ENNReal.ofReal_pos.mp (pos_of_ne_zero h))
  · apply Variance.memLp_density hg hm
    exact integrable_normWidth_test hf hk ht.1 ha (fun s => s^2) (fun s => s^2*s^2)
      (by fun_prop) (by intros; rfl)
  · apply Variance.memLp_density hg hm.inv
    exact integrable_normWidth_test hf hk ht.1 ha (fun s => (s⁻¹)^2) (fun _ => 1)
      continuous_const (by intro s hs; rw [← mul_pow,inv_mul_cancel₀ hs.ne',one_pow])

/-- Section 9 at each observation, including the case of constant residual. -/
theorem conditional_bracket (hf : Law f) (hk : 11 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1) (ha : 0 < a)
    (hcurv : WidthDual.MixedVariance (Observation.cond f k t a) (normWidth f k t a) k) :
    zValue (Observation.cond f k t a) (normWidth f k t a) / 100 ≤
      bracket (Observation.cond f k t a) (normWidth f k t a) k := by
  have hk3 : 3 ≤ k := by omega
  obtain ⟨hg,hw,hm,hd,hH,hV,hc⟩ := conditional_hypotheses hf hk3 ht ha
  rcases (zValue_nonneg hg hw).eq_or_lt with hz | hz
  · obtain ⟨hp,hcross⟩ := bracket_zero_premises hg hw hH hz.symm
    rw [bracket_zero _ _ k hz.symm hp hcross,← hz,zero_div]
  · obtain ⟨hkz,hkd⟩ := WidthPower.conditional_bounds hf hk3 ht ha
    exact WidthDual.bracket_bound_of_mixedVariance (conditional_width hf hk3 ht ha) hk hz hkz hkd
      (variance_cauchy hg hw hm hd hH hV) (cross_lower hg hw hm hd hH hc hz) hcurv

end Observation

end SharpSlicing

end
