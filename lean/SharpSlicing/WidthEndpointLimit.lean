-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.WidthApprox

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.WidthEndpoint

open Observation WidthMoments

variable {n k : ℕ} {f g : Density n} {t a : ℝ}

/-- Along (t, t a) the residual scales by t, so its positive set is fixed for t > 0. -/
theorem residual_scale (f : Density n) (t a : ℝ) (x : Vec n) :
    residual f t (t * a) x = t * residual f 1 a x := by
  simp only [Observation.residual, one_mul, mul_sub]

/-- On the common support this is exp (-(1-t) V). The positive part keeps
the multiplier at most one even where f vanishes. -/
private def weight (f : Density n) (t : ℝ) (x : Vec n) :=
  Real.exp ((t - 1) * max (potential f x) 0)

private theorem weight_meas (hf : Law f) (t : ℝ) : Measurable (weight f t) := by
  have hm : Measurable (potential f) := measurable_const.sub hf.upper.measurable.log
  exact (measurable_const.mul (hm.max measurable_const)).exp

private theorem weight_bound (f : Density n) (ht : t ≤ 1) (x : Vec n) (y : ℝ) :
    ‖weight f t x * y‖ ≤ ‖y‖ := by
  rw [norm_mul, weight, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
      (le_max_right _ _)))

private theorem weight_limit (hf : Law f) {Y : Density n} (hi : Integrable Y) :
    Tendsto (fun t => ∫ x, weight f t x * Y x) (𝓝[<] (1 : ℝ)) (𝓝 (∫ x, Y x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖Y x‖) ?_ ?_ hi.norm ?_
  · exact Eventually.of_forall fun t =>
      (weight_meas hf t).aestronglyMeasurable.mul hi.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact ae_of_all _ fun x => weight_bound f ht.2.le x (Y x)
  · refine ae_of_all _ fun x => ?_
    have h : Continuous (fun t => weight f t x * Y x) := by unfold weight; fun_prop
    simpa only [weight, sub_self, zero_mul, Real.exp_zero, one_mul] using
      (h.continuousWithinAt (x := 1) (s := Iio (1 : ℝ))).tendsto

private theorem reweight (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a) :
    ∃ c : ℝ, ∀ x, Observation.cond f k t (t*a) x =
      weight f t x * Observation.cond f k 1 a x * c := by
  have hta := mul_pos ht.1 ha
  have hD := WidthApprox.factor_pos hf hk zero_lt_one ha
  refine ⟨WidthApprox.factor f k t (t*a) * t^k / WidthApprox.factor f k 1 a, fun x => ?_⟩
  have hp : 0 < Observation.cond f k t (t*a) x ↔ 0 < Observation.cond f k 1 a x := by
    rw [cond_pos_iff hf hk ht.1 hta, cond_pos_iff hf hk zero_lt_one ha, residual_scale,
      mul_pos_iff_of_pos_left ht.1]
  rcases ((cond_law hf hk zero_lt_one le_rfl ha).nonneg x).eq_or_lt with hx | hx
  · have hz := le_antisymm (not_lt.mp (mt hp.mp (not_lt.mpr hx.ge)))
      ((cond_law hf hk ht.1 ht.2.le hta).nonneg x)
    rw [hz, ← hx, mul_zero, zero_mul]
  have hV := hf.potential_nonneg ((cond_pos_iff hf hk zero_lt_one ha x).mp hx).1
  rw [cond_formula hf hk ht.1 hta (hp.mpr hx), cond_formula hf hk zero_lt_one ha hx,
    residual_scale, mul_pow, weight, max_eq_left hV, neg_sub, sub_self, neg_zero,
    zero_mul, Real.exp_zero, mul_one]
  rw [← mul_div_assoc, eq_div_iff hD.ne']
  unfold WidthApprox.factor
  ring

/-- Along (t,t a) every observable integrable at the endpoint remains integrable,
and its expectation tends to the endpoint expectation. -/
theorem avg_limit (hf : Law f) (hk : 3 ≤ k) (ha : 0 < a) {Y : Density n}
    (hi : Integrable (fun x => Y x * Observation.cond f k 1 a x)) :
    (∀ t ∈ Ioo (0 : ℝ) 1, Integrable (fun x => Y x * Observation.cond f k t (t*a) x)) ∧
    Tendsto (fun t => avg (Observation.cond f k t (t*a)) Y) (𝓝[<] (1 : ℝ))
      (𝓝 (avg (Observation.cond f k 1 a) Y)) := by
  let g := Observation.cond f k 1 a
  have hg : Law g := cond_law hf hk zero_lt_one le_rfl ha
  have he (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (fun x => Y x * Observation.cond f k t (t*a) x) =
        (fun x => weight f t x * (Y x * g x) / (∫ z, weight f t z * g z)) := by
    obtain ⟨c,hc⟩ := reweight hf hk ht ha
    have hm := (cond_law hf hk ht.1 ht.2.le (mul_pos ht.1 ha)).mass
    simp_rw [hc, integral_mul_const] at hm
    have heq : (∫ z, weight f t z * g z)⁻¹ = c := inv_eq_of_mul_eq_one_right hm
    funext x
    rw [hc, div_eq_mul_inv, heq]
    dsimp only [g]
    ring
  constructor
  · intro t ht
    rw [he t ht]
    refine Integrable.div_const ?_ _
    exact hi.norm.mono' ((weight_meas hf t).aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (ae_of_all _ fun x => weight_bound f ht.2.le x _)
  · have h := (weight_limit hf hi).div (weight_limit hf hg.int) (hg.mass.trans_ne one_ne_zero)
    rw [hg.mass, div_one] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [avg, he t ht, integral_div]
    rfl

private theorem density_int (hg : Law g) {Y : Density n}
    (hi : Integrable Y (densityMeasure g)) : Integrable (fun x => Y x * g x) := by
  rw [densityMeasure, integrable_withDensity_iff hg.upper.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  simpa only [ENNReal.toReal_ofReal (hg.nonneg _)] using hi

theorem square_limit (hf : Law f) (hk : 3 ≤ k) (ha : 0 < a) {Y : Density n}
    (hY : MemLp Y 2 (densityMeasure (Observation.cond f k 1 a))) :
    Tendsto (fun t => avg (Observation.cond f k t (t*a)) (fun x => Y x ^ 2)) (𝓝[<] (1 : ℝ))
      (𝓝 (avg (Observation.cond f k 1 a) (fun x => Y x ^ 2))) :=
  (avg_limit hf hk ha (density_int (cond_law hf hk zero_lt_one le_rfl ha)
    hY.integrable_sq)).2

theorem variance_limit (hf : Law f) (hk : 3 ≤ k) (ha : 0 < a) {Y : Density n}
    (hY : MemLp Y 2 (densityMeasure (Observation.cond f k 1 a))) :
    Tendsto (fun t => var (Observation.cond f k t (t*a)) Y) (𝓝[<] (1 : ℝ))
      (𝓝 (var (Observation.cond f k 1 a) Y)) := by
  have hg := cond_law hf hk zero_lt_one le_rfl ha
  have := WidthDual.prob hg
  have hi := density_int hg (hY.integrable (by norm_num))
  have hi₂ := density_int hg hY.integrable_sq
  obtain ⟨hi',hm⟩ := avg_limit hf hk ha hi
  obtain ⟨hi₂',hs⟩ := avg_limit hf hk ha hi₂
  rw [Variance.var_eq_sub hg Y hi hi₂]
  refine (hs.sub (hm.pow 2)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact (Variance.var_eq_sub (cond_law hf hk ht.1 ht.2.le (mul_pos ht.1 ha))
    Y (hi' t ht) (hi₂' t ht)).symm

theorem cov_limit (hf : Law f) (hk : 3 ≤ k) (ha : 0 < a) :
    Tendsto (fun t => cov (Observation.cond f k t (t*a))) (𝓝[<] (1 : ℝ))
      (𝓝 (cov (Observation.cond f k 1 a))) := by
  have hg := cond_law hf hk zero_lt_one le_rfl ha
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    (avg_limit hf hk ha (hg.int_coord_pair i j)).2

end SharpSlicing.WidthEndpoint

end
