-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Growth
public import SharpSlicing.SignalMarginal

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.BallNorm

open SmallGain Signal

variable {n : ℕ} {f : Density n} {x y : Vec n}

/-- The ray density, extended by zero to use the whole-line quantile lemmas. -/
def ray (f : Density n) (x : Vec n) : ℝ → ℝ :=
  (Ioi (0:ℝ)).indicator (fun t => t^(n+1) * f (t • x))

def mass (f : Density n) (x : Vec n) : ℝ := ∫ t, ray f x t

theorem mass_eq (f : Density n) (x : Vec n) :
    mass f x = ∫ t in Ioi (0:ℝ), t^(n+1) * f (t • x) :=
  integral_indicator measurableSet_Ioi

theorem ray_of_pos (f : Density n) (x : Vec n) {t : ℝ} (ht : 0 < t) :
    ray f x t = t^(n+1) * f (t • x) :=
  indicator_of_mem ht _

theorem ray_nonneg (hf : Law f) (x : Vec n) (t : ℝ) : 0 ≤ ray f x t := by
  by_cases ht : 0 < t
  · rw [ray_of_pos f x ht]
    exact mul_nonneg (pow_nonneg ht.le _) (hf.nonneg _)
  · simp [ray, ht]

theorem ray_pos_iff (f : Density n) (x : Vec n) (t : ℝ) :
    0 < ray f x t ↔ 0 < t ∧ 0 < f (t • x) := by
  by_cases ht : 0 < t
  · rw [ray_of_pos f x ht, mul_pos_iff_of_pos_left (pow_pos ht _), and_iff_right ht]
  · simp [ray, ht]

theorem mass_smul (f : Density n) (x : Vec n) {c : ℝ} (hc : 0 < c) :
    c^(n+2) * mass f (c • x) = mass f x := by
  have h := integral_comp_mul_right_Ioi' (fun t : ℝ => t^(n+1) * f (t • x)) 0 hc
  simp only [zero_mul, smul_eq_mul] at h
  rw [mass_eq, mass_eq, ← h, pow_succ, mul_comm (c^(n+1)), mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [smul_smul, mul_pow]
  ring

/-- The growth estimate for the potential gives an exponential majorant on each
nonzero ray, including when the support has a finite endpoint. -/
theorem ray_integrable (hf : Law f) (hx : x ≠ 0) : Integrable (ray f x) := by
  obtain ⟨R,hR,hbound⟩ := hf.norm_control
  have hb := div_pos (norm_pos_iff.mpr hx) hR
  have hi : IntegrableOn (fun t : ℝ => t^(n+1) * Real.exp (-(‖x‖/R)*t)) (Ioi 0) := by
    have hi' := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1:ℝ)) (s := ((n+1:ℕ):ℝ))
      (by have := Nat.cast_nonneg (α := ℝ) (n+1); linarith) zero_lt_one hb
    simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using hi'
  rw [ray, integrable_indicator_iff measurableSet_Ioi]
  have hm : Measurable (fun t : ℝ => t^(n+1) * f (t • x)) :=
    (measurable_id.pow_const _).mul (hf.upper.measurable.comp (by fun_prop))
  refine (hi.const_mul (Real.exp (Real.log (f 0) + 1))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht'.le _) (hf.nonneg _)), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht'.le _)
  rw [← Real.exp_add]
  rcases (hf.nonneg (t • x)).eq_or_lt with h | h
  · exact h.symm.le.trans (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp h]
  have hu := hbound (t • x) h
  rw [norm_smul, Real.norm_of_nonneg ht'.le, mul_comm R, ← div_le_iff₀ hR, potential] at hu
  rw [neg_mul, div_mul_eq_mul_div, mul_comm ‖x‖]
  linarith only [hu]

theorem mass_pos (hf : Law f) (hx : x ≠ 0) : 0 < mass f x := by
  apply (integral_pos_iff_support_of_nonneg (ray_nonneg hf x) (ray_integrable hf hx)).mpr
  have h : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (show Continuous (fun t : ℝ => t • x) by fun_prop).tendsto 0
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
    (h (mem_interior_iff_mem_nhds.mp hf.zero_interior))
  apply lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hδ))
  apply measure_mono
  intro t ht
  have ht' : t ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  exact ((ray_pos_iff f x t).mpr ⟨ht.1,hsub ht'⟩).ne'

/-- Multiplying by a power of a positive coordinate preserves the log inequality. -/
theorem weighted_log_mix {a b u v P Q W : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hu : 0 < u) (hv : 0 < v) (hP : 0 < P) (hQ : 0 < Q) (hW : 0 < W)
    (hl : a * Real.log P + b * Real.log Q ≤ Real.log W) (k : ℕ) :
    a * Real.log (u^k * P) + b * Real.log (v^k * Q) ≤
      Real.log ((a*u+b*v)^k * W) := by
  have hw : 0 < a*u+b*v := convex_Ioi (0:ℝ) hu hv ha hb hab
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (show u ∈ Ioi (0:ℝ) from hu) (show v ∈ Ioi (0:ℝ) from hv) ha hb hab
  simp only [smul_eq_mul] at hlog
  rw [Real.log_mul (pow_pos hu k).ne' hP.ne', Real.log_mul (pow_pos hv k).ne' hQ.ne',
    Real.log_mul (pow_pos hw k).ne' hW.ne', Real.log_pow, Real.log_pow, Real.log_pow]
  linarith only [hl, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) k)]

theorem ray_logShape (hf : Law f) (x : Vec n) : LogShape (ray f x) := by
  rw [logShape_iff]
  intro u v hu hv a b ha hb hab
  obtain ⟨hu,hP⟩ := (ray_pos_iff f x u).mp hu
  obtain ⟨hv,hQ⟩ := (ray_pos_iff f x v).mp hv
  have hw : 0 < a*u+b*v := convex_Ioi (0:ℝ) hu hv ha hb hab
  have hc : LogShape f := hf.concave
  obtain ⟨hW,hl⟩ := hc.mix hP hQ ha hb hab
  simp only [smul_eq_mul, ray_of_pos f x hu, ray_of_pos f x hv, ray_of_pos f x hw,
    add_smul, mul_smul]
  exact ⟨mul_pos (pow_pos hw _) hW, weighted_log_mix ha hb hab hu hv hP hQ hW hl _⟩

end SharpSlicing.BallNorm

end
