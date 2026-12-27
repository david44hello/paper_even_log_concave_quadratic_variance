-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.WidthApproxLimit
public import SharpSlicing.Transport

@[expose] public section
noncomputable section

namespace SharpSlicing.WidthApprox

open MeasureTheory Filter Set
open scoped Topology ContDiff

open Observation WidthMoments

variable {n k : ℕ} {f : Density n} {t a b C : ℝ}

def scale (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem scale_le (j : ℕ) : scale j ≤ 1 := by
  unfold scale
  exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg j)) (by positivity)

theorem twice_scale_limit : Tendsto (fun j => 2 * scale j) atTop (𝓝 0) := by
  have h : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h.const_mul 2

/-- This multiplier makes the limiting unnormalized mass exactly one. -/
def factor (f : Density n) (k : ℕ) (t a : ℝ) :=
  f 0 * Real.exp (-a) / Real.Gamma ((k : ℝ) + 1) / observation f k t a

theorem factor_pos (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    0 < factor f k t a :=
  div_pos (div_pos (mul_pos hf.pos_zero (Real.exp_pos _))
    (Real.Gamma_pos_of_pos (by positivity))) (observation_pos hf hk ht ha)

private theorem interior_limit {u : ℕ → ℝ} {L v : ℝ}
    (hv : Tendsto (fun j => u j + L) atTop (𝓝 v)) (hr : 0 < a - t * v) (k : ℕ) (D : ℝ) :
    Tendsto (fun j => H (scale j) t a L (u j)) atTop (𝓝 (a - t * v)) ∧
    Tendsto (fun j => D * raw k (scale j) t a L (u j)) atTop
      (𝓝 (D * Real.exp (-(1 - t) * v) * (a - t * v) ^ k)) := by
  have hR : Tendsto (fun j => R t a L (u j)) atTop (𝓝 (a - t * v)) :=
    (hv.const_mul t).const_sub a
  have hev : ∀ᶠ j in atTop, 2 * scale j ≤ R t a L (u j) := by
    filter_upwards [(hR.sub twice_scale_limit).eventually
      (Ioi_mem_nhds (by simpa using hr : 0 < a - t * v - 0))] with j hj
    exact (sub_pos.mp hj).le
  constructor
  · refine hR.congr' ?_
    filter_upwards [hev] with j hj using (cap_eq (scale_pos j) hj).symm
  · refine (((hv.const_mul (-(1 - t))).rexp.const_mul D).mul (hR.pow k)).congr' ?_
    filter_upwards [hev] with j hj
    have hp := (mul_pos (by norm_num : (0 : ℝ) < 2) (scale_pos j)).trans_le hj
    rw [raw_eq, logCap_eq (scale_pos j) hj, Real.exp_log hp, mul_assoc]

private theorem exterior_limit {u : ℕ → ℝ} (ht : 0 < t)
    (hu : Tendsto (fun j => Real.exp (-u j)) atTop (𝓝 0)) (a L : ℝ) :
    Tendsto (fun j => H (scale j) t a L (u j)) atTop (𝓝 0) := by
  have hev : ∀ᶠ j in atTop, R t a L (u j) ≤ 0 := by
    filter_upwards [hu.eventually (Iio_mem_nhds (Real.exp_pos (L - a / t)))] with j hj
    have h : -u j < L - a / t := Real.exp_lt_exp.mp hj
    have hu' : a / t ≤ u j + L := by linarith
    unfold R
    linarith [(div_le_iff₀ ht).mp hu']
  refine tendsto_const_nhds.squeeze' twice_scale_limit
    (Eventually.of_forall fun j => (H_pos (scale_pos j) t a L (u j)).le) ?_
  filter_upwards [hev] with j hj
  exact (cap_upper (scale_pos j) _).trans
    (max_le le_rfl (hj.trans (mul_nonneg (by norm_num) (scale_pos j).le)))

private theorem boundary_limit {u : ℕ → ℝ} {L v : ℝ}
    (hv : Tendsto (fun j => u j + L) atTop (𝓝 v)) (hr : a - t * v ≤ 0) :
    Tendsto (fun j => H (scale j) t a L (u j)) atTop (𝓝 0) := by
  have hR : Tendsto (fun j => R t a L (u j)) atTop (𝓝 (a - t * v)) :=
    (hv.const_mul t).const_sub a
  have hu := twice_scale_limit.max hR
  rw [max_eq_left hr] at hu
  exact tendsto_const_nhds.squeeze hu (fun j => (H_pos (scale_pos j) t a L (u j)).le)
    (fun j => cap_upper (scale_pos j) _)

/-- Pointwise limits wherever the input densities converge. At a
zero of f, the real-valued potential is not used to describe the limit. -/
theorem pointwise (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 < a)
    (x : Vec n) {u : ℕ → ℝ} (hu : Tendsto (fun j => Real.exp (-u j)) atTop (𝓝 (f x))) :
    (0 < residual f t a x ∧
      Tendsto (fun j => H (scale j) t a (Real.log (f 0)) (u j)) atTop (𝓝 (residual f t a x)) ∧
      Tendsto (fun j => factor f k t a * raw k (scale j) t a (Real.log (f 0)) (u j))
        atTop (𝓝 (Observation.cond f k t a x))) ∨
    (Observation.cond f k t a x = 0 ∧
      Tendsto (fun j => H (scale j) t a (Real.log (f 0)) (u j)) atTop (𝓝 0)) := by
  have hz (h : ¬ (0 < f x ∧ 0 < residual f t a x)) : Observation.cond f k t a x = 0 :=
    le_antisymm (not_lt.mp (mt (cond_pos_iff hf hk ht.1 ha x).mp h))
      ((cond_law hf hk ht.1 ht.2.le ha).nonneg _)
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · rw [← hx] at hu
    exact Or.inr ⟨hz (fun h => h.1.ne hx), exterior_limit ht.1 hu a _⟩
  have hv : Tendsto (fun j => u j + Real.log (f 0)) atTop (𝓝 (potential f x)) := by
    have h := (hu.log hx.ne').const_sub (Real.log (f 0))
    simpa only [Real.log_exp, sub_neg_eq_add, add_comm, potential] using h
  rcases lt_or_ge 0 (residual f t a x) with hr | hr
  · left
    have hp := (cond_pos_iff hf hk ht.1 ha x).mpr ⟨hx,hr⟩
    rw [cond_formula hf hk ht.1 ha hp]
    exact ⟨hr, interior_limit hv hr k _⟩
  · exact Or.inr ⟨hz (fun h => (not_lt.mpr hr) h.2), boundary_limit hv hr⟩

private theorem envelope (ht : t ∈ Ioo (0 : ℝ) 1) {u L m : ℝ}
    (hl : b * m - C ≤ u + L) :
    Real.exp (-(1 - t) * (u + L)) ≤
      Real.exp ((1 - t) * C) * Real.exp (-((1 - t) * b) * m) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht.2.le)]

private theorem make_approx (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 < a)
    (U : ℕ → Density n) (hs : ∀ j, Continuous (U j)) (hb : 0 < b)
    (hl : ∀ j x, b * ‖x‖ - C ≤ U j x + Real.log (f 0))
    (hu : ∀ᵐ x ∂volume, Tendsto (fun j => Real.exp (-U j x)) atTop (𝓝 (f x))) :
    Approx (Observation.cond f k t a) (residual f t a) k
      (fun j x => factor f k t a * raw k (scale j) t a (Real.log (f 0)) (U j x))
      (fun j x => H (scale j) t a (Real.log (f 0)) (U j x))
      (factor f k t a * Real.exp ((1 - t) * C)) (max 2 (a + t * C)) ((1 - t) * b) := by
  have hp := factor_pos hf hk ht.1 ha
  refine ⟨hk, mul_pos hp (Real.exp_pos _), mul_pos (sub_pos.mpr ht.2) hb,
    fun _ _ => mul_pos hp (Real.exp_pos _), ?_, ?_, ?_, ?_, ?_⟩
  · intro j x
    refine ⟨H_pos (scale_pos j) _ _ _ _, (cap_upper (scale_pos j) _).trans ?_⟩
    refine max_le_max (by linarith [scale_le j]) ?_
    have h : -C ≤ U j x + Real.log (f 0) := by
      linarith [hl j x, mul_nonneg hb.le (norm_nonneg x)]
    unfold R
    linarith [mul_le_mul_of_nonneg_left h ht.1.le]
  · intro j
    have hc := (profile_smooth k (scale_pos j) t a (Real.log (f 0)) 0).continuous
    exact continuous_const.mul ((hc.comp (hs j)).neg.rexp)
  · intro j
    exact (H_smooth (scale j) t a (Real.log (f 0))).continuous.comp (hs j)
  · intro j x
    have hh := H_pos (scale_pos j) t a (Real.log (f 0)) (U j x)
    refine (mul_le_mul_of_nonneg_left (raw_le k (scale_pos j) t a (Real.log (f 0)) (U j x))
      hp.le).trans ?_
    simp only [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    rw [← mul_assoc (Real.exp ((1 - t) * C))]
    exact mul_le_mul_of_nonneg_right (envelope ht (hl j x)) (pow_nonneg hh.le _)
  · filter_upwards [hu] with x hx
    exact pointwise hf hk ht ha x (u := fun j => U j x) hx

/-- Section 8, approximation for interior times. The strict inequality t < 1
retains a positive multiple of the original Hessian and exponential tail.
No regularization of the scalar test or extra quadratic term is needed. -/
theorem mixedVariance (hsm : Curvature.SmoothMixed) (hkm : Published.KippMilmanApprox)
    (hn : 1 ≤ n) (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    WidthDual.MixedVariance (Observation.cond f k t a) (normWidth f k t a) k := by
  obtain ⟨p,A,b,hA,hb,hp,htend,hdom⟩ := hkm hn f hf
  unfold RegularLaw at hp
  choose U α β hreg using hp
  have hU (j : ℕ) (x : Vec n) := (hreg j).2.1 x
  have hl (j : ℕ) (x : Vec n) :
      b * ‖x‖ - (Real.log A - Real.log (f 0)) ≤ U j x + Real.log (f 0) := by
    have he : Real.exp (-U j x) ≤ Real.exp (Real.log A + -b * ‖x‖) := by
      rw [← hU, Real.exp_add, Real.exp_log hA]
      exact hdom j x
    linarith [Real.exp_le_exp.mp he]
  have hu : ∀ᵐ x ∂volume, Tendsto (fun j => Real.exp (-U j x)) atTop (𝓝 (f x)) := by
    simpa only [hU] using htend
  have Happrox := make_approx hf hk ht ha U (fun j => (hreg j).2.2.1.continuous) hb hl hu
  have hg := cond_law hf hk ht.1 ht.2.le ha
  have hr := widthMean_pos hf hk ht.1 ha
  refine Happrox.transfer hg hr (fun j => ?_)
  exact smooth_mixed hsm hn hk (hreg j) (scale_pos j) ht hb (hl j) hr
    (factor_pos hf hk ht.1 ha) (a := a) (fun _ => rfl) ((Happrox.mass hg).1 j)

end SharpSlicing.WidthApprox

end
