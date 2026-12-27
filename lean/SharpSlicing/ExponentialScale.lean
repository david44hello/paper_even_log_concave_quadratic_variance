-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ExponentialScaleCov

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.ExponentialScale

theorem gap_eq (n : ℕ) :
    gap (density n) = 2 * Real.log n.factorial + 2 * n -
      n * Real.log (((n : ℝ) + 1) * (n + 2)) := by
  have h12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = (2 * 2) * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [gap, phi, entropy_eq, cov_eq, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    mul_one, Real.log_pow, Real.log_div (by positivity) (by positivity), Z,
    Real.log_mul (by positivity : (2 : ℝ)^n ≠ 0) (by positivity),
    Real.log_pow, h12]
  ring

private theorem gap_sub_log_eq {n : ℕ} (hn : 1 ≤ n) :
    gap (density n) - Real.log n =
      2 * Real.log (Stirling.stirlingSeq n) + Real.log 2 -
      n * Real.log (1 + 1 / (n : ℝ)) - n * Real.log (1 + 2 / (n : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have h (a : ℝ) (ha : 0 < a) :
      Real.log ((n : ℝ) + a) = Real.log n + Real.log (1 + a / n) := by
    rw [← Real.log_mul hn'.ne' (by positivity)]
    congr 1
    field_simp
  rw [gap_eq, Real.log_mul (by positivity) (by positivity), h 1 (by norm_num),
    h 2 (by norm_num), Stirling.log_stirlingSeq_formula,
    Real.log_mul (by positivity) hn'.ne', Real.log_div hn'.ne' (Real.exp_pos _).ne',
    Real.log_exp]
  ring

/-- Stirling's formula gives the limiting constant in the logarithmic asymptotic. -/
theorem gap_sub_log_limit :
    Tendsto (fun n : ℕ => gap (density n) - Real.log n) atTop
      (𝓝 (Real.log (2 * Real.pi) - 3)) := by
  have h (a : ℝ) :
      Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 + a / n)) atTop (𝓝 a) :=
    (Real.tendsto_mul_log_one_add_div_atTop a).comp tendsto_natCast_atTop_atTop
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have ht := (((hs.const_mul 2).add_const (Real.log 2)).sub (h 1)).sub (h 2)
  have hc : 2 * Real.log (Real.sqrt Real.pi) + Real.log 2 - 1 - 2 =
      Real.log (2 * Real.pi) - 3 := by
    rw [Real.log_sqrt Real.pi_pos.le, Real.log_mul (by positivity) Real.pi_pos.ne']
    ring
  rw [hc] at ht
  exact ht.congr' ((eventually_ge_atTop 1).mono fun n hn => (gap_sub_log_eq hn).symm)

theorem gap_sub_log_isBigO :
    (fun n : ℕ => gap (density n) - Real.log n) =O[atTop] (fun _ => (1 : ℝ)) :=
  gap_sub_log_limit.isBigO_one ℝ

theorem gap_div_log_varV_limit :
    Tendsto (fun n : ℕ => gap (density n) / Real.log (varV (density n))) atTop (𝓝 1) := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (gap_sub_log_limit.div_atTop hl).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
  rw [varV_eq, sub_div, div_self hn.ne', sub_add_cancel]

/-- If a lower bound grows faster than log v, every sufficiently large member
of this family violates it for every comparison body in a dimension satisfying
the geometric conjecture. -/
theorem improvement_lt_superlog {b : ℝ → ℝ}
    (hb : Tendsto (fun v => b v / Real.log v) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ {N : ℕ}, Slice N → ∀ K : Set (Vec N), Body K →
      gap (density n) - gap (uniform K) < b (varV (density n)) := by
  have hv : Tendsto (fun n : ℕ => varV (density n)) atTop atTop := by
    simp only [varV_eq]
    exact tendsto_natCast_atTop_atTop
  filter_upwards [gap_div_log_varV_limit.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    (hb.comp hv).eventually (eventually_gt_atTop 2),
    (Real.tendsto_log_atTop.comp hv).eventually (eventually_gt_atTop 0)] with n hg hb' hl
  intro N hs K hK
  have hk : 0 ≤ gap (uniform K) :=
    neg_nonneg.mpr ((hK.phi_nonpos_iff (padded_cov_uniform_det_pos hK)).mpr (hs K hK))
  exact (sub_le_self _ hk).trans_lt ((div_lt_div_iff_of_pos_right hl).mp (hg.trans hb'))

end SharpSlicing.ExponentialScale

end
