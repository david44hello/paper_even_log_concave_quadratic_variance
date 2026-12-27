-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ} {f : Density n}
theorem potential_dilation (hf : Law f) (hzero : 0 < f 0) (r : ℝ)
    (hr : 0 < r) (hr1 : r ≤ 1) (x : Vec n) (hx : 0 < f x) :
    0 < f (r • x) ∧ potential f (r • x) ≤ r * potential f x := by
  have hr0 : 0 ≤ r := hr.le
  have hr1' : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hsum : r + (1 - r) = 1 := by ring
  have h1 : r • x + (1 - r) • (0 : Vec n) = r • x := by
    rw [smul_zero, add_zero]
  have hmem : 0 < f (r • x) := by
    have h := hf.concave.1 hx hzero hr0 hr1' hsum
    rwa [h1] at h
  have hlog : r * Real.log (f x) + (1 - r) * Real.log (f 0) ≤ Real.log (f (r • x)) := by
    have h := hf.concave.2 hx hzero hr0 hr1' hsum
    simpa only [smul_eq_mul, h1] using h
  refine ⟨hmem, ?_⟩
  unfold potential
  linarith

theorem weighted_integrable (hf : Law f) (hzero : 0 < f 0)
    (hm : ∀ x, f x ≤ f 0) (k : ℕ) :
    Integrable (fun x => potential f x ^ k * Real.exp (potential f x/2) * f x) := by
  have hf_int : Integrable f := by
    by_contra h
    have h0 : (∫ x, f x) = 0 := integral_undef h
    linarith [hf.mass]
  have hdil : Integrable (fun x => f ((1 / 4 : ℝ) • x)) :=
    hf_int.comp_smul (by norm_num : (1 / 4 : ℝ) ≠ 0)
  let C : ℝ := (4 * ((k : ℝ) + 1)) ^ k
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hfm : Measurable f := hf.upper.measurable
  have hpot_meas : Measurable (potential f) :=
    measurable_const.sub (Real.measurable_log.comp hfm)
  have hmeas : AEStronglyMeasurable
      (fun x => potential f x ^ k * Real.exp (potential f x / 2) * f x) :=
    (((hpot_meas.pow_const k).mul
      (Real.continuous_exp.measurable.comp (hpot_meas.div_const 2))).mul hfm).aestronglyMeasurable
  refine (hdil.const_mul C).mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : 0 < f x
  · have hu : 0 ≤ potential f x := by
      unfold potential
      linarith [Real.log_le_log hx (hm x)]
    have hnonneg : 0 ≤ potential f x ^ k * Real.exp (potential f x / 2) * f x :=
      mul_nonneg (mul_nonneg (pow_nonneg hu k) (Real.exp_pos _).le) hx.le
    rw [Real.norm_of_nonneg hnonneg]
    have hpoly : potential f x ^ k ≤ C * Real.exp (potential f x / 4) := by
      have hm4 : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
      have h1 : potential f x / (4 * ((k : ℝ) + 1)) ≤
          Real.exp (potential f x / (4 * ((k : ℝ) + 1))) := by
        linarith [Real.add_one_le_exp (potential f x / (4 * ((k : ℝ) + 1)))]
      have h2 : (potential f x / (4 * ((k : ℝ) + 1))) ^ k ≤
          Real.exp (potential f x / (4 * ((k : ℝ) + 1))) ^ k := by
        have : 0 ≤ potential f x / (4 * ((k : ℝ) + 1)) := div_nonneg hu hm4.le
        gcongr
      have h3 : (k : ℝ) * (potential f x / (4 * ((k : ℝ) + 1))) ≤ potential f x / 4 := by
        refine le_of_mul_le_mul_right ?_ hm4
        rw [mul_assoc, div_mul_cancel₀ (potential f x) hm4.ne']
        have hring : potential f x / 4 * (4 * ((k : ℝ) + 1)) =
            (k : ℝ) * potential f x + potential f x := by ring
        linarith
      have h4 : (potential f x / (4 * ((k : ℝ) + 1))) ^ k ≤ Real.exp (potential f x / 4) :=
        calc (potential f x / (4 * ((k : ℝ) + 1))) ^ k
            ≤ Real.exp (potential f x / (4 * ((k : ℝ) + 1))) ^ k := h2
          _ = Real.exp ((k : ℝ) * (potential f x / (4 * ((k : ℝ) + 1)))) :=
              (Real.exp_natCast_mul k (potential f x / (4 * ((k : ℝ) + 1)))).symm
          _ ≤ Real.exp (potential f x / 4) := Real.exp_le_exp.mpr h3
      rw [div_pow] at h4
      have hpow : (0 : ℝ) < (4 * ((k : ℝ) + 1)) ^ k := by positivity
      have h5 := mul_le_mul_of_nonneg_right h4 hpow.le
      rw [div_mul_cancel₀ _ hpow.ne', mul_comm (Real.exp (potential f x / 4))] at h5
      exact h5
    obtain ⟨hpos4, hpot4⟩ :=
      potential_dilation hf hzero (1 / 4 : ℝ) (by norm_num) (by norm_num) x hx
    have hlog_ineq :
        3 * potential f x / 4 + Real.log (f x) ≤ Real.log (f ((1 / 4 : ℝ) • x)) := by
      unfold potential at hpot4 ⊢
      linarith
    have hexp_dil : Real.exp (3 * potential f x / 4) * f x ≤ f ((1 / 4 : ℝ) • x) := by
      have h := Real.exp_le_exp.mpr hlog_ineq
      rwa [Real.exp_add, Real.exp_log hx, Real.exp_log hpos4] at h
    have hexp_eq :
        Real.exp (potential f x / 4) * Real.exp (potential f x / 2) =
          Real.exp (3 * potential f x / 4) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc potential f x ^ k * Real.exp (potential f x / 2) * f x
        ≤ (C * Real.exp (potential f x / 4)) * Real.exp (potential f x / 2) * f x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le) hx.le
      _ = C * (Real.exp (3 * potential f x / 4) * f x) := by
          rw [← hexp_eq]
          ring
      _ ≤ C * f ((1 / 4 : ℝ) • x) :=
          mul_le_mul_of_nonneg_left hexp_dil hC
  · have hfx0 : f x = 0 := le_antisymm (not_lt.mp hx) (hf.nonneg x)
    simp only [hfx0, mul_zero, norm_zero]
    exact mul_nonneg hC (hf.nonneg _)

end SharpSlicing

end
