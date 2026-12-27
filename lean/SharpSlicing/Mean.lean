-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Potential

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Law

variable {n : ℕ} {f : Density n}

/-- A linear lower bound on the dilation, obtained by applying exp(u) ≥ 1+u
at u = (1-r)V(x). -/
theorem dilation_lower (hf : Law f) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (x : Vec n) :
    f x + (1-r)*(potential f x * f x) ≤ f (r • x) := by
  rcases (hf.nonneg x).eq_or_lt with he | hx
  · simpa [← he] using hf.nonneg (r • x)
  have hy : 0 < f (r • x) := by
    simpa using hf.concave.1 hx hf.pos_zero hr.le (sub_nonneg.mpr hr1)
      (show r + (1-r) = 1 by ring)
  have hlog := hf.concave.2 hx hf.pos_zero hr.le (sub_nonneg.mpr hr1)
    (show r + (1-r) = 1 by ring)
  simp only [smul_zero, add_zero, smul_eq_mul] at hlog
  have h : (1-r)*potential f x ≤ Real.log (f (r • x)/f x) := by
    rw [Real.log_div hy.ne' hx.ne', potential]
    linarith
  have hh := (Real.add_one_le_exp _).trans ((Real.le_log_iff_exp_le (div_pos hy hx)).mp h)
  linarith only [(le_div_iff₀ hx).mp hh]

theorem dilation_mass (hf : Law f) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (1 + (1-r)*meanV f)*r^n ≤ 1 := by
  have h : (∫ x, f x + (1-r)*(potential f x * f x)) ≤ ∫ x, f (r • x) :=
    integral_mono (hf.int.add (hf.first_integrable.const_mul _))
      (hf.int.comp_smul hr.ne') (hf.dilation_lower hr hr1)
  rw [integral_add hf.int (hf.first_integrable.const_mul _), integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le), hf.mass,
    smul_eq_mul,mul_one] at h
  simp only [Vec, Module.finrank_pi, Fintype.card_fin] at h
  exact (le_div_iff₀ (pow_pos hr n)).mp (by rw [one_div]; exact h)

/-- The mean of the normalized potential is at most the dimension. -/
theorem mean_le (hf : Law f) : meanV f ≤ n := by
  let F := fun r : ℝ => (1+(1-r)*meanV f)*r^n
  have hd : HasDerivAt F ((n : ℝ)-meanV f) 1 := by
    have hi := hasDerivAt_id' (1:ℝ)
    convert ((((hi.const_sub 1).mul_const (meanV f)).const_add 1).mul (hi.pow n)) using 1
    simp
    ring
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  apply sub_nonneg.mp
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with r hrl hr
  have hle : r ≤ 1 := (show r < 1 from hrl).le
  rw [slope_comm, slope_def_field]
  apply div_nonneg _ (sub_nonneg.mpr hle)
  have hone : F 1 = 1 := by simp [F]
  rw [hone]
  exact sub_nonneg.mpr (hf.dilation_mass hr hle)

end Law

end SharpSlicing

end
