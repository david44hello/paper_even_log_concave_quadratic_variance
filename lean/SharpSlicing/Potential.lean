-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ} {f : Density n}

namespace Law

theorem int (hf : Law f) : Integrable f :=
  Integrable.of_integral_ne_zero (hf.mass ▸ one_ne_zero : (∫ x, f x) ≠ 0)

theorem exists_pos (hf : Law f) : ∃ x, 0 < f x := by
  by_contra! h
  have he : f = 0 := funext fun x => le_antisymm (h x) (hf.nonneg x)
  have hm := hf.mass
  simp [he] at hm

theorem pos_zero (hf : Law f) : 0 < f 0 := by
  obtain ⟨x, hx⟩ := hf.exists_pos
  have hneg : 0 < f (-x) := by rwa [hf.even]
  have hc1 := hf.concave.1
  have h := @hc1 x hx (-x) hneg
    (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

theorem le_mode (hf : Law f) (x : Vec n) : f x ≤ f 0 := by
  by_cases hx : 0 < f x
  · have hneg : 0 < f (-x) := by rwa [hf.even]
    have hc2 := hf.concave.2
    have h := @hc2 x hx (-x) hneg
      (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_neg, add_neg_cancel, smul_eq_mul, hf.even] at h
    apply (Real.log_le_log_iff hx hf.pos_zero).mp
    linarith
  · exact (le_of_not_gt hx).trans hf.pos_zero.le

theorem potential_nonneg (hf : Law f) {x : Vec n} (hx : 0 < f x) :
    0 ≤ potential f x :=
  sub_nonneg.mpr (Real.log_le_log hx (hf.le_mode x))

theorem mean_nonneg (hf : Law f) : 0 ≤ meanV f := by
  apply integral_nonneg
  intro x
  rcases (hf.nonneg x).eq_or_lt with h | h
  · simp [← h]
  · exact mul_nonneg (hf.potential_nonneg h) h.le

/-- Concavity along a ray dominates potential times density by an integrable dilation. -/
theorem first_moment_bound (hf : Law f) (x : Vec n) :
    ‖potential f x * f x‖ ≤ 2 * f ((1/2:ℝ) • x) := by
  rcases (hf.nonneg x).eq_or_lt with he | hx
  · rw [← he, mul_zero, norm_zero]
    exact mul_nonneg (by norm_num) (hf.nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.potential_nonneg hx) hx.le)]
  have hmid : 0 < f ((1/2:ℝ) • x) := by
    have hc1 := hf.concave.1
    simpa using @hc1 x hx (0) hf.pos_zero
      (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := hf.concave.2
  have h := @hc2 x hx (0) hf.pos_zero
    (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_zero, add_zero, smul_eq_mul] at h
  have hc := Real.log_le_sub_one_of_pos (div_pos hmid hx)
  rw [Real.log_div hmid.ne' hx.ne'] at hc
  have hle : potential f x ≤ 2 * f ((1/2:ℝ) • x) / f x := by
    unfold potential
    rw [mul_div_assoc]
    linarith
  exact (le_div_iff₀ hx).mp hle

theorem first_integrable (hf : Law f) : Integrable (fun x => potential f x * f x) := by
  have hmeas := hf.upper.measurable
  exact ((hf.int.comp_smul (show (1/2:ℝ) ≠ 0 by norm_num)).const_mul (2:ℝ)).mono'
    ((measurable_const.sub hmeas.log).mul hmeas).aestronglyMeasurable
    (ae_of_all _ hf.first_moment_bound)

theorem var_nonneg (hf : Law f) : 0 ≤ varV f :=
  integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hf.nonneg x)

end Law

end SharpSlicing

end
