-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Zero

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ} {f : Density n}

namespace Law

theorem zero_interior (hf : Law f) : (0 : Vec n) ∈ interior {x | 0 < f x} := by
  obtain ⟨x,hx⟩ := hf.full
  have hneg : -x ∈ interior {y | 0 < f y} := by
    apply mem_interior_iff_mem_nhds.mpr
    have h := continuous_neg.continuousAt (x := -x)
    rw [ContinuousAt, neg_neg] at h
    filter_upwards [h (mem_interior_iff_mem_nhds.mp hx)] with y hy
    change 0 < f (-y) at hy
    rwa [hf.even] at hy
  have hc := hf.concave.1.interior
  simpa using @hc x hx (-x) hneg (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)

theorem potential_continuous_zero (hf : Law f) : ContinuousAt (potential f) 0 :=
  continuousAt_const.sub (hf.concave.continuousOn_interior.continuousAt
    (isOpen_interior.mem_nhds hf.zero_interior))

theorem sublevel_eq (_hf : Law f) (r : ℝ) (x : Vec n) :
    (0 < f x ∧ potential f x ≤ r) ↔ Real.exp (Real.log (f 0) - r) ≤ f x := by
  constructor
  · rintro ⟨hx,hr⟩
    rw [← Real.le_log_iff_exp_le hx]
    exact sub_le_comm.mp hr
  · intro h
    have hx := (Real.exp_pos _).trans_le h
    exact ⟨hx,sub_le_comm.mp ((Real.le_log_iff_exp_le hx).mpr h)⟩

theorem sublevel_body (hf : Law f) {r : ℝ} (hr : 0 < r) :
    Body {x | 0 < f x ∧ potential f x ≤ r} := by
  let S := {x | 0 < f x ∧ potential f x ≤ r}
  have he : S = f ⁻¹' Ici (Real.exp (Real.log (f 0) - r)) := Set.ext (hf.sublevel_eq r)
  have hclosed : IsClosed S := he.symm ▸ hf.upper.isClosed_preimage _
  have hc : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hlog := hf.concave.2 hx.1 hy.1 ha hb hab
    refine ⟨hf.concave.1 hx.1 hy.1 ha hb hab, ?_⟩
    have hxy := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    simp only [potential,smul_eq_mul] at hxy hlog ⊢
    rw [← add_mul, hab,one_mul] at hxy
    linarith only [hxy,hlog,congrArg (fun t : ℝ => t * Real.log (f 0)) hab]
  have hi : (interior S).Nonempty := by
    refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
    have h0 : potential f 0 < r := by simpa [potential]
    filter_upwards [mem_interior_iff_mem_nhds.mp hf.zero_interior,
      hf.potential_continuous_zero.eventually (gt_mem_nhds h0)] with x hx hxr
    exact ⟨hx,hxr.le⟩
  have hb : Bornology.IsBounded S := by
    apply (Measure.isBounded_iff_measure_ne_top_of_convex volume hc hi).mpr
    rw [he]
    exact (hf.int.measure_ge_lt_top (Real.exp_pos _)).ne
  exact ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed,hb⟩, hc,
    fun x => by simp only [mem_ofPred_eq, potential, hf.even], hi⟩

end Law

end SharpSlicing

end
