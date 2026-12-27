-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.PullHessian
public import SharpSlicing.WidthSmooth

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff
namespace Curvature
open SharpSlicing.Affine

variable {n : ℕ} {W w f : Density n} {α β : ℝ}

theorem norm_control (A : Vec n ≃ₗ[ℝ] Vec n) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ v, normSq (A v) ≤ K * normSq v := by
  refine ⟨1+frobSq (mat A),le_add_of_nonneg_right (frobSq_nonneg _),fun v => ?_⟩
  have hv : 0 ≤ normSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hv)
  unfold frobSq normSq
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mat_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (mat A i) v

theorem pull_bounds (hs : ContDiff ℝ ∞ W) (ha : 0 < α) (hab : α ≤ β)
    (hb : hessianBounds W α β) (A : Vec n ≃ₗ[ℝ] Vec n) (c : ℝ) :
    ∃ a b, 0 < a ∧ a ≤ b ∧ hessianBounds (fun x => W (A x)+c) a b := by
  obtain ⟨K,hK,hk⟩ := norm_control A
  obtain ⟨D,hD,hd⟩ := norm_control A.symm
  have hd0 := zero_lt_one.trans_le hD
  have hb0 := ha.trans_le hab
  refine ⟨α/D,β*K,div_pos ha hd0,?_,fun x v => ?_⟩
  · exact (div_le_self ha.le hD).trans (hab.trans (le_mul_of_one_le_right hb0.le hK))
  rw [linear_hessian hs]
  refine ⟨le_trans ?_ (hb (A x) (A v)).1,(hb (A x) (A v)).2.trans ?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ hd0,mul_assoc,mul_comm (normSq _)]
    apply mul_le_mul_of_nonneg_left _ ha.le
    simpa only [A.symm_apply_apply] using hd (A v)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk v) hb0.le

theorem regular_image (hr : Regular f W α β) (A : Vec n ≃ₗ[ℝ] Vec n) :
    ∃ a b, Regular (transform A f)
      (fun y => W (A.symm y) + Real.log |(A : Vec n →ₗ[ℝ] Vec n).det|) a b := by
  let c := Real.log |(A : Vec n →ₗ[ℝ] Vec n).det|
  obtain ⟨hf,he,hs,ha,hab,hb⟩ := hr
  obtain ⟨a,b,ha',hab',hb'⟩ := pull_bounds hs ha hab hb A.symm c
  refine ⟨a,b,law_transform A hf,?_,(hs.comp A.symm.toContinuousLinearEquiv.contDiff).add
    contDiff_const,ha',hab',hb'⟩
  intro x
  rw [transform_apply,he,neg_add,Real.exp_add,Real.exp_neg c,Real.exp_log (abs_det_pos A),
    div_eq_mul_inv]

theorem BoundedWidth.image (hw : BoundedWidth w) (A : Vec n ≃ₗ[ℝ] Vec n) :
    BoundedWidth (fun y => w (A.symm y)) := by
  obtain ⟨c,C,hc,hb⟩ := hw.bounds
  exact ⟨hw.smooth.comp A.symm.toContinuousLinearEquiv.contDiff,c,C,hc,fun _ => hb _⟩

end Curvature

end SharpSlicing

end
