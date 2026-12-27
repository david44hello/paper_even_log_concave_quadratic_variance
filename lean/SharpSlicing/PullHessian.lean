-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.RankOne
public import SharpSlicing.Composition

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff

namespace Curvature
open Tests Gaussian

variable {n : ℕ} {V : Density n}

theorem second_line (hV : ContDiff ℝ ∞ V) (x v : Vec n) :
    quad (hessian V x) v = fderiv ℝ (fun y => fderiv ℝ V y v) x v := by
  have hs : ContDiff ℝ ∞ (fderiv ℝ V) := hV.fderiv_right (by simp)
  rw [fderiv_clm_apply (hs.differentiable (by simp) x) (differentiableAt_const _)]
  simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add]
  have hslot (i j : Fin n) : hessian V x i j =
      fderiv ℝ (fderiv ℝ V) x (Pi.single j 1) (Pi.single i 1) := partial_two hV x i j
  let D := fderiv ℝ (fderiv ℝ V) x
  change _ = D v v
  rw [expand_linear (D v) v]
  apply Finset.sum_congr rfl
  intro i _
  change _ = v i * D.flip (Pi.single i 1) v
  rw [expand_linear (D.flip (Pi.single i 1)) v,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hslot]
  change _ = v i * (v j * D (Pi.single j 1) (Pi.single i 1))
  unfold D
  ring

theorem linear_diff (hV : ContDiff ℝ ∞ V) (A : Vec n ≃ₗ[ℝ] Vec n) (c : ℝ)
    (x v : Vec n) : fderiv ℝ (fun y => V (A y) + c) x v =
      fderiv ℝ V (A x) (A v) := by
  let L := A.toContinuousLinearEquiv.toContinuousLinearMap
  have h := (((hV.differentiable (by simp)) (A x)).hasFDerivAt.comp x L.hasFDerivAt).add_const c
  change fderiv ℝ (fun y => (V ∘ A) y + c) x v = _
  rw [h.fderiv]
  rfl

theorem linear_deriv (hV : ContDiff ℝ ∞ V) (A : Vec n ≃ₗ[ℝ] Vec n)
    (x v : Vec n) : fderiv ℝ (fun y => V (A y)) x v = fderiv ℝ V (A x) (A v) := by
  simpa only [add_zero] using linear_diff hV A 0 x v

theorem linear_hessian (hV : ContDiff ℝ ∞ V) (A : Vec n ≃ₗ[ℝ] Vec n) (c : ℝ)
    (x v : Vec n) :
    quad (hessian (fun y => V (A y) + c) x) v = quad (hessian V (A x)) (A v) := by
  have hc : ContDiff ℝ ∞ (fun y => V (A y)+c) :=
    (hV.comp A.toContinuousLinearEquiv.contDiff).add contDiff_const
  have hs : ContDiff ℝ ∞ (fun y => fderiv ℝ V y (A v)) :=
    (hV.fderiv_right (by simp)).clm_apply contDiff_const
  rw [second_line hc,second_line hV]
  simp_rw [linear_diff hV A c]
  exact linear_deriv hs A x v

theorem rank_pull {k : ℕ} {w : Density n} (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w)
    (hr : RankOne V w k) (A : Vec n ≃ₗ[ℝ] Vec n) (c : ℝ) :
    RankOne (fun y => V (A y) + c) (fun y => w (A y)) k := by
  intro x v
  rw [linear_hessian hV,linear_deriv hw]
  exact hr _ _

end Curvature

end SharpSlicing

end
