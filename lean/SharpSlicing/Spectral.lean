-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped MatrixOrder
namespace Variance

/-- Absorbing an invertible real symmetric matrix. The functions used for the
spectral calculus need only be continuous on the finite spectrum. -/
theorem abs_factorization {n : ℕ} (M : Mat n) (hM : M.IsSymm) (hu : IsUnit M.det) :
    ∃ A D : Mat n, A.PosDef ∧ (A*A)*(A*A) = M*M ∧
      D.IsSymm ∧ D*D.transpose = 1 ∧ A*D*A = M := by
  let r : ℝ → ℝ := fun x => Real.sqrt |x|
  let d : ℝ → ℝ := fun x => x/|x|
  let A := cfc r M
  let D := cfc d M
  have hi := (Matrix.isUnit_iff_isUnit_det M).mpr hu
  have hx (x : ℝ) (h : x ∈ spectrum ℝ M) : x ≠ 0 := by
    rintro rfl
    have he : (0:ℝ) ∉ spectrum ℝ M := by
      rw [spectrum.notMem_iff,map_zero,zero_sub]
      exact hi.neg
    exact he h
  have prod (a b : ℝ → ℝ) :
      cfc a M * cfc b M = cfc (a*b) M :=
    (cfc_mul a b M (M.finite_real_spectrum.continuousOn a)
      (M.finite_real_spectrum.continuousOn b)).symm
  have hid : cfc (id : ℝ → ℝ) M = M := cfc_id ℝ M hM
  have hA : A * A = cfc (fun x : ℝ => |x|) M := by
    unfold A
    rw [prod]
    exact cfc_congr fun x _ => Real.mul_self_sqrt (abs_nonneg x)
  have hAA : (A*A)*(A*A) = M*M := by
    rw [hA,prod]
    refine Eq.trans (b := cfc ((id : ℝ → ℝ)*id) M) (cfc_congr ?_) ?_
    · intro x _
      change |x| * |x| = x * x
      rw [← sq, sq_abs, sq]
    · rw [← prod,hid]
  have hunit : IsUnit A := by
    have h := (Commute.refl (A*A)).isUnit_mul_iff.mp
      (show IsUnit ((A*A)*(A*A)) by rw [hAA]; exact hi.mul hi)
    exact ((Commute.refl A).isUnit_mul_iff.mp h.1).1
  have hps : A.PosSemidef := by
    have h : 0 ≤ A := cfc_nonneg fun _ _ => Real.sqrt_nonneg _
    change (A-0).PosSemidef at h
    rwa [sub_zero] at h
  have hD : D.IsSymm := Matrix.isHermitian_iff_isSymm.mp (IsSelfAdjoint.cfc (R := ℝ))
  refine ⟨A,D,hps.posDef_iff_isUnit.mpr hunit,hAA,hD,?_,?_⟩
  · rw [hD.eq]
    unfold D
    rw [prod]
    refine (cfc_congr (g := (1 : ℝ → ℝ)) ?_).trans (cfc_one ℝ M hM)
    intro x h
    change x/|x| * (x/|x|) = 1
    rw [← sq,div_pow,sq_abs,div_self (pow_ne_zero _ (hx x h))]
  · unfold A D
    rw [prod,prod]
    refine (cfc_congr ?_).trans hid
    intro x h
    change Real.sqrt |x| * (x/|x|) * Real.sqrt |x| = x
    rw [mul_right_comm, Real.mul_self_sqrt (abs_nonneg x), mul_div_cancel₀ _ (abs_ne_zero.mpr (hx x h))]

end Variance

end SharpSlicing

end
