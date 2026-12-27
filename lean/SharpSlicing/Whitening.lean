-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Affine
public import SharpSlicing.Cube
public import SharpSlicing.Spectral
public import SharpSlicing.Derivatives
public import SharpSlicing.Variance

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped MatrixOrder

variable {n : ℕ}

theorem exists_transform {A : Mat n} (ha : A.PosDef) :
    ∃ L : Vec n ≃ₗ[ℝ] Vec n, Affine.mat L = A := by
  let h := (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ha.det_pos.ne')).invertible
  refine ⟨A.toLinearEquiv' h, ?_⟩
  change LinearMap.toMatrix' A.mulVecLin = A
  exact Matrix.toMatrix'_mulVecLin A

theorem abs_change {f : Density n} (hf : Law f) (hi : cov f = 1) (M : Mat n)
    (hM : M.IsSymm) (hu : IsUnit M.det)
    (h : ∀ g : Density n, Law g → Variance.signBound g) :
    var f (quad M) ≤ 549/100 * (M*M).trace := by
  obtain ⟨A,D,hA,he,hD,ho,hada⟩ := Variance.abs_factorization M hM hu
  obtain ⟨L,hL⟩ := exists_transform hA
  have hs := h _ (Affine.law_transform L hf) D hD ho
  have hat := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  rw [Affine.cov_transform L hf.int_coord_pair, hi, Matrix.mul_one, hL,hat.eq,he,
    Affine.var_transform] at hs
  simp_rw [Affine.quad_comp, hL, hat.eq,hada] at hs
  exact hs

/-- Whitening is used for the strict improvement, independently of the smoothing argument. -/
theorem exists_whitening {f : Density n} (hf : Law f) :
    ∃ L : Vec n ≃ₗ[ℝ] Vec n, cov (Affine.transform L f) = 1 := by
  let A := CFC.sqrt (cov f)
  have hc := hf.posDef
  have hp : 0 ≤ cov f := by
    change (cov f - 0).PosSemidef
    rw [sub_zero]
    exact hc.posSemidef
  have ha : 0 ≤ A := CFC.sqrt_nonneg _
  have hA : A.PosSemidef := by
    change (A-0).PosSemidef at ha
    rwa [sub_zero] at ha
  have hAA : A*A = cov f := CFC.sqrt_mul_sqrt_self _ hp
  have hunit : IsUnit A := by
    apply ((Commute.refl A).isUnit_mul_iff.mp ?_).1
    rw [hAA]
    exact hc.isUnit
  obtain ⟨L,hL⟩ := exists_transform (hA.posDef_iff_isUnit.mpr hunit)
  have hl := Affine.mat_symm_mul L
  have ht := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  rw [hL] at hl
  refine ⟨L.symm, ?_⟩
  rw [Affine.cov_transform _ hf.int_coord_pair, ← hAA, ← Matrix.mul_assoc,hl,
    Matrix.one_mul,← ht,← Matrix.transpose_mul,hl,Matrix.transpose_one]

theorem transfer_from_quantitative (h : QuantitativeLift) : Transfer :=
  transfer_of_lift h (fun _ _ hK hp => box_gap_of_cube hK hp (gap_cube _)
    (padded_cov_uniform_det_pos (cube_body _)))

end SharpSlicing

end
