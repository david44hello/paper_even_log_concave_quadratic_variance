-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.PullRegular
public import SharpSlicing.SmoothSign
public import SharpSlicing.MixedLimit

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Curvature

open WidthDual SharpSlicing.Affine
open scoped Matrix MatrixOrder

variable {n k : ℕ} {f W w : Density n} {α β : ℝ}

def SignMixed : Prop :=
  ∀ {n k : ℕ}, 1 ≤ n → 3 ≤ k → ∀ {f W w : Density n} {α β : ℝ}, Regular f W α β →
    BoundedWidth w → RankOne W w k → ∀ D : Mat n, D.IsSymm → D * D.transpose = 1 →
    ∀ F, IsTest F → var f (quad D + F ∘ w) ≤
      549/100 * (cov f * cov f).trace + energy f w F / k

theorem mixed_iso (hs : SignMixed) (hn : 1 ≤ n) (hk : 3 ≤ k)
    (hr : Regular f W α β) (hw : BoundedWidth w) (hR : RankOne W w k)
    (hi : cov f = 1) {M : Mat n} (hM : M.IsSymm) {F : ℝ → ℝ} (hF : IsTest F) :
    var f (quad M + F ∘ w) ≤ 549/100 * (M*M).trace + energy f w F / k := by
  apply invertible_mixed hr.1 (hw.mem hr.1 hF).1 M hM
  intro N hN hn'
  obtain ⟨A,D,hA,he,hD,ho,hada⟩ := Variance.abs_factorization N hN hn'
  obtain ⟨T,hT⟩ := exists_transform hA
  obtain ⟨a,b,ht⟩ := regular_image hr T
  have h := hs hn hk ht (hw.image T)
    (rank_pull hr.2.2.1 hw.smooth hR _ _) D hD ho F hF
  have hat := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  rw [cov_transform T hr.1.int_coord_pair,hi,Matrix.mul_one,hT,hat.eq,he,
    var_transform,energy,avg_transform] at h
  simp only [Pi.add_apply,Function.comp_apply,quad_comp T,hT,hat.eq,hada,
    T.symm_apply_apply] at h
  exact h

theorem whitening_map (hf : Law f) :
    ∃ A : Vec n ≃ₗ[ℝ] Vec n, cov (transform A f) = 1 ∧
      ∀ x, A x = (CFC.sqrt (cov f))⁻¹ *ᵥ x := by
  let S := CFC.sqrt (cov f)
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSS : S*S = cov f := CFC.sqrt_mul_sqrt_self _ hf.posDef.posSemidef.nonneg
  have hu : IsUnit S := by
    apply ((Commute.refl S).isUnit_mul_iff.mp ?_).1
    rw [hSS]
    exact hf.posDef.isUnit
  obtain ⟨A,hA⟩ := exists_transform (hS.posDef_iff_isUnit.mpr hu).inv
  have hat := Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian
  refine ⟨A,?_,fun x => by rw [← mat_mulVec A,hA]⟩
  rw [cov_transform A hf.int_coord_pair,hA,hat.eq,← hSS,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),Matrix.one_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]

theorem smooth_of_sign (hs : SignMixed) : SmoothMixed := by
  intro n hn f W w α β k hk hr hw hb hR
  have hw' : BoundedWidth w := ⟨hw,hb⟩
  apply mixedVariance_of_whitened hr.1
  obtain ⟨A,hi,hA⟩ := whitening_map hr.1
  obtain ⟨a,b,ht⟩ := regular_image hr A
  intro M hM F hF
  have h := mixed_iso hs hn hk ht (hw'.image A) (rank_pull hr.2.2.1 hw hR _ _) hi hM hF
  rw [var_transform,energy,avg_transform] at h
  simp only [Function.comp_apply,Pi.add_apply,A.symm_apply_apply] at h
  simp only [← hA,energy]
  exact h

theorem smooth_mixed (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hden : Published.BartheKlartagDensity) (hbo : Published.BartheKlartagBochner)
    (hd : Published.GeneratorDense) : SmoothMixed := by
  apply smooth_of_sign
  intro n k hn h3 f W w α β hr hb hR D hD ho F hF
  exact smooth_sign_mixed hk hspec hden hbo hd (proposition_2_1 hk hspec)
    hn (by omega) hr hb hR hD ho hF

end Curvature

end SharpSlicing

end
