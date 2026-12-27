-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Even

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped Matrix

namespace Tests
variable {n : ℕ} {μ : Measure (Vec n)} {J : Field n}

/-- Quadratic forms commute with the componentwise mean. -/
theorem quad_mean [IsFiniteMeasure μ] (hJ : Entries μ ⊤ J) (v : Vec n) :
    quad (mean μ J) v = ∫ x, quad (J x) v ∂μ := by
  have h (i j : Fin n) : Integrable (fun x => J x i j * v i * v j) μ :=
    (((hJ i j).integrable le_top).mul_const _).mul_const _
  unfold quad
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => h i j]
  simp only [integral_mul_const,mean,Matrix.of_apply]

theorem mean_psd [IsFiniteMeasure μ] (hJ : Entries μ ⊤ J)
    (hp : ∀ x, (J x).PosSemidef) : (mean μ J).PosSemidef := by
  have hs (x : Vec n) := Matrix.isHermitian_iff_isSymm.mp (hp x).isHermitian
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (mean_symm μ hs), ?_⟩
  intro v
  rw [star_trivial,← Variance.quad_dot,quad_mean hJ]
  apply integral_nonneg
  intro x
  change 0 ≤ quad (J x) v
  rw [Variance.quad_dot]
  simpa only [star_trivial] using (hp x).dotProduct_mulVec_nonneg v

theorem Jmean_pos [IsProbabilityMeasure (normal n)] (hJ : Entries (normal n) ⊤ J)
    (hp : ∀ x, (J x).PosDef) : (Jmean J).PosDef := by
  have h2 (x : Vec n) : (J x * J x).PosDef := by
    have hs := Matrix.isHermitian_iff_isSymm.mp (hp x).isHermitian
    have hself := Matrix.PosSemidef.mul_mul_conjTranspose_same
      (Matrix.PosSemidef.one : (1 : Mat n).PosSemidef) (J x)
    rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial,hs.eq] at hself
    exact hself.posDef_iff_isUnit.mpr ((hp x).isUnit.mul (hp x).isUnit)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(mean_psd hJ.square (fun x => (h2 x).posSemidef)).isHermitian,?_⟩
  intro v hv
  rw [star_trivial,← Variance.quad_dot,Jmean,quad_mean hJ.square]
  have hpos (x : Vec n) : 0 < quad (J x * J x) v := by
    rw [Variance.quad_dot]
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp (h2 x)).2 hv
  have hi : Integrable (fun x => quad (J x * J x) v) (normal n) := by
    unfold quad
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (((hJ.square i j).integrable le_top).mul_const _).mul_const _
  rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hi]
  have he : Function.support (fun x => quad (J x * J x) v) = univ :=
    eq_univ_of_forall fun x => (hpos x).ne'
  simp [he]

theorem scale_pos (hn : 1 ≤ n) (h : (Jmean J).PosDef) : 0 < scale J := by
  have he := Matrix.isHermitian_iff_isSymm.mp h.isHermitian
  rw [scale,← show frobSq (Jmean J) = (Jmean J * Jmean J).trace from
    by rw [frob_trace,he.eq]]
  let i : Fin n := ⟨0,hn⟩
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (show 0 < Jmean J i i from h.diag_pos).ne'⟩⟩

end Tests

end SharpSlicing

end
