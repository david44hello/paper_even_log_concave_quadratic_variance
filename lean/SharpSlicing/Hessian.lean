-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.MixedTransport
public import SharpSlicing.Change

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff Matrix

namespace Tests

variable {n : ℕ} {V φ : Density n} {α β : ℝ}

theorem partial_smooth (hf : ContDiff ℝ ∞ φ) (i : Fin n) : ContDiff ℝ ∞ (partialD φ i) :=
  by
    have h : ContDiff ℝ ∞ (fderiv ℝ φ) := hf.fderiv_right (by simp)
    exact h.clm_apply contDiff_const

theorem partial_two (hf : ContDiff ℝ ∞ φ) (x : Vec n) (i j : Fin n) :
    partialD (partialD φ i) j x =
      fderiv ℝ (fderiv ℝ φ) x (Pi.single j 1) (Pi.single i 1) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ φ) := hf.fderiv_right (by simp)
  unfold partialD
  rw [fderiv_clm_apply (h.differentiable (by simp) x) (differentiableAt_const _)]
  simp

theorem partial_commute (hf : ContDiff ℝ ∞ φ) (x : Vec n) (i j : Fin n) :
    partialD (partialD φ i) j x = partialD (partialD φ j) i x := by
  rw [partial_two hf,partial_two hf]
  exact (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) _ _

theorem hess_smooth (hf : ContDiff ℝ ∞ φ) : Smooth (hessian φ) :=
  fun i j => partial_smooth (partial_smooth hf i) j

theorem hess_symm (hf : ContDiff ℝ ∞ φ) (x : Vec n) : (hessian φ x).IsSymm :=
  Matrix.IsSymm.ext fun i j => partial_commute hf x j i

theorem hess_slots_symm (hf : ContDiff ℝ ∞ φ) (x : Vec n) :
    Symmetric (slots (hessian φ) x) := by
  constructor
  · intro i j k
    change partialD (partialD (partialD φ i) j) k x = partialD (partialD (partialD φ j) i) k x
    rw [show partialD (partialD φ i) j = partialD (partialD φ j) i from
      funext fun y => partial_commute hf y i j]
  · intro i j k
    exact partial_commute (partial_smooth hf i) x j k

theorem normSq_pos {x : Vec n} (hx : x ≠ 0) : 0 < normSq x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem pos_hess (hf : ContDiff ℝ ∞ φ) (h : hessianBounds φ α β)
    (ha : 0 < α) (x : Vec n) : (hessian φ x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hess_symm hf x), ?_⟩
  intro v hv
  rw [star_trivial,← Variance.quad_dot]
  exact (mul_pos ha (normSq_pos hv)).trans_le (h x v).1

theorem curvature_psd (hv : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ φ)
    (h : hessianBounds V α β) (ha : 0 < α) (x : Vec n) :
    (curvature V (grad φ) x).PosSemidef := by
  have hp := (pos_hess hv h ha (grad φ x)).posSemidef.mul_mul_conjTranspose_same (hessian φ x)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, (hess_symm hf x).eq] at hp
  exact hp

end Tests

end SharpSlicing

end
