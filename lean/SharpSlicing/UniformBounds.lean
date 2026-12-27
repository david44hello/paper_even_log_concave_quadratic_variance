-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Hessian

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff Matrix
namespace Tests

variable {n : ℕ}

theorem diag_of_bound {A : Mat n} {b : ℝ}
    (hu : ∀ v : Vec n, quad A v ≤ b*normSq v) (i : Fin n) : A i i ≤ b := by
  have h := hu (Pi.single i 1)
  rw [Variance.quad_dot, Matrix.mulVec_single_one] at h
  simpa [dotProduct,normSq, Pi.single_apply,ite_pow,zero_pow] using h

theorem abs_of_diag {A : Mat n} (ha : A.PosSemidef) {b : ℝ}
    (hd : ∀ i, A i i ≤ b) (i j : Fin n) : |A i j| ≤ b := by
  have h (v : Vec n) : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
    simpa only [star_trivial] using ha.dotProduct_mulVec_nonneg v
  let e := fun k : Fin n => (Pi.single k (1:ℝ) : Vec n)
  have hp := h (e i + e j)
  have hm := h (e i - e j)
  simp only [e,Matrix.mulVec_add,Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct, Matrix.mulVec_single_one, single_dotProduct,one_mul] at hp hm
  change 0 ≤ A i i + A j i + (A i j + A j j) at hp
  change 0 ≤ A i i - A j i - (A i j - A j j) at hm
  have hj : A j i = A i j := (Matrix.isHermitian_iff_isSymm.mp ha.isHermitian).apply i j
  exact abs_le.mpr ⟨by linarith [hd i,hd j],by linarith [hd i,hd j]⟩

theorem inv_diag {A : Mat n} (hA : A.PosDef) {a : ℝ} (ha : 0 < a)
    (hl : ∀ v : Vec n, a*normSq v ≤ quad A v) (i : Fin n) : A⁻¹ i i ≤ a⁻¹ := by
  let v : Vec n := A⁻¹ *ᵥ Pi.single i 1
  have hv : A *ᵥ v = Pi.single i 1 := by
    unfold v
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
      Matrix.one_mulVec]
  have hi : v i = A⁻¹ i i := by simp [v]
  have h := hl v
  rw [Variance.quad_dot,hv,dotProduct_single,mul_one] at h
  have hs : v i ^ 2 ≤ normSq v :=
    Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← hi,← one_div,le_div_iff₀ ha]
  by_contra! hlt
  have hpos : 0 < v i := pos_of_mul_pos_left (zero_lt_one.trans hlt) ha.le
  nlinarith [mul_lt_mul_of_pos_right hlt hpos, mul_le_mul_of_nonneg_left hs ha.le]

theorem hess_bound {φ : Density n} {a b : ℝ}
    (hf : ContDiff ℝ ∞ φ) (ha : 0 < a) (h : hessianBounds φ a b)
    (μ : Measure (Vec n)) [IsFiniteMeasure μ] :
    Entries μ ⊤ (hessian φ) ∧ Entries μ ⊤ (fun x => (hessian φ x)⁻¹) := by
  have hj (x) := pos_hess hf h ha x
  have hc (i j : Fin n) : Continuous (fun x => hessian φ x i j) := (hess_smooth hf i j).continuous
  constructor
  · intro i j
    exact MemLp.of_bound (hc i j).aestronglyMeasurable b (ae_of_all μ fun x =>
      abs_of_diag (hj x).posSemidef (diag_of_bound fun v => (h x v).2) i j)
  · intro i j
    have hcont : Continuous (fun x => (hessian φ x)⁻¹ i j) := by
      have hh : Continuous (hessian φ) := continuous_matrix hc
      have hh' : Continuous (fun x => (hessian φ x)⁻¹) := by
        refine continuous_iff_continuousAt.mpr fun x => ?_
        apply (continuousAt_matrix_inv _ _).comp hh.continuousAt
        simp_rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (hj x).det_pos.ne'
      exact hh'.matrix_elem i j
    exact MemLp.of_bound hcont.aestronglyMeasurable a⁻¹ (ae_of_all μ fun x =>
      abs_of_diag (hj x).inv.posSemidef (inv_diag (hj x) ha fun v => (h x v).1) i j)

end Tests

end SharpSlicing

end
