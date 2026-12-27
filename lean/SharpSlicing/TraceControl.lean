-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationContinuity
public import SharpSlicing.ChaosOrder

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped Matrix MatrixOrder
namespace Observation

variable {n : ℕ}

theorem trace_rows (S B : Mat n) (hs : S.IsSymm) :
    (S*S*B).trace = ∑ i, S i ⬝ᵥ (B *ᵥ S i) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm S, Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    dotProduct,Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro i _
  simp only [fun j => hs.apply i j]

/-- Relative bounds on all quadratic forms control the logarithmic determinant
without using a bound for the norm of the inverse. -/
theorem trace_relative {C B : Mat n} (hc : C.PosDef) {K : ℝ}
    (h : ∀ v : Vec n, |v ⬝ᵥ (B *ᵥ v)| ≤ K * (v ⬝ᵥ (C *ᵥ v))) :
    |(C⁻¹ * B).trace| ≤ K * (n:ℝ) := by
  let S := CFC.sqrt C⁻¹
  have hs : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have he : S * S = C⁻¹ := CFC.sqrt_mul_sqrt_self _ hc.inv.posSemidef.nonneg
  have ht := Matrix.isHermitian_iff_isSymm.mp hs.isHermitian
  rw [← he,trace_rows _ _ ht]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (S i))) ?_
  rw [← Finset.mul_sum,← trace_rows _ _ ht,he,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc.det_pos.ne'), Matrix.trace_one]
  simp

end Observation

end SharpSlicing

end
