-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ}

theorem marginal_formula (f : Density n) (s : ℝ) (x : Vec n) :
    (∫ y : ℝ, intervalLaw f s (Fin.snoc x y)) =
    f x * width f s x / avg f (width f s) := by
  let r : ℝ := 1 - s * centered f x
  have hr : r = 1 - s * centered f x := rfl
  have hcond : ∀ y : ℝ, (|y| + s * centered f x ≤ 1) ↔ y ∈ Icc (-r) r := by
    intro y
    rw [mem_Icc, ← abs_le]
    constructor <;> intro h <;> linarith [hr]
  have hfun : ∀ y : ℝ, intervalLaw f s (Fin.snoc x y) =
      (Icc (-r) r).indicator (fun _ => f x / (2 * avg f (width f s))) y := by
    intro y
    simp only [intervalLaw, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Set.indicator_apply]
    by_cases hy : y ∈ Icc (-r) r
    · rw [ite_eq_left ((hcond y).mpr hy), ite_eq_left hy]
    · rw [ite_eq_right (mt (hcond y).mp hy), ite_eq_right hy]
  simp_rw [hfun]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, measureReal_def,
    Real.volume_Icc]
  have hvol : (ENNReal.ofReal (r - -r)).toReal = 2 * width f s x := by
    rw [ENNReal.toReal_ofReal', width, ← hr]
    simp only [max_def]
    split_ifs <;> linarith
  rw [hvol, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

end SharpSlicing

end
