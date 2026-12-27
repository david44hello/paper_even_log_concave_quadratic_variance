-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.EvenGap

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Tests

/-- Lemma 2.2 for any admissible smooth target. Normalization is explicit
in the denominators. The proof only invokes the compact form of (2.7). -/
theorem mixed_estimate (hk : Published.KippMilman) (hw : Published.KippCompact)
    (hu : Published.KippUnique) (hp : Published.EvenGaussianGap)
    {n : ℕ} (hn : 1 ≤ n) {f V φ : Density n} {α β : ℝ}
    (hr : Regular f V α β) (ht : Transport f α β φ) :
    let J := hessian φ
    0 < scale J ∧ 0 ≤ fluct J / scale J ∧ fluct J / scale J ≤ 8/11 ∧
    7/2 * (massZ J / scale J) ≤ 1 + Real.sqrt (1-11*(fluct J / scale J)/8) := by
  let _ : IsProbabilityMeasure (normal n) := by unfold normal; infer_instance
  have hd := data_of_transport hk hw hn hr ht
  have hpos := pos_hess ht.1 ht.2.2.2
    (inv_pos.mpr (Real.sqrt_pos.mpr (hr.2.2.2.1.trans_le hr.2.2.2.2.1)))
  have hA := Jmean_pos hd.bound hpos
  have ha := scale_pos hn hA
  refine ⟨ha, mixed_transport hd ha ?_ ?_⟩
  · intro x
    exact localBound_of_diagonalBound diagonalBound (hpos x)
      (curvature_psd hr.2.2.1 ht.1 hr.2.2.2.2.2 hr.2.2.2.1 x)
      hA.posSemidef (hess_slots_symm ht.1 x)
  · exact square_gap hp hn hd.smooth (hess_even hu hn hr ht) hd.symm hd.bound hd.gradient

end Tests

end SharpSlicing

end
