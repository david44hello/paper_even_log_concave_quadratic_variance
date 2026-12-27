-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Equivalence
public import SharpSlicing.Lift

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

theorem cube_padded_zero (n : ℕ) : padded (cube 0) n = cube (0+n) := by
  ext z
  have hfirst : (fun i : Fin 0 => z (Fin.castAdd n i)) ∈ cube 0 :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  change (_ ∧ _) ↔ _
  rw [and_iff_right hfirst]
  constructor
  · rintro ⟨hl,hu⟩
    constructor
    · intro i
      refine Fin.addCases (m := 0) (n := n) (fun j => Fin.elim0 j) (fun j => hl j) i
    · intro i
      refine Fin.addCases (m := 0) (n := n) (fun j => Fin.elim0 j) (fun j => hu j) i
  · rintro ⟨hl,hu⟩
    exact ⟨fun i => hl (Fin.natAdd 0 i), fun i => hu (Fin.natAdd 0 i)⟩

theorem gap_cube_zero : gap (uniform (cube 0)) = 0 := by
  have hvol : volume.real (cube 0) = 1 := by
    rw [cube, measureReal_def, Real.volume_Icc_pi]
    simp
  rw [gap, phi, (cube_body 0).entropy_uniform, hvol, Matrix.det_isEmpty]
  simp

theorem gap_cube (n : ℕ) : gap (uniform (cube n)) = 0 := by
  have h := (padded_gap (k := n) (cube_body 0)).trans gap_cube_zero
  rw [cube_padded_zero, Nat.zero_add] at h
  exact h

/-- With the quantitative theorem, all dimensions from n+11 onward work. -/
theorem eventual_strict_of_quantitative (hl : QuantitativeLift) : EventualStrict := by
  intro n hn f hf hnu
  obtain ⟨c,hc,h⟩ := hl
  obtain ⟨B,hB,hg⟩ := h hn f hf
  have hlt := sub_pos.mp ((mul_pos hc (positive_gain hn hf hnu)).trans_le hg)
  filter_upwards [eventually_ge_atTop (n+11)] with N hN
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
  refine ⟨padded B k,padded_body hB,?_⟩
  rw [padded_phi hB]
  exact neg_lt_neg_iff.mp hlt

theorem equivalence_of_lift (hl : QuantitativeLift) : SlicingEquivalence :=
  equivalence_of_strict (eventual_strict_of_quantitative hl)

theorem equivalence_of_improvement (hc : Published.CubeLimit)
    (hl : StrictImprovement) : SlicingEquivalence :=
  equivalence_of_strict (eventual_strict_of_improvement hc hl)

end SharpSlicing

end
