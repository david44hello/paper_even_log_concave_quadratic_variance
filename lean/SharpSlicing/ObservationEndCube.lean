-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Observation
public import SharpSlicing.Fiber
public import SharpSlicing.IntervalMoments
public import SharpSlicing.Uniform
public import SharpSlicing.Padding

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open SharpSlicing.Observation

namespace SharpSlicing.ObservationEnd

variable {n k : ℕ} {f : Density n} {a : ℝ}

/-! Volume and unnormalized moments of the vertical section. A negative
half-width gives an empty section whenever the dimension is positive. -/

def box (k : ℕ) (r : ℝ) : Set (Vec k) := {y | ∀ i, |y i| ≤ r}

theorem box_prod (r c : ℝ) (g : Fin k → ℝ → ℝ) :
    (∫ y : Vec k, (∏ i, g i (y i)) * (box k r).indicator (fun _ => c) y) =
      (∏ i, ∫ u : ℝ, g i u * (Icc (-r) r).indicator (fun _ => (1:ℝ)) u) * c := by
  rw [← integral_fin_nat_prod_volume_eq_prod (E := fun _ : Fin k => ℝ)
    (fun i u => g i u * (Icc (-r) r).indicator (fun _ => (1:ℝ)) u), ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  by_cases hy : y ∈ box k r
  · have hm (i : Fin k) : y i ∈ Icc (-r) r := abs_le.mp (hy i)
    simp only [indicator_of_mem hy, indicator_of_mem (hm _), mul_one]
  · obtain ⟨i,hi⟩ := not_forall.mp hy
    have hm : y i ∉ Icc (-r) r := mt abs_le.mpr hi
    rw [indicator_of_notMem hy, mul_zero, Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [indicator_of_notMem hm, mul_zero]), zero_mul]

theorem box_mass (k : ℕ) (r c : ℝ) :
    (∫ y : Vec k, (box k r).indicator (fun _ => c) y) = (2 * max r 0)^k * c := by
  simpa only [Finset.prod_const_one, one_mul, integral_indicator_Icc_const, mul_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    box_prod (k := k) r c (fun _ _ => 1)

theorem box_first (r c : ℝ) (i : Fin k) :
    (∫ y : Vec k, y i * (box k r).indicator (fun _ => c) y) = 0 := by
  have h := box_prod r c (fun j u => if j = i then u else 1)
  simp only [Fintype.prod_ite_eq'] at h
  rw [h, Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp [integral_mul_indicator_Icc_const]), zero_mul]

theorem box_second (r c : ℝ) (i j : Fin k) :
    (∫ y : Vec k, y i * y j * (box k r).indicator (fun _ => c) y) =
      (if i = j then r^2 / 3 else 0) * ((2 * max r 0)^k * c) := by
  have h := box_prod r c (fun l u => (if l = i then u else 1) * (if l = j then u else 1))
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq'] at h
  rw [h]
  by_cases hij : i = j
  · subst j
    have he (l : Fin k) :
        (∫ u : ℝ, (if l = i then u else 1) * (if l = i then u else 1) *
          (Icc (-r) r).indicator (fun _ => (1:ℝ)) u) =
          (if l = i then r^2 / 3 else 1) * (2 * max r 0) := by
      by_cases hl : l = i
      · simp only [hl, ite_true, integral_sq_mul_indicator_Icc_const]
        rcases le_total 0 r with hr | hr
        · rw [max_eq_left hr]
          ring
        · simp [max_eq_right hr]
      · simp only [ite_eq_right hl, one_mul, integral_indicator_Icc_const, mul_one]
    simp_rw [he]
    rw [Finset.prod_mul_distrib]
    simp only [Fintype.prod_ite_eq', Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ite_true, mul_assoc]
  · rw [ite_eq_right hij, zero_mul, Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [hij, integral_mul_indicator_Icc_const]), zero_mul]

/-- Split Lebesgue measure into the horizontal and vertical coordinate blocks. -/
def splitBlocks (n k : ℕ) : Vec (n+k) ≃ᵐ Vec n × Vec k :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+k) => ℝ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => ℝ))

theorem splitBlocks_apply (z : Vec (n+k)) :
    splitBlocks n k z = (firstBlock z, lastBlock z) := rfl

theorem splitBlocks_preserving (n k : ℕ) :
    MeasurePreserving (splitBlocks n k) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => ℝ)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin (n+k) => ℝ) finSumFinEquiv).symm _)

theorem integral_blocks {F : Vec (n+k) → ℝ} (hF : Integrable F) :
    (∫ z, F z) = ∫ x : Vec n, ∫ y : Vec k, F ((splitBlocks n k).symm (x,y)) := by
  have h := (splitBlocks_preserving n k).symm _
  rw [← h.integral_comp' F, Measure.volume_eq_prod]
  exact integral_prod _ ((h.integrable_comp_emb (splitBlocks n k).symm.measurableEmbedding).mpr hF)

end SharpSlicing.ObservationEnd

end
