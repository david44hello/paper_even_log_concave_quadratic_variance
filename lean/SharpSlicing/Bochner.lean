-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.RankOne
public import SharpSlicing.VarianceProof

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff
namespace Curvature
open Variance Tests

variable {n : ℕ} {u f W : Density n} {α β : ℝ}

theorem Test.partial (hu : Test u) (i : Fin n) : ContDiff ℝ 1 (partialD u i) := by
  have h : ContDiff ℝ 1 (fderiv ℝ u) := hu.1.fderiv_right (by norm_num)
  exact h.clm_apply contDiff_const

theorem Test.partial_compact (hu : Test u) (i : Fin n) : HasCompactSupport (partialD u i) :=
  hu.2.fderiv_apply ℝ (Pi.single i 1)

theorem Test.part2 (hu : Test u) (i j : Fin n) :
    Continuous (partialD (partialD u i) j) :=
  ((hu.partial i).continuous_fderiv (by simp)).clm_apply continuous_const

theorem compact_int (hf : Law f) {q : Density n}
    (hc : Continuous q) (hk : HasCompactSupport q) :
    Integrable (fun x => q x * f x) := by
  obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support hk
  exact hf.int.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hC)

theorem Test.partial_energy (hu : Test u) (hf : Law f) (i : Fin n) :
    FiniteEnergy f (partialD u i) := by
  refine ⟨(hu.partial i).locallyLipschitz,compact_int hf ((hu.partial i).continuous.pow 2)
    ((hu.partial_compact i).comp_left (g := fun a : ℝ => a^2) (by simp)),?_⟩
  simp only [normSq,grad,Finset.sum_mul]
  apply integrable_finsetSum
  intro j _
  exact compact_int hf ((hu.part2 i j).pow 2)
    (((hu.partial_compact i).fderiv_apply ℝ (Pi.single j 1)).comp_left (g := fun a : ℝ => a^2) (by simp))

theorem Test.L_compact (hu : Test u) (W : Density n) : HasCompactSupport (L W u) := by
  let B := fun i => (partialD W i * partialD u i) - partialD (partialD u i) i
  have he : L W u = ∑ i, B i := by funext x; simp only [B,L,Finset.sum_apply,Pi.sub_apply,Pi.mul_apply]
  rw [he]
  apply HasCompactSupport.finset_sum
  intro i _
  have h1 : HasCompactSupport (partialD W i * partialD u i) := (hu.partial_compact i).mul_left
  exact h1.sub ((hu.partial_compact i).fderiv_apply ℝ (Pi.single i 1))

theorem Test.L_cont (hu : Test u) (hw : ContDiff ℝ ∞ W) : Continuous (L W u) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_partial hw i).mul (hu.partial i).continuous).sub (hu.part2 i i)

theorem Test.L_mem (hu : Test u) (hr : Regular f W α β) :
    MemLp (L W u) 2 (densityMeasure f) := by
  have hc := hu.L_cont hr.2.2.1
  exact memLp_density hr.1 hc.measurable
    (compact_int hr.1 (hc.pow 2) ((hu.L_compact W).comp_left (g := fun a : ℝ => a^2) (by simp)))

end Curvature

end SharpSlicing

end
