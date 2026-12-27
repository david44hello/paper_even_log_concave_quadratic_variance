-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.TransportCovariance

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Gaussian
open Tests
open scoped ContDiff
variable {n : ℕ} {φ g : Density n}

local instance normal_comp_prob (n : ℕ) : IsProbabilityMeasure (normal n) := by
  unfold normal
  infer_instance

theorem grad_smooth (hs : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (grad φ) :=
  contDiff_pi.mpr fun j => partial_smooth hs j

theorem expand_linear (L : Vec n →L[ℝ] ℝ) (v : Vec n) :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  have he : (∑ j, v j • (Pi.single j (1:ℝ) : Vec n)) = v := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← he]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]

theorem grad_chain (hp : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g)
    (i : Fin n) (x : Vec n) :
    partialD (g ∘ grad φ) i x =
      ∑ j, hessian φ x j i * partialD g j (grad φ x) := by
  have hd := ((hg.differentiable (by simp)) (grad φ x)).hasFDerivAt.comp x
    (((grad_smooth hp).differentiable (by simp)) x).hasFDerivAt
  unfold partialD
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,expand_linear]
  apply Finset.sum_congr rfl
  intro j _
  have hj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt.comp x
    (((grad_smooth hp).differentiable (by simp)) x).hasFDerivAt
  have he : hessian φ x j i = fderiv ℝ (grad φ) x (Pi.single i 1) j := by
    change fderiv ℝ ((ContinuousLinearMap.proj j : Vec n →L[ℝ] ℝ) ∘ grad φ) x _ = _
    rw [hj.fderiv]
    rfl
  rw [he]

theorem compact_pull (hp : ContDiff ℝ ∞ φ) (hg : Continuous g)
    (hk : HasCompactSupport g) : MemLp (g ∘ grad φ) ⊤ (normal n) := by
  obtain ⟨C,hC⟩ := hg.bounded_above_of_compact_support hk
  exact MemLp.of_bound (hg.comp (grad_cont hp)).aestronglyMeasurable C
    (ae_of_all _ fun _ => hC _)

theorem compact_grad_pull (hp : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) (j : Fin n) :
    MemLp (partialD g j ∘ grad φ) ⊤ (normal n) :=
  compact_pull hp (continuous_partial hg j) (hk.fderiv_apply ℝ (Pi.single j 1))

theorem pull_H1 (hp : ContDiff ℝ ∞ φ) (hJ : Entries (normal n) ⊤ (hessian φ))
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) : H1 (g ∘ grad φ) := by
  refine ⟨hg.comp (grad_smooth hp), (compact_pull hp hg.continuous hk).mono_exponent le_top, ?_⟩
  intro i
  change MemLp (fun x => partialD (g ∘ grad φ) i x) 2 (normal n)
  simp_rw [grad_chain hp hg]
  exact memLp_finsetSum _ fun j _ =>
    ((hJ j i).fun_mul (compact_grad_pull hp hg hk j) (r := ⊤)).mono_exponent le_top

end Gaussian

end SharpSlicing

end
