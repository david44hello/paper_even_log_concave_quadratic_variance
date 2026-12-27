-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.DualDensity
public import SharpSlicing.GaussianTransport

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Variance

open Tests Gaussian
open scoped ContDiff

variable {n : ℕ} {φ f V g : Density n} {α β : ℝ} {P : ℕ → Scalar n → Scalar n}

local instance normal_dir_prob (n : ℕ) : IsProbabilityMeasure (normal n) := by
  unfold normal
  infer_instance

theorem column_l2 (hp : Hermite P) (hJ : Entries (normal n) ⊤ (hessian φ))
    (D : Mat n) (i j : Fin n) :
    MemLp (fun x => 2 * ((hessian φ x * resolvent (hessian φ) x) * D) j i) 2 (normal n) := by
  have hG : Entries (normal n) 2 (resolvent (hessian φ)) :=
    fun a b => hp.resolvent_L2 _ ((hJ a b).mono_exponent le_top)
  have hS := (hJ.mul hG 2).mul (Entries.const (p := ⊤) D) 2
  exact (hS j i).const_mul _

theorem direction_smooth (hp : Hermite P) (hf : Law f) (ht : Transport f α β φ)
    (hJ : Entries (normal n) ⊤ (hessian φ)) {D : Mat n} (hs : D.IsSymm) (i : Fin n)
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    (avg f (fun x => partialD (quad D) i x * g x))^2 ≤
      (∫ z, columnCost (grad φ) D i z ∂normal n) * avg f (fun x => normSq (grad g x)) := by
  have hm : Measurable (fun x => normSq (grad g x)) := by
    unfold normSq
    exact Finset.measurable_sum _ fun j _ => (continuous_partial hg j).measurable.pow_const _
  rw [stein_direction hp hf ht hJ hg hk hs, ← push_integral hf ht hm]
  exact sum_integral_cauchy (fun x j => 2 * ((hessian φ x * resolvent (hessian φ) x) * D) j i)
    (fun x j => partialD g j (grad φ x)) (column_l2 hp hJ D i)
    (fun j => (compact_grad_pull ht.1 hg hk j).mono_exponent le_top)

theorem direction_general (hden : Published.BartheKlartagDensity)
    (hp : Hermite P) (hn : 1 ≤ n) (hr : Regular f V α β) (ht : Transport f α β φ)
    (hJ : Entries (normal n) ⊤ (hessian φ)) {D : Mat n} (hs : D.IsSymm) (i : Fin n) :
    ∀ u, FiniteEnergy f u → (avg f (fun x => partialD (quad D) i x * u x))^2 ≤
      (∫ z, columnCost (grad φ) D i z ∂normal n) * avg f (fun x => normSq (grad u x)) := by
  have hm : Measurable (partialD (quad D) i) :=
    (continuous_partial (by unfold quad; fun_prop) i).measurable
  exact extend_smooth hden hn hr.1 ⟨V,α,β,hr⟩ (memLp_density hr.1 hm (test_integrable hr.1 D hs i))
    (fun _ => direction_smooth hp hr.1 ht hJ hs i)

theorem cost_integrable (hp : Hermite P) (hJ : Entries (normal n) ⊤ (hessian φ))
    (D : Mat n) (i : Fin n) : Integrable (columnCost (grad φ) D i) (normal n) := by
  apply integrable_finsetSum
  intro j _
  have h := column_l2 hp hJ D i j
  exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h

theorem directional_estimate (hden : Published.BartheKlartagDensity)
    (hspec : GaussianCalculus) : DirectionalEstimate := by
  intro n hn f V α β hr φ ht _ D hs _ i
  obtain ⟨P,hp⟩ := hspec n hn
  have hJ := (hess_bound ht.1
    (inv_pos.mpr (Real.sqrt_pos.mpr (hr.2.2.2.1.trans_le hr.2.2.2.2.1)))
    ht.2.2.2 (normal n)).1
  have hB : 0 ≤ ∫ z, columnCost (grad φ) D i z ∂normal n :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨cost_integrable hp hJ D i,hB,fun u hu => ?_⟩
  exact (direction_general hden hp hn hr ht hJ hs i u ⟨hu.1,hu.2.1,hu.2.2.1⟩).trans
    (mul_le_of_le_one_right hB hu.2.2.2)

end Variance

end SharpSlicing

end
