-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Gaussian
public import SharpSlicing.Tilt

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open Tests
open scoped ContDiff

namespace Gaussian

variable {n : ℕ} {φ f : Density n} {a b : ℝ}

local instance normal_prob (n : ℕ) : IsProbabilityMeasure (normal n) := by
  unfold normal
  infer_instance

theorem push_integral (hf : Law f) (ht : Transport f a b φ)
    {Y : Vec n → ℝ} (hY : Measurable Y) :
    (∫ x, Y (grad φ x) ∂normal n) = avg f Y := by
  rw [Variance.avg_measure hf,← ht.2.2.1]
  exact (integral_map (grad_cont ht.1).measurable.aemeasurable hY.aestronglyMeasurable).symm

theorem mean_zero (hf : Law f) (ht : Transport f a b φ) (i : Fin n) :
    (∫ x, grad φ x i ∂normal n) = 0 := by
  rw [push_integral hf ht (Y := fun x => x i) (measurable_pi_apply i)]
  have h := integral_neg_eq_self (fun x : Vec n => x i * f x) volume
  simp only [Pi.neg_apply,hf.even,neg_mul,integral_neg] at h
  unfold avg
  linarith

theorem coordinate_H1 (hf : Law f) (ht : Transport f a b φ)
    (hJ : Entries (normal n) ⊤ (hessian φ)) (i : Fin n) :
    H1 (fun x => grad φ x i) := by
  have hs := partial_smooth ht.1 i
  refine ⟨hs,?_,fun j => (hJ i j).mono_exponent le_top⟩
  apply (memLp_two_iff_integrable_sq hs.continuous.aestronglyMeasurable).mpr
  apply Integrable.of_integral_ne_zero
  have he := push_integral hf ht (Y := fun x => (x i)^2) (by fun_prop)
  have hp : 0 < cov f i i := hf.posDef.diag_pos
  change (∫ x, grad φ x i ^ 2 ∂normal n) ≠ 0
  rw [he]
  simpa only [cov,Matrix.of_apply,sq] using hp.ne'

theorem entries_H1 (hφ : ContDiff ℝ ∞ φ)
    (hJ : Entries (normal n) ⊤ (hessian φ)) (hd : GradL2 (normal n) (hessian φ))
    (i j : Fin n) : H1 (fun x => hessian φ x i j) :=
  ⟨hess_smooth hφ i j,(hJ i j).mono_exponent le_top, fun k => hd k i j⟩

theorem symmetric_resolvent {J : Tests.Field n} (hj : ∀ x, (J x).IsSymm) (x : Vec n) :
    (resolvent J x).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [resolvent,Matrix.of_apply,fun y => (hj y).apply i j]

/-- Covariance identity, with the product ordered as JG. -/
theorem mean_JG {P : ℕ → Scalar n → Scalar n} (hp : Hermite P)
    (hf : Law f) (ht : Transport f a b φ) (hJ : Entries (normal n) ⊤ (hessian φ)) :
    mean (normal n) (fun x => hessian φ x * resolvent (hessian φ) x) = cov f := by
  have h2 := hJ.mono (show (2:ENNReal) ≤ ⊤ from le_top)
  have hG : Entries (normal n) 2 (resolvent (hessian φ)) :=
    fun i j => hp.resolvent_L2 _ (h2 i j)
  ext i j
  have he := push_integral hf ht (Y := fun x => x i*x j) (by fun_prop)
  have h := covariance hp (coordinate_H1 hf ht hJ i) (coordinate_H1 hf ht hJ j)
    (mean_zero hf ht i)
  simp only [mean,Matrix.of_apply,Matrix.mul_apply]
  have hi (k : Fin n) : Integrable
      (fun x => hessian φ x i k * resolvent (hessian φ) x k j) (normal n) :=
    (h2 i k).integrable_mul (hG k j)
  rw [integral_finsetSum _ (fun k _ => hi k)]
  refine Eq.trans ?_ (h.trans he)
  apply Finset.sum_congr rfl
  intro k _
  have hsym (x : Vec n) : resolvent (hessian φ) x k j = resolvent (hessian φ) x j k :=
    (symmetric_resolvent (hess_symm ht.1) x).apply j k
  simp_rw [hsym]
  rfl

end Gaussian

end SharpSlicing

end
