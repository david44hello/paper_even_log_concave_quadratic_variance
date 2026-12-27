-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Composition
public import SharpSlicing.Quadratic

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Gaussian
open Tests
open scoped ContDiff
variable {n : ℕ} {φ g f : Density n} {α β : ℝ} {P : ℕ → Scalar n → Scalar n}

local instance normal_stein_prob (n : ℕ) : IsProbabilityMeasure (normal n) := by
  unfold normal
  infer_instance

/-- A single row of the Stein identity. The product is transposed to pair a
column with the gradient. The two factors need not commute. -/
theorem stein_row (hp : Hermite P) (hf : Law f) (ht : Transport f α β φ)
    (hJ : Entries (normal n) ⊤ (hessian φ)) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) (i : Fin n) :
    inner (fun x => grad φ x i) (g ∘ grad φ) =
      ∫ x, ∑ j, (hessian φ x * resolvent (hessian φ) x) j i *
        partialD g j (grad φ x) ∂normal n := by
  have h1 := coordinate_H1 hf ht hJ i
  have h2 := pull_H1 ht.1 hJ hg hk
  have h := covariance hp h1 h2 (mean_zero hf ht i)
  have he (l : Fin n) :
      inner (partialD (fun x => grad φ x i) l) (R (partialD (g ∘ grad φ) l)) =
      inner (fun x => resolvent (hessian φ) x l i) (partialD (g ∘ grad φ) l) := by
    have hs (x : Vec n) : resolvent (hessian φ) x l i = resolvent (hessian φ) x i l :=
      (symmetric_resolvent (hess_symm ht.1) x).apply i l
    simp_rw [hs]
    exact (adjoint hp (h1.grad l) (h2.grad l)).symm
  have hG : Entries (normal n) 2 (resolvent (hessian φ)) :=
    fun j k => hp.resolvent_L2 _ ((hJ j k).mono_exponent le_top)
  have hi (l : Fin n) : Integrable
      (fun x => resolvent (hessian φ) x l i * partialD (g ∘ grad φ) l x) (normal n) :=
    (hG l i).integrable_mul (h2.grad l)
  rw [← h]
  simp_rw [he]
  unfold inner
  rw [← integral_finsetSum _ (fun l _ => hi l)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [grad_chain ht.1 hg,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem stein_identity (hp : Hermite P) (hf : Law f) (ht : Transport f α β φ)
    (hJ : Entries (normal n) ⊤ (hessian φ)) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) (i : Fin n) :
    avg f (fun x => x i * g x) =
      ∫ x, ∑ j, (hessian φ x * resolvent (hessian φ) x) j i *
        partialD g j (grad φ x) ∂normal n := by
  rw [← push_integral hf ht (Y := fun x => x i * g x)
    ((measurable_pi_apply i).mul hg.continuous.measurable)]
  exact stein_row hp hf ht hJ hg hk i

theorem stein_direction (hp : Hermite P) (hf : Law f) (ht : Transport f α β φ)
    (hJ : Entries (normal n) ⊤ (hessian φ)) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) {D : Mat n} (hs : D.IsSymm) (i : Fin n) :
    avg f (fun x => partialD (quad D) i x * g x) =
      ∫ x, ∑ j, (2 * ((hessian φ x * resolvent (hessian φ) x) * D) j i) *
        partialD g j (grad φ x) ∂normal n := by
  let S := fun x => hessian φ x * resolvent (hessian φ) x
  have hG : Entries (normal n) 2 (resolvent (hessian φ)) :=
    fun j k => hp.resolvent_L2 _ ((hJ j k).mono_exponent le_top)
  have hS : Entries (normal n) 2 S := hJ.mul hG 2
  have h2 := pull_H1 ht.1 hJ hg hk
  have h1 (l : Fin n) : Integrable (fun x => grad φ x l * g (grad φ x)) (normal n) :=
    (coordinate_H1 hf ht hJ l).square.integrable_mul h2.square
  have h3 (l : Fin n) : Integrable
      (fun x => ∑ j, S x j l * partialD g j (grad φ x)) (normal n) :=
    integrable_finsetSum _ fun j _ => (hS j l).integrable_mul
      ((compact_grad_pull ht.1 hg hk j).mono_exponent (show (2:ENNReal) ≤ ⊤ from le_top))
  have hmeas : Measurable (fun x => partialD (quad D) i x * g x) := by
    simp_rw [Variance.derivative_quad D hs]
    exact (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (measurable_pi_apply j))).mul hg.continuous.measurable
  rw [← push_integral hf ht hmeas]
  have he (x : Vec n) : partialD (quad D) i (grad φ x) * g (grad φ x) =
      ∑ l, (2 * D i l) * (grad φ x l * g (grad φ x)) := by
    rw [Variance.derivative_quad D hs,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ fun l _ => (h1 l).const_mul (2 * D i l)]
  simp_rw [integral_const_mul]
  have hrow (l : Fin n) : (∫ x, grad φ x l * g (grad φ x) ∂normal n) =
      ∫ x, ∑ j, S x j l * partialD g j (grad φ x) ∂normal n :=
    stein_row hp hf ht hJ hg hk l
  simp_rw [hrow,← integral_const_mul]
  rw [← integral_finsetSum _ fun l _ => (h3 l).const_mul (2 * D i l)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (∑ l, 2 * D i l * ∑ j, S x j l * partialD g j (grad φ x)) =
    ∑ j, 2 * (S x * D) j i * partialD g j (grad φ x)
  simp only [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [hs.apply i l]
  ring

end Gaussian

end SharpSlicing

end
