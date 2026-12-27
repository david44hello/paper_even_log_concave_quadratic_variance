-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Bochner

@[expose] public section
noncomputable section

namespace SharpSlicing.WeightedIBP

open MeasureTheory Curvature
open scoped ContDiff

private theorem partial_density {n : ℕ} {f W : Density n} {α β : ℝ}
    (hr : Regular f W α β) (i : Fin n) (x : Vec n) :
    partialD f i x = f x * (-partialD W i x) := by
  have he : f = fun y => Real.exp ((-W) y) := funext hr.2.1
  have hd : DifferentiableAt ℝ (-W) x := hr.2.2.1.neg.differentiable (by simp) x
  unfold partialD
  rw [he, fderiv_exp hd, fderiv_neg]
  rfl

/-- Coordinate integration by parts for the density `exp (-W)`. The compact
support of `a` suffices for all products with the possibly unbounded `q`. -/
theorem part {n : ℕ} {f W a q : Density n} {α β : ℝ} (hr : Regular f W α β)
    (ha : ContDiff ℝ 1 a) (ka : HasCompactSupport a) (hq : ContDiff ℝ 1 q) (i : Fin n) :
    avg f (fun x => q x * (partialD W i x * a x - partialD a i x)) =
      avg f (fun x => partialD q i x * a x) := by
  have hf : ContDiff ℝ 1 f := by
    rw [show f = fun x => Real.exp (-W x) from funext hr.2.1]
    exact hr.2.2.1.neg.exp.of_le (by simp)
  let g : Density n := fun x => f x * a x
  have hg : ContDiff ℝ 1 g := hf.mul ha
  have kg : HasCompactSupport g := ka.mul_left
  have dg (x : Vec n) : partialD g i x =
      f x * partialD a i x + a x * (f x * (-partialD W i x)) := by
    rw [← partial_density hr i x]
    unfold partialD g
    rw [fderiv_fun_mul (hf.differentiable (by simp) x) (ha.differentiable (by simp) x)]
    rfl
  have cq : Continuous (partialD q i) :=
    (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  have cg : Continuous (partialD g i) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have ibp : (∫ x, q x * partialD g i x) = -(∫ x, partialD q i x * g x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := q) (g := g) (v := Pi.single i 1)
      ((cq.mul hg.continuous).integrable_of_hasCompactSupport kg.mul_left)
      ((hq.continuous.mul cg).integrable_of_hasCompactSupport
        (kg.fderiv_apply ℝ (Pi.single i 1)).mul_left)
      ((hq.continuous.mul hg.continuous).integrable_of_hasCompactSupport kg.mul_left)
      (fun x _ => hq.differentiable (by simp) x)
      (fun x _ => hg.differentiable (by simp) x)
  unfold avg
  calc
    _ = -(∫ x, q x * partialD g i x) := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [dg]; ring)
    _ = ∫ x, partialD q i x * g x := by rw [ibp, neg_neg]
    _ = _ := integral_congr_ae (ae_of_all _ fun x => by unfold g; ring)

/-- The integration by parts used in §8 to pair the positive weighted
Laplacian of a compactly supported C² test with a C¹ function. -/
theorem pairing {n : ℕ} {f W u : Density n} {α β : ℝ} (hr : Regular f W α β)
    (hu : Test u) (q : Density n) (hq : ContDiff ℝ 1 q) :
    avg f (fun x => q x * L W u x) = avg f (fun x => fderiv ℝ q x (grad u x)) := by
  have left (i : Fin n) : Integrable (fun x => q x *
      (partialD W i x * partialD u i x - partialD (partialD u i) i x) * f x) := by
    have ck := hu.partial_compact i
    have hk : HasCompactSupport (partialD W i * partialD u i) := ck.mul_left
    exact compact_int hr.1 (hq.continuous.mul
      (((Tests.continuous_partial hr.2.2.1 i).mul (hu.partial i).continuous).sub (hu.part2 i i)))
      (hk.sub (ck.fderiv_apply ℝ (Pi.single i 1))).mul_left
  have right (i : Fin n) : Integrable (fun x => partialD q i x * partialD u i x * f x) := by
    have cq : Continuous (partialD q i) :=
      (hq.continuous_fderiv (by simp)).clm_apply continuous_const
    exact compact_int hr.1 (cq.mul (hu.partial i).continuous) (hu.partial_compact i).mul_left
  have he (x : Vec n) : fderiv ℝ q x (grad u x) =
      ∑ i, partialD q i x * partialD u i x := by
    rw [Gaussian.expand_linear]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [avg, L, he, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => left i, integral_finsetSum _ fun i _ => right i]
  exact Finset.sum_congr rfl fun i _ => part hr (hu.partial i) (hu.partial_compact i) hq i

end SharpSlicing.WeightedIBP

end
