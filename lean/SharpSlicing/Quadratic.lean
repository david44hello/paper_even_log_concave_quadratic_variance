-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.VarianceReduction

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Variance

variable {n : ℕ}

theorem derivative_quad (D : Mat n) (hd : D.IsSymm) (i : Fin n) (x : Vec n) :
    partialD (quad D) i x = 2 * ∑ j, D i j * x j := by
  let v : Vec n := Pi.single i 1
  let g := fun t : ℝ => x + t • v
  have dg : HasDerivAt g v 0 := by
    simpa [g] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have h0 : g 0 = x := by simp [g]
  have hq : Differentiable ℝ (quad D) := by unfold quad; fun_prop
  have hcomp := (hq (g 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) dg
  rw [h0] at hcomp
  have hc (a : Fin n) : HasDerivAt (fun t => g t a) (v a) 0 := by
    simpa [g] using (((hasDerivAt_id' (0:ℝ)).mul_const (v a)).const_add (x a))
  have he : HasDerivAt (quad D ∘ g)
      (∑ a, ∑ b, (D a b * v a * g 0 b + D a b * g 0 a * v b)) 0 := by
    unfold quad
    exact HasDerivAt.fun_sum (fun a _ => HasDerivAt.fun_sum fun b _ =>
      ((hc a).const_mul (D a b)).mul (hc b))
  rw [h0] at he
  have h1 : partialD (quad D) i x =
      ∑ a, ∑ b, (D a b * v a * x b + D a b * x a * v b) := hcomp.unique he
  simp only [h1, Finset.sum_add_distrib]
  have heq (a : Fin n) : D a i = D i a := hd.apply _ _
  simp [v, Pi.single_apply, heq, mul_ite, ite_mul, two_mul]

theorem test_integrable {f : Density n} (hf : Law f) (D : Mat n) (hd : D.IsSymm)
    (i : Fin n) : Integrable (fun x => partialD (quad D) i x ^ 2 * f x) := by
  simp only [derivative_quad D hd, sq, Finset.sum_mul, Finset.mul_sum]
  refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ?_
  convert (hf.int_coord_pair j k).const_mul ((2:ℝ)^2 * D i j * D i k) using 1
  funext x
  ring

theorem tests : QuadraticTests := by
  intro n _ f hf D hD _
  obtain ⟨_,_,_,h⟩ := hf
  have hl : ContDiff ℝ 1 (quad D) := by unfold quad; fun_prop
  refine ⟨hl.locallyLipschitz, int_quad_pow h.1 D 2, test_integrable h.1 D hD, ?_⟩
  intro i
  let g := fun x => partialD (quad D) i x * f x
  have hneg : (fun x => g (-x)) = fun x => -g x := by
    ext x
    simp [g,derivative_quad D hD,h.1.even]
  have he := integral_neg_eq_self g volume
  rw [hneg,integral_neg] at he
  change (∫ x, g x) = 0
  linarith

end Variance

end SharpSlicing

end
