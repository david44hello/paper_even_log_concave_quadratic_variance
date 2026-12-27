-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.WeightedIBP
public import SharpSlicing.CrossIBP

/-!
# Integrated Bochner formula on compactly supported C² functions

The two coordinate derivatives in the cross term can be exchanged under
the integral. This keeps the differentiation order at two throughout.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff

namespace SharpSlicing.WeightedSquare
open Curvature Tests

variable {n : ℕ} {f W u : Density n} {α β : ℝ}

private def divTerm (W u : Density n) (i : Fin n) (x : Vec n) : ℝ :=
  partialD W i x * partialD u i x - partialD (partialD u i) i x

private theorem div_cont (hu : Test u) (hw : ContDiff ℝ ∞ W) (i : Fin n) :
    Continuous (divTerm W u i) :=
  ((partial_smooth hw i).continuous.mul (hu.partial i).continuous).sub (hu.part2 i i)

private theorem div_compact (hu : Test u) (W : Density n) (i : Fin n) :
    HasCompactSupport (divTerm W u i) := by
  have h1 : HasCompactSupport (partialD W i * partialD u i) := (hu.partial_compact i).mul_left
  exact h1.sub ((hu.partial_compact i).fderiv_apply ℝ (Pi.single i 1))

private theorem partial_two (hu : Test u) (x : Vec n) (i j : Fin n) :
    partialD (partialD u i) j x =
      fderiv ℝ (fderiv ℝ u) x (Pi.single j 1) (Pi.single i 1) := by
  have h : ContDiff ℝ 1 (fderiv ℝ u) := hu.1.fderiv_right (by norm_num)
  unfold partialD
  rw [fderiv_clm_apply (h.differentiable (by simp) x) (differentiableAt_const _)]
  simp

private theorem symmetric (hu : Test u) (x : Vec n) (i j : Fin n) :
    partialD (partialD u i) j x = partialD (partialD u j) i x := by
  rw [partial_two hu,partial_two hu]
  exact (hu.1.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num) _ _

private theorem product {a b : Density n} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (i : Fin n) (x : Vec n) :
    partialD (fun y => a y * b y) i x =
      a x * partialD b i x + b x * partialD a i x := by
  unfold partialD
  rw [fderiv_fun_mul (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)]
  rfl

private theorem weight (hr : Regular f W α β) :
    ContDiff ℝ 1 f ∧ ∀ (i : Fin n) (x : Vec n), partialD f i x = -partialD W i x * f x := by
  have hw := hr.2.2.1
  rw [show f = fun x => Real.exp (-W x) from funext hr.2.1]
  refine ⟨hw.neg.exp.of_le (by simp), fun i x => ?_⟩
  have h := hw.differentiable (by simp) x
  unfold partialD
  have hn : DifferentiableAt ℝ (fun x => -W x) x := h.neg
  rw [fderiv_exp hn, fderiv_fun_neg]
  simp [mul_comm]

private theorem cost_int (hu : Test u) (hr : Regular f W α β) (i j : Fin n) :
    Integrable (fun x => partialD (partialD u i) j x ^ 2 * f x) :=
  compact_int hr.1 ((hu.part2 i j).pow 2)
    (((hu.partial_compact i).fderiv_apply ℝ (Pi.single j 1)).comp_left
      (g := fun a : ℝ => a^2) (by simp))

private theorem curv_int (hu : Test u) (hr : Regular f W α β) (i j : Fin n) :
    Integrable (fun x => hessian W x i j * partialD u i x * partialD u j x * f x) :=
  compact_int hr.1 ((((hess_smooth hr.2.2.1 i j).continuous).mul
    (hu.partial i).continuous).mul (hu.partial j).continuous) (hu.partial_compact j).mul_left

private theorem div_int (hu : Test u) (hr : Regular f W α β) (i j : Fin n) :
    Integrable (fun x => divTerm W u i x * divTerm W u j x * f x) :=
  compact_int hr.1 ((div_cont hu hr.2.2.1 i).mul (div_cont hu hr.2.2.1 j))
    (div_compact hu W i).mul_right

private theorem algebra1 (a b f r s t z : ℝ) :
    (r * a - s) * (t * b - z) * f =
      t * b * (r * a - s) * f + (f * s + a * (-r * f)) * z := by ring

private theorem algebra2 (a b f r s t : ℝ) :
    (r * s + b * t) * a * f + (f * s + a * (-r * f)) * s =
      s ^ 2 * f + t * a * b * f := by ring

private theorem dcont {a : Density n} (ha : ContDiff ℝ 1 a) (i : Fin n) :
    Continuous (partialD a i) :=
  (ha.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem cross (hr : Regular f W α β) (hu : Test u)
    (i j : Fin n) :
    (∫ x, divTerm W u i x * divTerm W u j x * f x) =
      (∫ x, partialD (partialD u i) j x ^ 2 * f x) +
      ∫ x, hessian W x i j * partialD u i x * partialD u j x * f x := by
  let a := partialD u i
  let b := partialD u j
  let q := fun x => partialD W j x * b x
  let g := fun x => f x * a x
  have hw : ContDiff ℝ 1 (partialD W j) := (partial_smooth hr.2.2.1 j).of_le (by simp)
  have hq : ContDiff ℝ 1 q := hw.mul (hu.partial j)
  obtain ⟨hf,hd⟩ := weight hr
  have hg : ContDiff ℝ 1 g := hf.mul (hu.partial i)
  have kg : HasCompactSupport g := (hu.partial_compact i).mul_left
  have hgd (k : Fin n) (x : Vec n) :
      partialD g k x = f x * partialD a k x + a x * (-partialD W k x * f x) := by
    unfold g a
    rw [product hf (hu.partial i),hd]
  have hqd (x : Vec n) : partialD q i x =
      partialD W j x * partialD b i x + b x * hessian W x i j := by
    unfold q b
    rw [product hw (hu.partial j),partial_commute hr.2.2.1 x j i]
    rfl
  have h1 : Integrable (fun x => q x * divTerm W u i x * f x) :=
    compact_int hr.1 (hq.continuous.mul (div_cont hu hr.2.2.1 i))
      (div_compact hu W i).mul_left
  have h2 (k l : Fin n) : Integrable (fun x => partialD g k x * partialD b l x) :=
    ((dcont hg k).mul (hu.part2 j l)).integrable_of_hasCompactSupport
      (kg.fderiv_apply ℝ (Pi.single k 1)).mul_right
  have h3 : Integrable (fun x => partialD q i x * a x * f x) :=
    compact_int hr.1 ((dcont hq i).mul (hu.partial i).continuous)
      (hu.partial_compact i).mul_left
  have h4 : (∫ x, q x * divTerm W u i x * f x) =
      ∫ x, partialD q i x * a x * f x :=
    WeightedIBP.part hr (hu.partial i) (hu.partial_compact i) hq i
  calc
    _ = (∫ x, q x * divTerm W u i x * f x) + ∫ x, partialD g i x * partialD b j x := by
      rw [← integral_add h1 (h2 i j)]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        dsimp only
        rw [hgd]
        exact algebra1 (a x) (b x) (f x) (partialD W i x)
          (partialD a i x) (partialD W j x) (partialD b j x)
    _ = _ := by
      rw [h4,CrossIBP.swap hg (hu.partial j) kg (hu.partial_compact j) i j,
        ← integral_add h3 (h2 j i),← integral_add (cost_int hu hr i j) (curv_int hu hr i j)]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        dsimp only
        rw [hgd,hqd]
        unfold a b
        rw [symmetric hu x j i]
        exact algebra2 (a x) (b x) (f x) (partialD W j x)
          (partialD a j x) (hessian W x i j)

private theorem double (g : Fin n → Fin n → Density n)
    (h : ∀ i j, Integrable (g i j)) :
    (∫ x, ∑ i, ∑ j, g i j x) = ∑ i, ∑ j, ∫ x, g i j x := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h i j

private theorem square (hr : Regular f W α β) (hu : Test u) :
    avg f (fun x => (L W u x)^2) = hessianCost f u + avg f (curvatureForm W u) := by
  have h := fun i j => cross hr hu i j
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => h i j))
  simp only [Finset.sum_add_distrib] at hs
  rw [← double _ (div_int hu hr),← double _ (curv_int hu hr)] at hs
  have he : hessianCost f u = ∑ i, ∑ j, ∫ x, partialD (partialD u i) j x ^ 2 * f x := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [avg,normSq,grad,Finset.sum_mul]
    exact integral_finsetSum _ fun j _ => cost_int hu hr i j
  rw [he]
  have hl (x : Vec n) : L W u x ^ 2 =
      ∑ i, ∑ j, divTerm W u i x * divTerm W u j x := by
    change (∑ i, divTerm W u i x)^2 = _
    rw [sq,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  simpa only [avg,hl,Finset.sum_mul,curvatureForm,quad,grad] using hs

/-- The compact integration and Bochner formulas in Section 8 for a regular
target and twice continuously differentiable compactly supported tests. -/
theorem bochner : Published.BartheKlartagBochner := by
  intro n _ f W α β hr u hu
  exact ⟨WeightedIBP.pairing hr hu, square hr hu⟩

end SharpSlicing.WeightedSquare

end
