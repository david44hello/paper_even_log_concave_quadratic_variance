-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.WidthSmooth

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff
namespace Curvature

open WidthDual Variance Tests
variable {n : ℕ} {w u f W : Density n} {k : ℕ} {α β : ℝ} {F : ℝ → ℝ}

theorem Test.grad_cont (hu : Test u) : Continuous (grad u) :=
  continuous_pi fun i => (hu.partial i).continuous

theorem Test.grad_zero (_hu : Test u) {x : Vec n} (hx : fderiv ℝ u x = 0) : grad u x = 0 := by
  ext i
  simp [grad,partialD,hx]

theorem Test.curv_int (hu : Test u) (hr : Regular f W α β) :
    Integrable (curvatureForm W u) (densityMeasure f) := by
  let _ := prob hr.1
  apply Continuous.integrable_of_hasCompactSupport
  · unfold curvatureForm quad
    apply continuous_finsetSum
    intro i _
    exact continuous_finsetSum _ fun j _ =>
      (((hess_smooth hr.2.2.1 i j).continuous.mul
        (hu.partial i).continuous).mul (hu.partial j).continuous)
  · apply (hu.2.fderiv ℝ).mono
    intro x hm hx
    apply hm
    simp [curvatureForm,hu.grad_zero hx,quad]

theorem Test.pair_int (hu : Test u) (hf : Law f) {q : Density n} (hq : ContDiff ℝ 1 q) :
    Integrable (fun x => fderiv ℝ q x (grad u x)) (densityMeasure f) := by
  let _ := prob hf
  apply ((hq.continuous_fderiv (by simp)).clm_apply hu.grad_cont).integrable_of_hasCompactSupport
  apply (hu.2.fderiv ℝ).mono
  intro x hm hx
  apply hm
  simp [hu.grad_zero hx]

theorem rank_one_pairing (hbo : Published.BartheKlartagBochner) (hn : 1 ≤ n)
    (hr : Regular f W α β) (hw : BoundedWidth w) (hF : IsTest F)
    (hk : 0 < k) (hR : RankOne W w k) (hu : Test u) :
    2 * avg f (fun x => (F ∘ w) x * L W u x) ≤
      WidthDual.energy f w F / k + avg f (curvatureForm W u) := by
  have he := (hbo hn f W α β hr u hu).1 _ (hw.compose hF)
  have hmem := (hw.mem hr.1 hF).2
  have h1 : Integrable (fun x => (w x * deriv F (w x))^2) (densityMeasure f) :=
    (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  rw [he,WidthDual.energy,avg_measure hr.1,avg_measure hr.1,avg_measure hr.1,
    ← integral_const_mul,← integral_div,← integral_add (h1.div_const _) (hu.curv_int hr)]
  exact integral_mono ((hu.pair_int hr.1 (hw.compose hF)).const_mul _)
    ((h1.div_const _).add (hu.curv_int hr)) (fun x => rank_one_point hw hF hk hR x _)

end Curvature

end SharpSlicing

end
