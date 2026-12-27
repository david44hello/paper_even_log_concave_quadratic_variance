-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.QuadraticPair

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff

namespace Curvature

open WidthDual Tests Variance
variable {n : ℕ} {w u f W : Density n} {k : ℕ} {α β : ℝ} {F : ℝ → ℝ}

structure BoundedWidth (w : Density n) : Prop where
  smooth : ContDiff ℝ ∞ w
  bounds : ∃ c C : ℝ, 0 < c ∧ ∀ x, c ≤ w x ∧ w x ≤ C

theorem BoundedWidth.pos (h : BoundedWidth w) (x : Vec n) : 0 < w x := by
  obtain ⟨_,_,hc,hb⟩ := h.bounds
  exact hc.trans_le (hb x).1

theorem BoundedWidth.compose (h : BoundedWidth w) (hF : IsTest F) :
    ContDiff ℝ 1 (F ∘ w) := by
  obtain ⟨c,a,b,he⟩ := hF
  rw [show F = fun r => c + a*r + b*r⁻¹ from funext he]
  have hs : ContDiff ℝ 1 w := h.smooth.of_le (by simp)
  exact (contDiff_const.add (contDiff_const.mul hs)).add
    (contDiff_const.mul (hs.inv (fun x => (h.pos x).ne')))

theorem BoundedWidth.mem (h : BoundedWidth w) (hf : Law f) (hF : IsTest F) :
    MemLp (F ∘ w) 2 (densityMeasure f) ∧
    MemLp (fun x => w x * deriv F (w x)) 2 (densityMeasure f) := by
  let _ := prob hf
  obtain ⟨m,M,hm,hb⟩ := h.bounds
  have hw : MemLp w 2 (densityMeasure f) := MemLp.of_bound
    h.smooth.continuous.aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (h.pos x).le]; exact (hb x).2)
  have hi : MemLp (fun x => (w x)⁻¹) 2 (densityMeasure f) := MemLp.of_bound
    h.smooth.continuous.measurable.inv.aestronglyMeasurable m⁻¹ (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (h.pos x).le)]
      exact (inv_le_inv₀ (h.pos x) hm).mpr (hb x).1)
  obtain ⟨c,a,b,he⟩ := hF
  rw [show F = fun r => c + a*r + b*r⁻¹ from funext he]
  refine ⟨((memLp_const c).add (hw.const_mul a)).add (hi.const_mul b), ?_⟩
  apply ((hw.const_mul a).sub (hi.const_mul b)).ae_eq
  refine ae_of_all _ fun x => ?_
  have hx := h.pos x
  have hd := (((hasDerivAt_id' (w x)).const_mul a).const_add c).fun_add
    ((hasDerivAt_inv hx.ne').const_mul b)
  simp only [Pi.sub_apply]
  rw [hd.deriv]
  field_simp
  ring

theorem test_deriv (hw : BoundedWidth w) (hF : IsTest F) (x v : Vec n) :
    fderiv ℝ (F ∘ w) x v = deriv F (w x) * fderiv ℝ w x v := by
  have hd : DifferentiableAt ℝ F (w x) := by
    obtain ⟨c,a,b,he⟩ := hF
    rw [show F = fun r => c + a*r + b*r⁻¹ from funext he]
    exact (((hasDerivAt_id' (w x)).const_mul a).const_add c |>.fun_add
      ((hasDerivAt_inv (hw.pos x).ne').const_mul b)).differentiableAt
  have hc := hd.hasDerivAt.comp_hasFDerivAt x
    ((hw.smooth.differentiable (by simp)) x).hasFDerivAt
  rw [hc.fderiv]
  simp [smul_eq_mul]

theorem rank_one_point (hw : BoundedWidth w) (hF : IsTest F)
    (hk : 0 < k) (hr : RankOne W w k) (x v : Vec n) :
    2 * fderiv ℝ (F ∘ w) x v ≤
      (w x * deriv F (w x))^2 / k + quad (hessian W x) v := by
  have h := hr x v
  have hp : 0 < (k:ℝ) := by positivity
  have h0 := hw.pos x
  have hq : 0 ≤ quad (hessian W x) v :=
    nonneg_of_mul_nonneg_right ((mul_nonneg hp.le (sq_nonneg _)).trans h) (by positivity)
  rw [test_deriv hw hF]
  apply young_of_sq (by positivity) hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (deriv F (w x)))]

end Curvature

end SharpSlicing

end
