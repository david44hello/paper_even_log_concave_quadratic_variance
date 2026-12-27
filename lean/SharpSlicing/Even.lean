-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Data

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff
open ProbabilityTheory

namespace Tests

variable {n : ℕ}

theorem normal_neg (n : ℕ) :
    (normal n).map (fun x => -x) = normal n := by
  have h := Measure.pi_map_pi (X := fun _ : Fin n => ℝ) (Y := fun _ : Fin n => ℝ)
    (μ := fun _ => gaussianReal 0 1) (f := fun _ x => -x)
    (fun _ => measurable_neg.aemeasurable)
  simp only [gaussianReal_map_neg,neg_zero] at h
  exact h

theorem density_neg {f : Density n} (hf : Law f) :
    (densityMeasure f).map (fun x => -x) = densityMeasure f := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, densityMeasure,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  have h := lintegral_neg_eq_self (μ := volume) (s.indicator fun x => ENNReal.ofReal (f x))
  refine Eq.trans ?_ h
  apply lintegral_congr
  intro x
  change (Neg.neg ⁻¹' s).indicator (fun a => ENNReal.ofReal (f a)) x =
    s.indicator (fun a => ENNReal.ofReal (f a)) (-x)
  by_cases hx : -x ∈ s <;> simp [hx,hf.even]

def reflected (φ : Density n) (x : Vec n) := φ (-x)

theorem reflected_partial {φ : Density n} (h : ContDiff ℝ ∞ φ)
    (i : Fin n) (x : Vec n) :
    partialD (reflected φ) i x = -partialD φ i (-x) := by
  have hd := (h.differentiable (by simp) (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg
  change fderiv ℝ (φ ∘ fun y => -y) x (Pi.single i 1) = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ (-x) (-(Pi.single i 1)) = _
  rw [map_neg]
  rfl

theorem reflected_grad {φ : Density n} (h : ContDiff ℝ ∞ φ) :
    grad (reflected φ) = fun x => -grad φ (-x) := by
  funext x i
  exact reflected_partial h i x

theorem reflected_hess {φ : Density n} (h : ContDiff ℝ ∞ φ) (x : Vec n) :
    hessian (reflected φ) x = hessian φ (-x) := by
  ext i j
  change partialD (partialD (reflected φ) i) j x = partialD (partialD φ i) j (-x)
  have he : partialD (reflected φ) i = -reflected (partialD φ i) :=
    funext fun y => reflected_partial h i y
  rw [he]
  have hneg (g : Density n) : partialD (-g) j x = -partialD g j x := by
    simp [partialD,fderiv_neg]
  rw [hneg,reflected_partial (partial_smooth h i),neg_neg]

theorem reflected_transport {f φ : Density n} (hf : Law f) {a b : ℝ}
    (ht : Transport f a b φ) : Transport f a b (reflected φ) := by
  refine ⟨ht.1.comp (contDiff_id.neg),⟨convex_univ,?_⟩,?_,?_⟩
  · intro x _ y _ s t hs ht' hst
    simpa only [reflected, neg_add, smul_neg] using
      ht.2.1.2 (mem_univ (-x)) (mem_univ (-y)) hs ht' hst
  · rw [reflected_grad ht.1]
    have hm := (grad_cont ht.1).measurable
    calc
      _ = ((normal n).map (fun x => -x) |>.map (grad φ)).map (fun x => -x) := by
        rw [Measure.map_map measurable_neg hm,Measure.map_map (measurable_neg.comp hm) measurable_neg]
        rfl
      _ = _ := by rw [normal_neg,ht.2.2.1,density_neg hf]
  · intro x v
    rw [reflected_hess ht.1]
    exact ht.2.2.2 (-x) v

theorem hess_even (hU : Published.KippUnique) (hn : 1 ≤ n) {f V φ : Density n} {a b : ℝ}
    (hr : Regular f V a b) (ht : Transport f a b φ) (x : Vec n) :
    hessian φ (-x) = hessian φ x := by
  have he := hU hn f V a b hr _ _ ht (reflected_transport hr.1 ht)
  rw [← reflected_hess ht.1]
  exact congrArg (fun T => jac T x) he.symm

end Tests

end SharpSlicing

end
