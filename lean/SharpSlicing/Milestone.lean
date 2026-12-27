-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Quadratic
public import SharpSlicing.Perturbation
public import SharpSlicing.Moments

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

/-- Deduction of the variance theorem using the Stein and directional estimates. -/
theorem variance_of_stein
    (hk : Published.KippMilman) (hb : Published.BartheKlartag)
    (ha : Published.KippMilmanApprox)
    (hs : SteinBound) (hd : Variance.DirectionalEstimate) : VarianceBound :=
  Variance.variance_reduction hk hb ha hs Variance.tests hd

/-- Reduction of strict improvement to the derivative and the stationary expansion,
including the exact coefficient estimated by the quadratic variance inequality. -/
theorem strict_of_expansion
    (h : ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f → ¬ UniformLaw f →
      ∃ d : ℝ, HasDerivAt (fun r => phi (powerLaw f r)) d 1 ∧
        (d = 0 → ∃ t : ℝ, t^2 ≤ 549/100 * varV f * t ∧
          Tendsto (fun s => (phi (intervalLaw f s)-phi f)/s^2) (𝓝[>] (0:ℝ))
            (𝓝 (3*varV f-t/2)))) : StrictImprovement := by
  intro n hn f hf hnu
  obtain ⟨d,hd,h0⟩ := h hn f hf hnu
  have hcases := perturbation_cases hf hd (by
    intro he
    obtain ⟨t,ht,hlim⟩ := h0 he
    exact ⟨_,t,hf.var_pos hnu,ht,
      (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).mono
        (fun s hs => interval_law hf hs),hlim⟩)
  exact ⟨hcases.1,d,hd,power_direction hf hd,hcases.2⟩

end SharpSlicing

end
