-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Strict

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

/-- Sections 1–5. The internal analytic premises are the smooth Stein energy
bound and the directional estimate. The cube limit enters only the last two results. -/
theorem first_part
    (hk : Published.KippMilman) (hb : Published.BartheKlartag)
    (ha : Published.KippMilmanApprox) (hc : Published.CubeLimit)
    (hs : SteinBound) (hd : Variance.DirectionalEstimate) :
    VarianceBound ∧ StrictImprovement ∧ EventualStrict ∧ SlicingEquivalence := by
  have h1 : VarianceBound := variance_of_stein hk hb ha hs hd
  have h2 : StrictImprovement := strict_of_variance h1
  have h3 : EventualStrict := eventual_strict_of_improvement hc h2
  exact ⟨h1,h2,h3,equivalence_of_strict h3⟩

end SharpSlicing

end
