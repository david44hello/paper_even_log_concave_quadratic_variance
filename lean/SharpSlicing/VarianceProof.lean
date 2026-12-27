-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FirstPart
public import SharpSlicing.CompactProof
public import SharpSlicing.Uniqueness
public import SharpSlicing.CubeConvergence
public import SharpSlicing.Directional
public import SharpSlicing.SteinTransport
public import SharpSlicing.JacobiChaosRegular

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open Tests

theorem resolvent_regularity : ResolventRegularity := by
  intro n _ f V φ α β hr ht
  let _ : IsProbabilityMeasure (normal n) := by unfold normal; infer_instance
  have hb := (hess_bound ht.1
    (inv_pos.mpr (Real.sqrt_pos.mpr (hr.2.2.2.1.trans_le hr.2.2.2.2.1)))
    ht.2.2.2 (normal n)).1
  obtain ⟨h1,h2,h3⟩ := JacobiChaos.resolvent_regular_of_entries (hess_smooth ht.1) hb
  exact ⟨h3,h1,h2⟩

/-- Proposition 2.1, without covariance normalization. -/
theorem proposition_2_1 (hk : Published.KippMilman)
    (hspec : GaussianCalculus) : SteinBound :=
  stein_of_regularity hk CompactProof.compact Uniqueness.kippUnique hspec resolvent_regularity

/-- Theorem 1.1, with the external transport, Gaussian and Sobolev inputs explicit. -/
theorem theorem_1_1 (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hb : Published.BartheKlartag) (hden : Published.BartheKlartagDensity)
    (ha : Published.KippMilmanApprox) : VarianceBound :=
  variance_of_stein hk hb ha (proposition_2_1 hk hspec)
    (Variance.directional_estimate hden hspec)

/-- Theorem 1.2, including the signed derivative and the stationary case. -/
theorem theorem_1_2 (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hb : Published.BartheKlartag) (hden : Published.BartheKlartagDensity)
    (ha : Published.KippMilmanApprox) : StrictImprovement :=
  strict_of_variance (theorem_1_1 hk hspec hb hden ha)

/-- Corollary 1.3, with the cube limit of Fradelizi and Marín Sola. -/
theorem corollary_1_3 (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hb : Published.BartheKlartag) (hden : Published.BartheKlartagDensity)
    (ha : Published.KippMilmanApprox) : EventualStrict :=
  eventual_strict_of_improvement CubeConvergence.cubeLimit (theorem_1_2 hk hspec hb hden ha)

/-- Corollary 1.4, the all-dimensional equivalence including equality cases. -/
theorem corollary_1_4 (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hb : Published.BartheKlartag) (hden : Published.BartheKlartagDensity)
    (ha : Published.KippMilmanApprox) : SlicingEquivalence :=
  equivalence_of_strict (corollary_1_3 hk hspec hb hden ha)

end SharpSlicing

end
