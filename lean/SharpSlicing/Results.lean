-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.GammaProof
public import SharpSlicing.Fixed
public import SharpSlicing.BallNorm
public import SharpSlicing.WeightedSquare

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

/-- Theorem 6.3. The comparison holds in all positive dimensions and for every
integer k at least eleven. -/
theorem theorem_6_3 (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hden : Published.BartheKlartagDensity)
    (hd : Published.GeneratorDense) (ha : Published.KippMilmanApprox) :
    GammaComparison :=
  Observation.comparison (Curvature.smooth_mixed hk hspec hden WeightedSquare.bochner hd) ha

/-- Theorem 6.1. The gain constant is independent of both the law and dimension. -/
theorem theorem_6_1 (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hden : Published.BartheKlartagDensity)
    (hd : Published.GeneratorDense) (ha : Published.KippMilmanApprox) : QuantitativeLift :=
  lift_of_gamma (theorem_6_3 hk hspec hden hd ha) BallNorm.ballTheorem5

/-- Corollary 6.2. The equality assertion additionally assumes rigidity in the
larger dimension. -/
theorem corollary_6_2 (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hden : Published.BartheKlartagDensity)
    (hd : Published.GeneratorDense) (ha : Published.KippMilmanApprox) : Transfer :=
  transfer_from_quantitative (theorem_6_1 hk hspec hden hd ha)

end SharpSlicing

end
