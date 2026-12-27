-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.BallComparison
public import SharpSlicing.SignalFourth
public import SharpSlicing.ObservationEnd
public import SharpSlicing.Whitening

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

/-- Theorem 6.1 follows from the observation comparison and Ball's theorem.
The signal bound, the low-variance body estimate and integrability of the
observed gap are supplied by the preceding proofs. -/
theorem lift_of_gamma (hgamma : GammaComparison) (hball : SmallGain.BallTheorem5) :
    QuantitativeLift :=
  lift_of_estimates hgamma Signal.signal_unconditional (SmallGain.low_variance hball)
    (fun _ _ hf => (ObservationEnd.expected_gap_formula hf (by decide : 1 ≤ 11)).1)

/-- Corollary 6.2, with the same two inputs as the quantitative lift. -/
theorem transfer_of_gamma (hgamma : GammaComparison) (hball : SmallGain.BallTheorem5) :
    Transfer :=
  transfer_from_quantitative (lift_of_gamma hgamma hball)

end SharpSlicing

end
