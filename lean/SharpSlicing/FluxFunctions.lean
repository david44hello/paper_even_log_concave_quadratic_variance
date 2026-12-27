-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FluxMoments

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Observation

variable {n : ℕ}

def cost (f : Density n) (k : ℕ) (t a : ℝ) :=
  let p := observation f k t a
  let g := Observation.cond f k t a
  (2-1/100) * (-(p * Real.log p)) + p * Real.log (cov g).det +
    k * (p * Real.log (widthSecond f k t a))

def current (f : Density n) (k : ℕ) (t a : ℝ) :=
  let p := observation f k t a
  let g := Observation.cond f k t a
  let M := avg g (potential f)
  let C := cov g
  let P := widthSecond f k t a
  let B := FluxMoments.scalarMoment g (fun x => residual f t a x ^ 2) (potential f)
  (2-1/100) * (-(p * M * Real.log p)) +
    (p * M * Real.log C.det + (C⁻¹ * (p • moment g (potential f))).trace) +
    k * (p * M * Real.log P + p * B / P)

end Observation

end SharpSlicing

end
