-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open ProbabilityTheory
open scoped ContDiff Matrix

variable {n : ℕ}

/-- Mehler formula integrated over correlations. -/
def resolvent (J : Vec n → Mat n) (x : Vec n) : Mat n :=
  Matrix.of fun i j => ∫ r in Icc (0:ℝ) 1,
    ∫ y, J (r • x + Real.sqrt (1-r^2) • y) i j ∂normal n

def kernelEnergy (T : Vec n → Vec n) : ℝ :=
  ∫ x, frobSq (jac T x * resolvent (jac T) x) ∂normal n

def SteinBound : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (f : Density n) (V : Vec n → ℝ) (α β : ℝ),
    Regular f V α β → ∀ φ, Transport f α β φ →
      kernelEnergy (grad φ) ≤ 549/400 * (cov f * cov f).trace

end SharpSlicing

end
