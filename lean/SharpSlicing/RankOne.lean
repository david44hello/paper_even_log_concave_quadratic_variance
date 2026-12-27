-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.WidthDuality
public import SharpSlicing.WidthConditional

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff
namespace Curvature

variable {n : ℕ}

def RankOne (W w : Density n) (k : ℕ) : Prop :=
  ∀ x v : Vec n, (k:ℝ) * (fderiv ℝ w x v)^2 ≤
    (w x)^2 * quad (hessian W x) v

/-- The smooth form of the mixed inequality. The width is positive
and bounded above and away from zero before taking the limit. -/
def SmoothMixed : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (f W w : Density n) (α β : ℝ) (k : ℕ),
    3 ≤ k → Regular f W α β → ContDiff ℝ ∞ w →
    (∃ c C : ℝ, 0 < c ∧ ∀ x, c ≤ w x ∧ w x ≤ C) →
    RankOne W w k → WidthDual.MixedVariance f w k

end Curvature

end SharpSlicing

end
