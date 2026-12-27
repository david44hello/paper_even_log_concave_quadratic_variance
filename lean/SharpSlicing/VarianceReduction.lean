-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Change
public import SharpSlicing.Whitening

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Variance

/-- Quadratic test admissibility and derivative centering. -/
def QuadraticTests : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, RegularLaw f →
    ∀ D : Mat n, D.IsSymm → D * D.transpose = 1 →
      LocallyLipschitz (quad D) ∧ Integrable (fun x => quad D x ^ 2 * f x) ∧
        (∀ i, Integrable (fun x => partialD (quad D) i x ^ 2 * f x)) ∧
        (∀ i, avg f (partialD (quad D) i) = 0)

/-- Directional estimate for the smooth target. -/
def DirectionalEstimate : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (f : Density n) V α β, Regular f V α β →
    ∀ φ, Transport f α β φ → TransportEquation V (grad φ) →
      ∀ D : Mat n, D.IsSymm → D*D.transpose = 1 → ∀ i,
        Integrable (columnCost (grad φ) D i) (normal n) ∧
        negSobolevSqLe f (partialD (quad D) i) (∫ z, columnCost (grad φ) D i z ∂normal n)

/-- Reduction of Theorem 1.1 to smooth transport and the directional estimate.
Approximation takes place after absorbing the absolute value of the matrix. -/
theorem variance_reduction
    (hk : Published.KippMilman) (hb : Published.BartheKlartag)
    (ha : Published.KippMilmanApprox)
    (hs : SteinBound) (ht : QuadraticTests) (hd : DirectionalEstimate) :
    VarianceBound := by
  intro n hn f hf hi M hM
  have hregular (g : Density n) (hg : RegularLaw g) : signBound g :=
    smooth_sign hb hk hs hn g hg (ht hn g hg) (hd hn g)
  have hsign (g : Density n) (hg : Law g) : signBound g :=
    sign_of_approx ha hn hg hregular (approximation_limit hg)
  apply invertible_enough hf M hM
  intro A hA hu
  exact abs_change hf hi A hA hu hsign

end Variance

end SharpSlicing

end
