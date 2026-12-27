-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SpectralGap
public import SharpSlicing.JacobiChaos

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open Tests Gaussian

theorem expansion_of_transport (hk : Published.KippMilman) (hw : Published.KippCompact)
    (hu : Published.KippUnique) (hspec : GaussianCalculus)
    {n : ℕ} (hn : 1 ≤ n) {f V φ : Density n} {α β : ℝ}
    (hr : Regular f V α β) (ht : Transport f α β φ) :
    Expansion (hessian φ) (cov f) := by
  have hd := data_of_transport hk hw hn hr ht
  obtain ⟨P,hP⟩ := hspec n hn
  exact JacobiChaos.expansion hP hd.symm (hess_even hu hn hr ht)
    (entries_H1 ht.1 hd.bound hd.gradient) (mean_JG hP hr.1 ht hd.bound)

/-- Section 3 reduction of Proposition 2.1 after the Hermite series and Lemma 2.2.
This reduction takes the two centered estimates as hypotheses. -/
theorem stein_of_centered (hk : Published.KippMilman) (hw : Published.KippCompact)
    (hu : Published.KippUnique) (hspec : GaussianCalculus)
    (hC : ∀ {n : ℕ}, 1 ≤ n → ∀ (f V φ : Density n) (α β : ℝ),
      Regular f V α β → Transport f α β φ →
      CenteredBounds (hessian φ) (cov f) (kernelEnergy (grad φ))) :
    SteinBound := by
  intro n hn f V α β hr φ ht
  exact energy_of_expansion hk hw hu (even_gaussian_gap hspec) hn hr ht
    (expansion_of_transport hk hw hu hspec hn hr ht) (hC hn f V φ α β hr ht)

end SharpSlicing

end
