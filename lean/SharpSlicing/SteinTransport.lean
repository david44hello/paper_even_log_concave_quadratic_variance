-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Centering
public import SharpSlicing.GaussianTransport

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open Tests Gaussian

/-- Remaining regularity condition for the scalar resolvent applied to the Jacobian. -/
def ResolventRegularity : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (f V φ : Density n) (α β : ℝ),
    Regular f V α β → Transport f α β φ →
    let G := resolvent (hessian φ)
    Smooth G ∧ Entries (normal n) ⊤ G ∧ GradL2 (normal n) G

theorem stein_of_regularity (hk : Published.KippMilman) (hw : Published.KippCompact)
    (hu : Published.KippUnique) (hspec : GaussianCalculus) (hreg : ResolventRegularity) :
    SteinBound := by
  apply stein_of_centered hk hw hu hspec
  intro n hn f V φ α β hr ht
  have hd := data_of_transport hk hw hn hr ht
  have hex := expansion_of_transport hk hw hu hspec hn hr ht
  obtain ⟨P,hp⟩ := hspec n hn
  obtain ⟨hs,hb,hg⟩ := hreg hn f V φ α β hr ht
  have h3 := cubic_bound hp (even_gaussian_gap hspec) hn hd.bound hd.symm
    (hess_even hu hn hr ht) hs hb hg
  exact centered_of_cubic hd.bound hb hd.symm hex h3

end SharpSlicing

end
