-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Transport

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Variance

variable {n : ℕ}

def signBound (f : Density n) : Prop :=
  ∀ D : Mat n, D.IsSymm → D*D.transpose = 1 →
    var f (quad D) ≤ 549/100 * (cov f * cov f).trace

def columnCost (T : Vec n → Vec n) (D : Mat n) (i : Fin n) (z : Vec n) :=
  ∑ j, (2 * ((jac T z * resolvent (jac T) z) * D) j i)^2

/-- Symmetry interchanges the two factors when transposing, with no commutation. -/
theorem cost_sum (T : Vec n → Vec n) {D : Mat n} (ho : D * D.transpose = 1)
    (hi : ∀ i, Integrable (columnCost T D i) (normal n)) :
    ∑ i, (∫ z, columnCost T D i z ∂normal n) = 4*kernelEnergy T := by
  rw [← integral_finsetSum _ (fun i _ => hi i), kernelEnergy, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  let A := jac T z * resolvent (jac T) z
  change (∑ i, ∑ j, (2 * (A*D) j i)^2) = 4*frobSq A
  have he (B : Mat n) : (B * B.transpose).trace = frobSq B := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      frobSq, sq]
  have heq : frobSq (A*D) = frobSq A := by
    rw [← he, ← he, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D, ho,
      Matrix.one_mul]
  rw [← heq, Finset.sum_comm]
  unfold frobSq
  simp only [mul_pow, show (2:ℝ)^2 = 4 by norm_num, Finset.mul_sum]

/-- Combining a directional dual bound with Proposition 2.1 gives the smooth
sign-matrix case, for a target without an isotropy assumption. -/
theorem smooth_sign (hb : Published.BartheKlartag) (hk : Published.KippMilman)
    (hs : SteinBound) (hn : 1 ≤ n) (f : Density n) (hf : RegularLaw f)
    (htest : ∀ D : Mat n, D.IsSymm → D*D.transpose = 1 →
      LocallyLipschitz (quad D) ∧ Integrable (fun x => quad D x ^ 2 * f x) ∧
        (∀ i, Integrable (fun x => partialD (quad D) i x ^ 2 * f x)) ∧
        (∀ i, avg f (partialD (quad D) i) = 0))
    (hdual : ∀ V α β, Regular f V α β → ∀ φ, Transport f α β φ →
      TransportEquation V (grad φ) → ∀ D : Mat n, D.IsSymm → D*D.transpose = 1 →
      ∀ i, Integrable (columnCost (grad φ) D i) (normal n) ∧
        negSobolevSqLe f (partialD (quad D) i) (∫ z, columnCost (grad φ) D i z ∂normal n)) :
    signBound f := by
  intro D hD ho
  obtain ⟨V,α,β,hr⟩ := hf
  obtain ⟨⟨φ,hφ⟩,heq⟩ := hk hn f V α β hr
  have hd := hdual V α β hr φ hφ (heq φ hφ).1 D hD ho
  obtain ⟨hl,h2,hd2,hc⟩ := htest D hD ho
  have hv := hb hn f hr.1 (quad D) hl h2 hd2 hc _ (fun i => (hd i).2)
  rw [cost_sum (grad φ) ho (fun i => (hd i).1)] at hv
  linarith only [hv, hs hn f V α β hr φ hφ]

/-- Apply the regular bound to approximations of the transformed law.
The comparison is not restricted to covariance I, so no re-whitening is needed. -/
theorem sign_of_approx (ha : Published.KippMilmanApprox) (hn : 1 ≤ n)
    {f : Density n} (hf : Law f)
    (hr : ∀ g : Density n, RegularLaw g → signBound g)
    (hlim : ∀ (p : ℕ → Density n) (a b : ℝ), 0 < a → 0 < b →
      (∀ j, RegularLaw (p j)) → (∀ᵐ x ∂volume, Tendsto (fun j => p j x) atTop (𝓝 (f x))) →
      (∀ j x, p j x ≤ a * Real.exp (-b * ‖x‖)) →
      Tendsto (fun j => (cov (p j) * cov (p j)).trace) atTop (𝓝 (cov f * cov f).trace) ∧
      ∀ D : Mat n, Tendsto (fun j => var (p j) (quad D)) atTop (𝓝 (var f (quad D)))) :
    signBound f := by
  obtain ⟨p,a,b,h1,h2,hp,hae,hdom⟩ := ha hn f hf
  obtain ⟨htr,hvar⟩ := hlim p a b h1 h2 hp hae hdom
  intro D hD ho
  exact le_of_tendsto_of_tendsto (hvar D) (htr.const_mul (549/100))
    (Eventually.of_forall (fun j => hr (p j) (hp j) D hD ho))

end Variance

end SharpSlicing

end
