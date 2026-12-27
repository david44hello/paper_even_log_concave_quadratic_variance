-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Lemma22
public import SharpSlicing.Series

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Tests

variable {n : ℕ}

def squaredJacDerivative (J : Tests.Field n) (x : Vec n) : Mat n :=
  ∑ i, slots J x i * slots J x i

def Zmean (J : Tests.Field n) := mean (normal n) (squaredJacDerivative J)

theorem Z_entries {J : Tests.Field n} (hd : GradL2 (normal n) J) :
    Entries (normal n) 1 (squaredJacDerivative J) := by
  intro i j
  simp only [squaredJacDerivative,Matrix.sum_apply]
  exact memLp_finsetSum _ fun l _ => ((hd l).mul (hd l) 1) i j

theorem massZ_trace {J : Tests.Field n} (hd : GradL2 (normal n) J) :
    massZ J = (Jmean J * Zmean J).trace := by
  let A := Jmean J
  let U := squaredJacDerivative J
  have hi (i j : Fin n) : Integrable (fun x => A i j * U x j i) (normal n) :=
    (memLp_one_iff_integrable.mp (Z_entries hd j i)).const_mul _
  have he (x : Vec n) : z A (slots J x) = (A * U x).trace := by
    simp only [U,squaredJacDerivative,z,Finset.mul_sum,Matrix.trace_sum,Matrix.mul_assoc]
  change (∫ x, z A (slots J x) ∂normal n) = (A * mean (normal n) U).trace
  simp_rw [he]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,mean,Matrix.of_apply]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => hi i j]
  simp only [integral_const_mul]

/-- The Hermite expansion in Section 3. The product means are recorded
separately so that no equality of the pointwise products is required. -/
structure Expansion (J : Tests.Field n) (C : Mat n) : Prop where
  left : mean (normal n) (fun x => J x * resolvent J x) = C
  right : mean (normal n) (fun x => resolvent J x * J x) = C
  series : ∃ H : ℕ → Mat n,
    (∀ i, (H i).PosSemidef) ∧ (∀ i, Odd i → H i = 0) ∧
    HasSum H (Jmean J) ∧ HasSum (fun i : ℕ => (i:ℝ) • H i) (Zmean J) ∧
    HasSum (fun i : ℕ => ((i:ℝ)+1)⁻¹ • H i) C ∧
    HasSum (fun i : ℕ => (((i:ℝ)+1)^2)⁻¹ • H i) (Jmean (resolvent J))

/-- Two centered estimates in Section 3, before the matrix order calculation. -/
def CenteredBounds (J : Tests.Field n) (C : Mat n) (K : ℝ) : Prop :=
  let G := resolvent J
  let B := Jmean G
  (C*C).trace ≤ K ∧ K ≤ (Jmean J * B).trace + Real.sqrt (fluct J * fluct G) ∧
    5 * fluct G / 2 ≤ Real.sqrt ((K-(C*C).trace)*fluct G) + ((C-B)*B).trace

theorem energy_of_expansion (hk : Published.KippMilman) (hw : Published.KippCompact)
    (hu : Published.KippUnique) (hp : Published.EvenGaussianGap)
    (hn : 1 ≤ n) {f V φ : Density n} {α β : ℝ}
    (hr : Regular f V α β) (ht : Transport f α β φ)
    (hE : Expansion (hessian φ) (cov f))
    (hC : CenteredBounds (hessian φ) (cov f) (kernelEnergy (grad φ))) :
    kernelEnergy (grad φ) ≤ 549/400 * (cov f * cov f).trace := by
  obtain ⟨ha,_,hub,hz⟩ := mixed_estimate hk hw hu hp hn hr ht
  have hd := data_of_transport hk hw hn hr ht
  rw [massZ_trace hd.gradient] at hz
  obtain ⟨H,hH,ho,hA,hZ,hc,hB⟩ := hE.series
  obtain ⟨hl,hk',hg⟩ := hC
  exact series_bound hH ho hA hZ hc hB ha (centeredSq_nonneg _ _) hub hz
    (centeredSq_nonneg _ _) hl hk' hg

end Tests

end SharpSlicing

end
