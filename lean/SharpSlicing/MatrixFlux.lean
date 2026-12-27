-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.LogDet

@[expose] public section
noncomputable section

namespace SharpSlicing.MatrixFlux

open MeasureTheory Filter Set
open scoped Topology Matrix.Norms.Operator

/-! Section 7. Calculus for the horizontal flux. The spatial curves are
evaluated at fixed time, and the time derivatives are supplied separately. -/

variable {n : ℕ} {C B : ℝ → Mat n} {C' B' : Mat n} {p M : ℝ → ℝ} {a : ℝ}

/-- Matrix differentiation is equivalent to differentiation of the entries. -/
theorem hasDerivAt_matrix_iff :
    HasDerivAt C C' a ↔ ∀ i j, HasDerivAt (fun y => C y i j) (C' i j) a := by
  change HasDerivAt (fun y i j => C y i j) (fun i j => C' i j) a ↔ _
  simp only [hasDerivAt_pi]

/-- Pass from the matrix derivative to the derivative of any coefficient. -/
theorem deriv_apply (hC : DifferentiableAt ℝ C a) (i j : Fin n) :
    deriv C a i j = deriv (fun y => C y i j) a :=
  ((hasDerivAt_matrix_iff.mp hC.hasDerivAt) i j).deriv.symm

/-- Jacobi's formula for a matrix-valued derivative at an invertible matrix. -/
theorem hasDerivAt_logdet (hdet : (C a).det ≠ 0) (hC : HasDerivAt C C' a) :
    HasDerivAt (fun y => Real.log (C y).det) ((C a)⁻¹ * C').trace a :=
  LogDet.hasDerivAt_logdet C C' a hdet (hasDerivAt_matrix_iff.mp hC)

/-- The inverse derivative, with the factors on both sides of the increment. -/
theorem hasDerivAt_inv (hdet : (C a).det ≠ 0) (hC : HasDerivAt C C' a) :
    HasDerivAt (fun y => (C y)⁻¹) (-((C a)⁻¹ * C' * (C a)⁻¹)) a := by
  have hu : IsUnit (C a) := (C a).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivAt a hC
  change HasDerivAt (fun y => Ring.inverse (C y))
    (-((↑hu.unit⁻¹ : Mat n) * C' * ↑hu.unit⁻¹)) a at hd
  simpa only [Matrix.coe_units_inv, IsUnit.unit_spec,
    ← Matrix.nonsing_inv_eq_ringInverse] using! hd

/-- Coefficient form of the inverse derivative. -/
theorem deriv_inv_apply (hdet : (C a).det ≠ 0) (hC : DifferentiableAt ℝ C a)
    (i j : Fin n) :
    deriv (fun y => (C y)⁻¹ i j) a = -((C a)⁻¹ * deriv C a * (C a)⁻¹) i j :=
  (hasDerivAt_matrix_iff.mp (hasDerivAt_inv hdet hC.hasDerivAt) i j).deriv

/-- Differentiate a matrix trace along a curve. -/
theorem hasDerivAt_trace (hC : HasDerivAt C C' a) :
    HasDerivAt (fun y => (C y).trace) C'.trace a := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact HasDerivAt.fun_sum fun i _ => hasDerivAt_matrix_iff.mp hC i i

/-- Both contributions in the derivative of the trace of an inverse times
a varying matrix. -/
theorem hasDerivAt_trace_inv_mul (hdet : (C a).det ≠ 0)
    (hC : HasDerivAt C C' a) (hB : HasDerivAt B B' a) :
    HasDerivAt (fun y => ((C y)⁻¹ * B y).trace)
      (((C a)⁻¹ * B').trace - ((C a)⁻¹ * C' * (C a)⁻¹ * B a).trace) a := by
  have h := hasDerivAt_trace ((hasDerivAt_inv hdet hC).fun_mul hB)
  simpa only [neg_mul, neg_add_eq_sub, Matrix.trace_sub] using h

/-- The time derivative of the weighted log determinant, also valid for
an arbitrary one-parameter curve. -/
theorem hasDerivAt_weighted_logdet {p' : ℝ} (hdet : (C a).det ≠ 0)
    (hp : HasDerivAt p p' a) (hC : HasDerivAt C C' a) :
    HasDerivAt (fun y => p y * Real.log (C y).det)
      (p' * Real.log (C a).det + p a * ((C a)⁻¹ * C').trace) a :=
  hp.fun_mul (hasDerivAt_logdet hdet hC)

/-! Coefficients of the conservation laws. No division by `p a` is used. -/

/-- The two terms in the derivative of the weighted covariance. -/
theorem deriv_smul (hp : DifferentiableAt ℝ p a) (hB : DifferentiableAt ℝ B a) :
    deriv (fun y => p y • B y) a = p a • deriv B a + deriv p a • B a :=
  (hp.hasDerivAt.fun_smul hB.hasDerivAt).deriv

/-- Split the derivative of the full matrix flux into its three terms. -/
theorem deriv_moment_flux (hp : DifferentiableAt ℝ p a) (hM : DifferentiableAt ℝ M a)
    (hC : DifferentiableAt ℝ C a) (hB : DifferentiableAt ℝ B a) :
    deriv (fun y => p y • (M y • C y + B y)) a =
      (p a * M a) • deriv C a + deriv (p * M) a • C a + deriv (fun y => p y • B y) a := by
  have he (y : ℝ) : p y • (M y • C y + B y) = (p * M) y • C y + p y • B y := by
    rw [smul_add, Pi.mul_apply, mul_smul]
  simp_rw [he]
  have hd := ((hp.mul hM).hasDerivAt.fun_smul hC.hasDerivAt).add
    (hp.hasDerivAt.fun_smul hB.hasDerivAt).differentiableAt.hasDerivAt
  exact hd.deriv

/-- Passage from the unnormalized conservation law to the equation for `Ct`. -/
theorem moment_balance_iff {pt : ℝ} {Ct : Mat n}
    (hp : DifferentiableAt ℝ p a) (hM : DifferentiableAt ℝ M a)
    (hC : DifferentiableAt ℝ C a) (hB : DifferentiableAt ℝ B a)
    (hpt : pt = -deriv (p * M) a) :
    (p a • Ct + pt • C a = -deriv (fun y => p y • (M y • C y + B y)) a) ↔
      p a • Ct = -(p a * M a) • deriv C a - deriv (fun y => p y • B y) a := by
  rw [deriv_moment_flux hp hM hC hB, hpt, neg_smul, neg_smul, eq_neg_iff_add_eq_zero]
  constructor
  · intro h
    exact sub_eq_zero.mp (by convert h using 1; abel)
  · intro h
    rw [h]
    abel

/-- Assemble the equation for `Ct` from scalar conservation laws for the entries
of the unnormalized moment. -/
theorem moment_balance_of_entries {pt : ℝ} {Ct : Mat n}
    (hp : DifferentiableAt ℝ p a) (hM : DifferentiableAt ℝ M a)
    (hC : DifferentiableAt ℝ C a) (hB : DifferentiableAt ℝ B a)
    (hpt : pt = -deriv (p * M) a)
    (hcoeff : ∀ i j, p a * Ct i j + pt * C a i j =
      -deriv (fun y => p y * (M y * C y i j + B y i j)) a) :
    p a • Ct = -(p a * M a) • deriv C a - deriv (fun y => p y • B y) a := by
  apply (moment_balance_iff hp hM hC hB hpt).mp
  have hd : DifferentiableAt ℝ (fun y => p y • (M y • C y + B y)) a :=
    hp.smul ((hM.smul hC).add hB)
  ext i j
  rw [Matrix.neg_apply, deriv_apply hd]
  exact hcoeff i j

/-- Contract the equation for `Ct` with the inverse, preserving matrix order. -/
theorem trace_balance {p m : ℝ} {A D E T : Mat n}
    (hT : p • T = -(p * m) • D - E) :
    p * (A * T).trace = -(p * m) * (A * D).trace - (A * E).trace := by
  have h := congrArg (fun X => (A * X).trace) hT
  simpa only [mul_sub, mul_smul_comm, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] using h

/-! Pointwise identity. The `a` derivative of the trace in the flux produces
the term with two inverse factors. -/

/-- The spatial flux of the weighted log determinant. -/
def flux (p M : ℝ → ℝ) (C B : ℝ → Mat n) (a : ℝ) :=
  p a * M a * Real.log (C a).det + ((C a)⁻¹ * (p a • B a)).trace

/-- Factoring out the weight in both boundary terms. -/
theorem flux_eq (p M : ℝ → ℝ) (C B : ℝ → Mat n) (a : ℝ) :
    flux p M C B a = p a * (M a * Real.log (C a).det + ((C a)⁻¹ * B a).trace) := by
  rw [flux, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_assoc, mul_add]

/-- Differentiating the flux and inserting the two balance laws. -/
theorem hasDerivAt_flux {pt : ℝ} {Ct : Mat n}
    (hdet : (C a).det ≠ 0)
    (hp : DifferentiableAt ℝ p a) (hM : DifferentiableAt ℝ M a)
    (hC : DifferentiableAt ℝ C a) (hB : DifferentiableAt ℝ B a)
    (hpt : pt = -deriv (p * M) a)
    (hCt : p a • Ct = -(p a * M a) • deriv C a - deriv (fun y => p y • B y) a) :
    HasDerivAt (flux p M C B)
      (-(pt * Real.log (C a).det + p a * ((C a)⁻¹ * Ct).trace) -
        p a * ((C a)⁻¹ * deriv C a * (C a)⁻¹ * B a).trace) a := by
  have hD : HasDerivAt (fun y => p y • B y) (deriv (fun y => p y • B y) a) a :=
    (hp.hasDerivAt.fun_smul hB.hasDerivAt).differentiableAt.hasDerivAt
  have hd := (hasDerivAt_weighted_logdet hdet (hp.mul hM).hasDerivAt hC.hasDerivAt).add
    (hasDerivAt_trace_inv_mul hdet hC.hasDerivAt hD)
  refine hd.congr_deriv ?_
  rw [Pi.mul_apply, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
    hpt, trace_balance (A := (C a)⁻¹) hCt]
  ring

/-- Section 7 at one observation and one time, with the time derivative
on the left and the spatial derivative and trace pairing on the right. -/
theorem pointwise {pt : ℝ} {Ct : Mat n}
    (hdet : (C a).det ≠ 0)
    (hp : DifferentiableAt ℝ p a) (hM : DifferentiableAt ℝ M a)
    (hC : DifferentiableAt ℝ C a) (hB : DifferentiableAt ℝ B a)
    (hpt : pt = -deriv (p * M) a)
    (hCt : p a • Ct = -(p a * M a) • deriv C a - deriv (fun y => p y • B y) a) :
    pt * Real.log (C a).det + p a * ((C a)⁻¹ * Ct).trace =
      -deriv (flux p M C B) a - p a * ((C a)⁻¹ * deriv C a * (C a)⁻¹ * B a).trace := by
  rw [(hasDerivAt_flux hdet hp hM hC hB hpt hCt).deriv]
  ring

/-- The same identity for a time-dependent density and matrix curve.
The first variable is time and the second is the observation. -/
theorem hasDerivAt_time {q : ℝ → ℝ → ℝ} {K : ℝ → ℝ → Mat n}
    {t pt : ℝ} {Ct : Mat n} (hdet : (K t a).det ≠ 0)
    (hp : DifferentiableAt ℝ (q t) a) (hM : DifferentiableAt ℝ M a)
    (hC : DifferentiableAt ℝ (K t) a) (hB : DifferentiableAt ℝ B a)
    (hq : HasDerivAt (fun s => q s a) pt t) (hK : HasDerivAt (fun s => K s a) Ct t)
    (hpt : pt = -deriv (q t * M) a)
    (hCt : q t a • Ct = -(q t a * M a) • deriv (K t) a - deriv (fun y => q t y • B y) a) :
    HasDerivAt (fun s => q s a * Real.log (K s a).det)
      (-deriv (flux (q t) M (K t) B) a -
        q t a * ((K t a)⁻¹ * deriv (K t) a * (K t a)⁻¹ * B a).trace) t :=
  (hasDerivAt_weighted_logdet (C := fun s => K s a) (p := fun s => q s a) (a := t)
    hdet hq hK).congr_deriv (pointwise hdet hp hM hC hB hpt hCt)

/-! Improper integration. The value assigned to the flux at zero need
not agree with its right limit. -/

/-- Removing a flux with zero limits at both ends of the open half-line.
The two integrable terms give integrability of the flux derivative. -/
theorem integral_Ioi_of_flux {F L R : ℝ → ℝ}
    (hd : ∀ a, 0 < a → HasDerivAt F (-L a - R a) a)
    (hzero : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0)) (htop : Tendsto F atTop (𝓝 0))
    (hL : IntegrableOn L (Ioi 0)) (hR : IntegrableOn R (Ioi 0)) :
    (∫ a in Ioi (0 : ℝ), L a) = -(∫ a in Ioi (0 : ℝ), R a) := by
  let G (a : ℝ) := if 0 < a then F a else 0
  have hG : G 0 = 0 := by simp [G]
  have he (a : ℝ) (ha : 0 < a) : G a = F a := ite_eq_left ha
  have hc : ContinuousWithinAt G (Ici 0) 0 := by
    apply continuousWithinAt_Ioi_iff_Ici.mp
    rw [ContinuousWithinAt, hG]
    exact hzero.congr' (eventually_mem_nhdsWithin.mono fun a ha => (he a ha).symm)
  have ht : Tendsto G atTop (𝓝 0) := by
    refine htop.congr' ?_
    filter_upwards [Ioi_mem_atTop (0:ℝ)] with a ha using (he a ha).symm
  have hdG (a : ℝ) (ha : a ∈ Ioi (0:ℝ)) : HasDerivAt G (-L a - R a) a := by
    refine (hd a ha).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (mem_Ioi.mp ha)] with b hb using he b hb
  have hi : IntegrableOn (fun a => -L a) (Ioi 0) := hL.neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f' := fun a => -L a - R a)
    hc hdG (hi.sub hR) ht
  rw [integral_sub hi hR, integral_neg, hG] at h
  linarith only [h]

/-- The integrated horizontal identity in Section 7. Time differentiation
under the integral is separate. Only the two displayed integrands are assumed
integrable and only the combined flux needs to vanish at the ends. -/
theorem integral_Ioi {pt : ℝ → ℝ} {Ct : ℝ → Mat n}
    (hdet : ∀ a, 0 < a → (C a).det ≠ 0)
    (hp : ∀ a, 0 < a → DifferentiableAt ℝ p a)
    (hM : ∀ a, 0 < a → DifferentiableAt ℝ M a)
    (hC : ∀ a, 0 < a → DifferentiableAt ℝ C a)
    (hB : ∀ a, 0 < a → DifferentiableAt ℝ B a)
    (hpt : ∀ a, 0 < a → pt a = -deriv (p * M) a)
    (hCt : ∀ a, 0 < a → p a • Ct a =
      -(p a * M a) • deriv C a - deriv (fun y => p y • B y) a)
    (hzero : Tendsto (flux p M C B) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htop : Tendsto (flux p M C B) atTop (𝓝 0))
    (hL : IntegrableOn (fun a => pt a * Real.log (C a).det + p a * ((C a)⁻¹ * Ct a).trace)
      (Ioi 0))
    (hR : IntegrableOn (fun a => p a * ((C a)⁻¹ * deriv C a * (C a)⁻¹ * B a).trace)
      (Ioi 0)) :
    (∫ a in Ioi (0 : ℝ), pt a * Real.log (C a).det + p a * ((C a)⁻¹ * Ct a).trace) =
      -(∫ a in Ioi (0 : ℝ), p a * ((C a)⁻¹ * deriv C a * (C a)⁻¹ * B a).trace) :=
  integral_Ioi_of_flux (fun a ha => hasDerivAt_flux (hdet a ha) (hp a ha) (hM a ha)
    (hC a ha) (hB a ha) (hpt a ha) (hCt a ha)) hzero htop hL hR

end SharpSlicing.MatrixFlux

end
