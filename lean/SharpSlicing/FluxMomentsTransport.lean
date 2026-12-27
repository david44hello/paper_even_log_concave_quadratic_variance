-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FluxMomentsScore

@[expose] public section
noncomputable section

namespace SharpSlicing.FluxMoments

open MeasureTheory Filter Set Observation WidthMoments
open scoped Topology Matrix.Norms.Elementwise

variable {n k : ℕ} {f : Density n} {t a : ℝ}

/-! The uncentered and centered fluxes of Section 7. -/

/-- The full horizontal flux p (M C + B). -/
def fluxC (f : Density n) (k : ℕ) (t a : ℝ) : Mat n :=
  let g := Observation.cond f k t a
  observation f k t a • (avg g (potential f) • cov g + moment g (potential f))

/-- The full vertical flux p (M P + B). -/
def fluxP (f : Density n) (k : ℕ) (t a : ℝ) : ℝ :=
  let g := Observation.cond f k t a
  observation f k t a * (avg g (potential f) * widthSecond f k t a +
    scalarMoment g (fun x => residual f t a x ^ 2) (potential f))

theorem fluxC_apply (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) (i j : Fin n) :
    fluxC f k t a i j = observation f k t a *
      avg (Observation.cond f k t a) (fun x => x i * x j * potential f x) := by
  let g := Observation.cond f k t a
  change observation f k t a * (avg g (potential f) * avg g (fun x => x i * x j) +
    scalarMoment g (fun x => x i * x j) (potential f)) = _
  rw [scalarMoment_eq (integrable_regular hf hk ht ha (regular_entry f i j))
    (integrable_regular hf hk ht ha ((regular_entry f i j).mul (regular_potential f)))]
  dsimp only [g]
  ring

theorem fluxP_eq (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    fluxP f k t a = observation f k t a *
      avg (Observation.cond f k t a) (fun x => potential f x * residual f t a x ^ 2) := by
  let g := Observation.cond f k t a
  have h2 : Integrable (fun x => residual f t a x ^ 2 * g x) := by
    simpa only [one_mul] using integrable_test hf hk ht ha (Regular.const f 1) 2
  have hU : Integrable (fun x => residual f t a x ^ 2 * potential f x * g x) := by
    simp_rw [mul_comm (residual f t a _ ^ 2) (potential f _)]
    exact integrable_test hf hk ht ha (regular_potential f) 2
  dsimp only [fluxP, widthSecond]
  rw [scalarMoment_eq h2 hU]
  simp_rw [mul_comm (residual f t a _ ^ 2) (potential f _)]
  ring

theorem hasDerivAt_fluxC_a (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fluxC f k t)
      (Matrix.of fun i j => k * (observation f k t a *
        avg (Observation.cond f k t a)
          (fun x => x i * x j * potential f x * (residual f t a x)⁻¹)) -
        fluxC f k t a i j) a := by
  apply hasDerivAt_matrix
  intro i j
  rw [Matrix.of_apply, fluxC_apply hf hk ht ha]
  have h := hasDerivAt_weighted_a hf hk ht ha
    ((regular_entry f i j).mul (regular_potential f)) 0
  simp only [Nat.cast_zero, add_zero, pow_zero, mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with d hd
  exact fluxC_apply hf hk ht hd i j

theorem hasDerivAt_fluxP_a (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fluxP f k t)
      (((k : ℝ) + 2) * (observation f k t a *
        avg (Observation.cond f k t a) (fun x => potential f x * residual f t a x)) -
        fluxP f k t a) a := by
  have he (r : ℝ) : r⁻¹ * r^2 = r := by
    by_cases hr : r = 0
    · simp [hr]
    · field_simp
  have h := hasDerivAt_weighted_a hf hk ht ha (regular_potential f) 2
  simp only [Nat.cast_ofNat, he] at h
  rw [fluxP_eq hf hk ht ha]
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with d hd
  exact fluxP_eq hf hk ht hd

/-- Matrix transport with the uncentered horizontal flux. -/
theorem hasDerivAt_pC_t (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun s => observation f k s a • cov (Observation.cond f k s a))
      (-deriv (fluxC f k t) a) t := by
  apply hasDerivAt_matrix
  intro i j
  have hd := hasDerivAt_entry (hasDerivAt_fluxC_a hf hk ht ha).differentiableAt.hasDerivAt i j
  have he : (fun d => fluxC f k t d i j) =ᶠ[𝓝 a]
      (fun d => observation f k t d *
        avg (Observation.cond f k t d) (fun x => x i * x j * potential f x)) := by
    filter_upwards [Ioi_mem_nhds ha] with d hd
    exact fluxC_apply hf hk ht hd i j
  rw [Matrix.neg_apply, ← hd.deriv, he.deriv_eq]
  simpa only [pow_zero, mul_one, Matrix.smul_apply, smul_eq_mul, cov, Matrix.of_apply] using
    hasDerivAt_weighted_t hf hk ht ha (regular_entry f i j) 0

/-- Scalar transport. The flux contains the moving residual squared. -/
theorem hasDerivAt_pP_t (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun s => observation f k s a * widthSecond f k s a)
      (-deriv (fluxP f k t) a) t := by
  have he : fluxP f k t =ᶠ[𝓝 a] (fun d => observation f k t d *
      avg (Observation.cond f k t d) (fun x => potential f x * residual f t d x ^ 2)) := by
    filter_upwards [Ioi_mem_nhds ha] with d hd
    exact fluxP_eq hf hk ht hd
  rw [he.deriv_eq]
  simpa only [one_mul, widthSecond] using
    hasDerivAt_weighted_t hf hk ht ha (Regular.const f 1) 2

/-- Ordinary observation derivative of the centered matrix flux p B. -/
theorem hasDerivAt_pB_C_a (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun d => observation f k t d • moment (Observation.cond f k t d) (potential f))
      (deriv (fluxC f k t) a -
        (deriv (fun d => observation f k t d * avg (Observation.cond f k t d) (potential f)) a •
          cov (Observation.cond f k t a) +
        (observation f k t a * avg (Observation.cond f k t a) (potential f)) •
          deriv (fun d => cov (Observation.cond f k t d)) a)) a := by
  have h := (hasDerivAt_fluxC_a hf hk ht ha).differentiableAt.hasDerivAt.sub
    ((hasDerivAt_pM_a hf hk ht ha).differentiableAt.hasDerivAt.smul
      (hasDerivAt_C_a hf hk ht ha).differentiableAt.hasDerivAt)
  rw [add_comm] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with d
  simp only [Pi.sub_apply, Pi.smul_apply', fluxC, smul_add, mul_smul, add_sub_cancel_left]

/-- Ordinary observation derivative of the centered scalar flux p B. -/
theorem hasDerivAt_pB_P_a (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun d => observation f k t d * scalarMoment (Observation.cond f k t d)
        (fun x => residual f t d x ^ 2) (potential f))
      (deriv (fluxP f k t) a -
        (deriv (fun d => observation f k t d * avg (Observation.cond f k t d) (potential f)) a *
          widthSecond f k t a +
        observation f k t a * avg (Observation.cond f k t a) (potential f) *
          deriv (widthSecond f k t) a)) a := by
  have h := (hasDerivAt_fluxP_a hf hk ht ha).differentiableAt.hasDerivAt.sub
    ((hasDerivAt_pM_a hf hk ht ha).differentiableAt.hasDerivAt.mul
      (hasDerivAt_P_a hf hk ht ha).differentiableAt.hasDerivAt)
  apply h.congr_of_eventuallyEq
  filter_upwards with d
  simp only [Pi.sub_apply, Pi.mul_apply, fluxP]
  ring

/-- The normalized horizontal transport equation in ordinary time derivatives. -/
theorem hasDerivAt_C_t (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun s => cov (Observation.cond f k s a))
      ((-avg (Observation.cond f k t a) (potential f)) •
          deriv (fun d => cov (Observation.cond f k t d)) a -
        (observation f k t a)⁻¹ • deriv
          (fun d => observation f k t d • moment (Observation.cond f k t d) (potential f)) a) t := by
  have hp := (observation_pos hf hk ht ha).ne'
  rw [(hasDerivAt_pB_C_a hf hk ht ha).deriv]
  apply hasDerivAt_matrix
  intro i j
  have h := hasDerivAt_of_mul (H := fun s => cov (Observation.cond f k s a) i j)
    (hasDerivAt_p_t hf hk ht ha) (hasDerivAt_entry (hasDerivAt_pC_t hf hk ht ha) i j) hp
  convert h using 1
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  field_simp
  ring

/-- The normalized vertical transport equation in ordinary time derivatives. -/
theorem hasDerivAt_P_t (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun s => widthSecond f k s a)
      (-avg (Observation.cond f k t a) (potential f) * deriv (widthSecond f k t) a -
        deriv (fun d => observation f k t d * scalarMoment (Observation.cond f k t d)
          (fun x => residual f t d x ^ 2) (potential f)) a / observation f k t a) t := by
  have hp := (observation_pos hf hk ht ha).ne'
  rw [(hasDerivAt_pB_P_a hf hk ht ha).deriv]
  convert hasDerivAt_of_mul (hasDerivAt_p_t hf hk ht ha) (hasDerivAt_pP_t hf hk ht ha) hp using 1
  field_simp
  ring

/-- Horizontal form used before integration by parts, without inverse p. -/
theorem p_smul_deriv_C_t (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    observation f k t a • deriv (fun s => cov (Observation.cond f k s a)) t =
      (-(observation f k t a * avg (Observation.cond f k t a) (potential f))) •
          deriv (fun d => cov (Observation.cond f k t d)) a -
        deriv (fun d => observation f k t d • moment (Observation.cond f k t d) (potential f)) a := by
  rw [(hasDerivAt_C_t hf hk ht ha).deriv, smul_sub, smul_smul, smul_smul,
    mul_inv_cancel₀ (observation_pos hf hk ht ha).ne', one_smul, mul_neg]

/-- Vertical form used before integration by parts, without inverse p. -/
theorem p_mul_deriv_P_t (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    observation f k t a * deriv (fun s => widthSecond f k s a) t =
      -(observation f k t a * avg (Observation.cond f k t a) (potential f)) *
          deriv (widthSecond f k t) a -
        deriv (fun d => observation f k t d * scalarMoment (Observation.cond f k t d)
          (fun x => residual f t d x ^ 2) (potential f)) a := by
  rw [(hasDerivAt_P_t hf hk ht ha).deriv, mul_sub,
    mul_div_cancel₀ _ (observation_pos hf hk ht ha).ne']
  ring

end SharpSlicing.FluxMoments

end
