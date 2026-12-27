-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FluxMomentsWidth
public import SharpSlicing.FluxMomentsTransport

@[expose] public section
noncomputable section

namespace SharpSlicing.FluxMoments

open MeasureTheory Filter Set Observation WidthMoments
open scoped Topology Matrix.Norms.Elementwise

variable {n k : ℕ} {f : Density n} {t a : ℝ}

/-! Section 7, pointwise path identities. The two fluxes are defined by
p (M H + B), and the scalar moment centers the second argument as in
Observation.moment. The time derivatives of C and P after normalization
are hasDerivAt_C_t and hasDerivAt_P_t in FluxMomentsTransport. -/

/-- The two cases of the transport equation, together with the density equation. -/
theorem pathflux (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun s => observation f k s a)
      (-deriv (fun d => observation f k t d * avg (Observation.cond f k t d) (potential f)) a) t ∧
    HasDerivAt (fun s => observation f k s a • cov (Observation.cond f k s a))
      (-deriv (fluxC f k t) a) t ∧
    HasDerivAt (fun s => observation f k s a * widthSecond f k s a)
      (-deriv (fluxP f k t) a) t :=
  ⟨hasDerivAt_p_t hf hk ht ha, hasDerivAt_pC_t hf hk ht ha, hasDerivAt_pP_t hf hk ht ha⟩

/-- The four scores in the observation coordinate. -/
theorem pathscore (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    let g := Observation.cond f k t a
    let R := residual f t a
    let invR := fun x => (R x)⁻¹
    HasDerivAt (fun d => Real.log (observation f k t d)) (k * avg g invR - 1) a ∧
    HasDerivAt (fun d => avg (Observation.cond f k t d) (potential f))
      (k * scalarMoment g (potential f) invR) a ∧
    HasDerivAt (fun d => cov (Observation.cond f k t d)) ((k : ℝ) • moment g invR) a ∧
    HasDerivAt (widthSecond f k t)
      (2 * widthMean f k t a + k * scalarMoment g (fun x => R x ^ 2) invR) a :=
  ⟨hasDerivAt_log_p_a hf hk ht ha, hasDerivAt_M_a hf hk ht ha,
    hasDerivAt_C_a hf hk ht ha, hasDerivAt_P_a hf hk ht ha⟩

/-- The trace term in the horizontal contribution, with the cyclic order
of the pairing obtained directly from the trace identity. -/
theorem t_mul_trace_C (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    let g := Observation.cond f k t a
    let C' := deriv (fun d => cov (Observation.cond f k t d)) a
    t * ((cov g)⁻¹ * C' * (cov g)⁻¹ * moment g (potential f)).trace =
      k * pairValue g (normWidth f k t a) := by
  dsimp only [pairValue, pairing]
  rw [(hasDerivAt_C_y hf hk ht ht' ha).deriv, ← smul_eq_mul, ← Matrix.trace_smul,
    ← Matrix.mul_smul, t_smul_B_C hf hk ht ht' ha]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.mul_assoc ((cov _)⁻¹ * _), Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hr := (widthMean_pos hf hk ht ha).ne'
  field_simp

/-- The vertical contribution, with the sign from integration by parts. -/
theorem neg_t_mul_score_P (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    let g := Observation.cond f k t a
    let w := normWidth f k t a
    let S := 1 + dValue g w
    let B := scalarMoment g (fun x => residual f t a x ^ 2) (potential f)
    (-(t * B)) * deriv (widthSecond f k t) a / widthSecond f k t a ^ 2 =
      (2 - k * (S * (1 + zValue g w) - 1)) * cross g w / S ^ 2 := by
  dsimp only
  rw [t_mul_B_P hf hk ht ht' ha, (hasDerivAt_P_w hf hk ht ht' ha).deriv,
    widthSecond_eq hf hk ht ht' ha]
  have hr := (widthMean_pos hf hk ht ha).ne'
  have hS : 0 < 1 + dValue (Observation.cond f k t a) (normWidth f k t a) :=
    add_pos_of_pos_of_nonneg zero_lt_one (dValue_nonneg (cond_law hf hk ht ht' ha) _)
  field_simp


/-- The time score of the observation density. Both averages are with
respect to the current conditional density. -/
theorem hasDerivAt_log_p_t (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun s => Real.log (observation f k s a))
      (avg (Observation.cond f k t a) (potential f) -
        k * avg (Observation.cond f k t a) (fun x => potential f x * (residual f t a x)⁻¹)) t := by
  have hp := (observation_pos hf hk ht ha).ne'
  have h := (hasDerivAt_p_t hf hk ht ha).log hp
  rw [(hasDerivAt_pM_a hf hk ht ha).deriv] at h
  convert h using 1
  field_simp
  ring

/-- The three local terms after integration by parts give the bracket
pointwise. No integration or interchange of limits is asserted here. -/
theorem pathbracket (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    let g := Observation.cond f k t a
    let w := normWidth f k t a
    let M' := deriv (fun d => avg (Observation.cond f k t d) (potential f)) a
    let C' := deriv (fun d => cov (Observation.cond f k t d)) a
    let P' := deriv (widthSecond f k t) a
    let B := scalarMoment g (fun x => residual f t a x ^ 2) (potential f)
    t * (2 * M' - ((cov g)⁻¹ * C' * (cov g)⁻¹ * moment g (potential f)).trace -
      k * (B * P' / widthSecond f k t a ^ 2)) = k * bracket g w k := by
  have hC := t_mul_trace_C hf hk ht ht' ha
  have hP := neg_t_mul_score_P hf hk ht ht' ha
  dsimp only at hC hP ⊢
  rw [(hasDerivAt_M_z hf hk ht ht' ha).deriv, mul_sub, mul_sub, hC, mul_left_comm t,
    mul_div_cancel₀ _ ht.ne']
  dsimp only [bracket]
  rw [← hP]
  ring

end SharpSlicing.FluxMoments

end
