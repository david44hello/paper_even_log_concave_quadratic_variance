-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ScalarFluxBoundsMoments
public import SharpSlicing.ScalarFluxBoundsLimits

@[expose] public section
noncomputable section

namespace SharpSlicing.ScalarFluxBounds

open MeasureTheory Filter Set Observation WidthMoments FluxMoments ObservationContinuity
open scoped Topology

variable {n k : ℕ} {f : Density n} {t a : ℝ}

/-! Time derivatives in Section 7. We first estimate the spatial derivative
of the flux with an arbitrary residual power. This keeps the scale of the
moment on the right through the quotient rule. -/

private theorem flux_estimate {p A D I T J K : ℝ} (hp : 0 < p) (hA : 0 ≤ A) (ht : 0 < t)
    (hJ : |J| ≤ a / t * T) (hK : |K| ≤ a / t * I) (hI : a * I ≤ D * T) :
    |A * (p * K) - p * J| ≤ (A * D + a) / t * p * T := by
  calc
    _ ≤ |A * (p * K)| + |p * J| := abs_sub _ _
    _ ≤ A * (p * (a / t * I)) + p * (a / t * T) := by
      simp only [abs_mul, abs_of_pos hp, abs_of_nonneg hA]
      gcongr
    _ = A * p / t * (a * I) + p * (a / t * T) := by ring
    _ ≤ A * p / t * (D * T) + p * (a / t * T) := by gcongr
    _ = _ := by ring

theorem abs_deriv_flux_le (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) (m : ℕ) :
    |deriv (fun d => observation f k t d * avg (Observation.cond f k t d)
      (fun x => potential f x * residual f t d x ^ m)) a| ≤
      (((k:ℝ) + m) * 2^(n+1) + a) / t * observation f k t a *
        avg (Observation.cond f k t a) (fun x => residual f t a x ^ m) := by
  have hi : Integrable (fun x => residual f t a x ^ m * Observation.cond f k t a x) := by
    simpa only [one_mul] using integrable_test hf hk ht.1 ha (Regular.const f 1) m
  obtain ⟨hi', hI⟩ := inverse_weighted_bound hf hk ⟨ht.1.le, ht.2⟩ ha m
  rw [(hasDerivAt_weighted_a hf hk ht.1 ha (regular_potential f) m).deriv]
  refine flux_estimate (observation_pos hf hk ht.1 ha) (by positivity) ht.1
    (abs_avg_potential_mul_le hf hk ht.1 ha hi ?_)
    (abs_avg_potential_mul_le hf hk ht.1 ha hi' ?_) hI
  · intro x hx
    exact pow_nonneg ((cond_pos_iff hf hk ht.1 ha x).mp hx).2.le _
  · intro x hx
    have hR := ((cond_pos_iff hf hk ht.1 ha x).mp hx).2
    exact mul_nonneg (inv_pos.mpr hR).le (pow_nonneg hR.le _)

/-- The observation derivative at fixed positive observation value. -/
theorem abs_deriv_observation_le (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) :
    |deriv (fun s => observation f k s a) t| ≤
      ((k:ℝ) * 2^(n+1) + a) / t * observation f k t a := by
  rw [(hasDerivAt_p_t hf hk ht.1 ha).deriv, abs_neg]
  have hm : avg (Observation.cond f k t a) (fun _ => 1) = 1 := by
    simp only [avg, one_mul, (cond_law hf hk ht.1 ht.2 ha).mass]
  simpa only [pow_zero, mul_one, Nat.cast_zero, add_zero, hm] using
    abs_deriv_flux_le hf hk ht ha 0

/-- The same estimate with two additional powers for the unnormalized
second moment of the residual. -/
theorem abs_deriv_pP_le (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) :
    |deriv (fun s => observation f k s a * widthSecond f k s a) t| ≤
      (((k:ℝ) + 2) * 2^(n+1) + a) / t * observation f k t a * widthSecond f k t a := by
  have h := hasDerivAt_weighted_t hf hk ht.1 ha (Regular.const f 1) 2
  simp only [one_mul] at h
  unfold widthSecond
  rw [h.deriv, abs_neg]
  simpa only [Nat.cast_ofNat] using abs_deriv_flux_le hf hk ht ha 2

/-- The relative derivative of the conditional second moment. -/
theorem abs_deriv_widthSecond_div_le (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) :
    |deriv (fun s => widthSecond f k s a) t / widthSecond f k t a| ≤
      2 * (((k:ℝ) + 1) * 2^(n+1) + a) / t := by
  have hp := observation_pos hf hk ht.1 ha
  have hP := second_pos hf (show 1 ≤ k by omega) ⟨ht.1.le, ht.2⟩ ha
  have dp := (hasDerivAt_p_t hf hk ht.1 ha).differentiableAt.hasDerivAt
  have dpP : DifferentiableAt ℝ (fun s => observation f k s a * widthSecond f k s a) t := by
    simpa only [one_mul, widthSecond] using
      (hasDerivAt_weighted_t hf hk ht.1 ha (Regular.const f 1) 2).differentiableAt
  have dP := hasDerivAt_of_mul (H := fun s => widthSecond f k s a)
    dp dpP.hasDerivAt hp.ne'
  rw [dP.deriv, abs_div, abs_of_pos hP, div_le_iff₀ hP, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hP]
  exact (add_le_add (abs_deriv_pP_le hf hk ht ha)
    (mul_le_mul_of_nonneg_right (abs_deriv_observation_le hf hk ht ha) hP.le)).trans_eq
      (by ring)

/-- A single positive constant suffices on the full time strip.
Its value depends only on the dimension, k and the lower time bound. -/
theorem derivative_bounds (hf : Law f) (hk : 3 ≤ k) {l : ℝ} (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃t a : ℝ⦄, l ≤ t → t ≤ 1 → 0 < a →
      |deriv (fun s => observation f k s a) t| ≤ C * (1+a) * observation f k t a ∧
      |deriv (fun s => widthSecond f k s a) t / widthSecond f k t a| ≤ C * (1+a) := by
  let D := ((k:ℝ) + 1) * 2^(n+1)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨2 * (D + 1) / l, by positivity, ?_⟩
  intro t a ht ht' ha
  have ht0 := hl.trans_le ht
  have hu : t ∈ Ioc (0:ℝ) 1 := ⟨ht0, ht'⟩
  have he : 2 * (D + a) / t ≤ 2 * (D + 1) / l * (1+a) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ?_ hl ht
    nlinarith [mul_nonneg hD ha.le]
  refine ⟨(abs_deriv_observation_le hf hk hu ha).trans ?_,
    (abs_deriv_widthSecond_div_le hf hk hu ha).trans he⟩
  apply mul_le_mul_of_nonneg_right _ (observation_pos hf hk ht0 ha).le
  refine le_trans (div_le_div_of_nonneg_right ?_ ht0.le) he
  unfold D
  have h2 : (0:ℝ) < 2^(n+1) := by positivity
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h2.le]

end SharpSlicing.ScalarFluxBounds

end
