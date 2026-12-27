-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FluxMomentsScore
public import SharpSlicing.ObservationContinuityMoments

@[expose] public section
noncomputable section

namespace SharpSlicing.ScalarFluxBounds

open MeasureTheory Filter Set Observation WidthMoments FluxMoments ObservationContinuity
open scoped Topology

variable {n k : ℕ} {f : Density n} {t a : ℝ}

/-! The potential and its conditional mean both lie between zero and a/t on
the support of the conditional law. Multiplication by a nonnegative test
preserves the bound relative to the mass of that test. -/

private theorem cond_nonneg (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (x : Vec n) : 0 ≤ Observation.cond f k t a x :=
  div_nonneg (mul_nonneg (ObservationEnd.gamma_nonneg _ _) (hf.nonneg x))
    (observation_pos hf hk ht ha).le

theorem potential_bounds (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    {x : Vec n} (hx : 0 < Observation.cond f k t a x) :
    0 ≤ potential f x ∧ potential f x < a / t := by
  have h : x ∈ {y | 0 < Observation.cond f k t a y} := hx
  rw [cond_support hf hk ht ha] at h
  exact ⟨hf.potential_nonneg h.1, h.2⟩

private theorem abs_avg_mul_le {g : Density n} {b v : Vec n → ℝ} {A : ℝ}
    (hg : ∀ x, 0 ≤ g x) (hi : Integrable (fun x => b x * g x))
    (hb : ∀ x, 0 < g x → 0 ≤ b x) (hv : ∀ x, 0 < g x → |v x| ≤ A) :
    |avg g (fun x => v x * b x)| ≤ A * avg g b := by
  unfold avg
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.const_mul A)
  refine ae_of_all _ fun x => ?_
  dsimp only
  rcases (hg x).eq_or_lt with h | h
  · simp [← h]
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg (hb x h) h.le)]
  exact mul_le_mul_of_nonneg_right (hv x h) (mul_nonneg (hb x h) h.le)

theorem abs_avg_potential_mul_le (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    {b : Vec n → ℝ} (hi : Integrable (fun x => b x * Observation.cond f k t a x))
    (hb : ∀ x, 0 < Observation.cond f k t a x → 0 ≤ b x) :
    |avg (Observation.cond f k t a) (fun x => potential f x * b x)| ≤
      a / t * avg (Observation.cond f k t a) b := by
  apply abs_avg_mul_le (cond_nonneg hf hk ht ha) hi hb
  intro x hx
  obtain ⟨h, h'⟩ := potential_bounds hf hk ht ha hx
  exact (abs_of_nonneg h).trans_le h'.le

theorem M_bounds (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    0 ≤ avg (Observation.cond f k t a) (potential f) ∧
      avg (Observation.cond f k t a) (potential f) ≤ a / t := by
  constructor
  · apply integral_nonneg
    intro x
    rcases (cond_nonneg hf hk ht ha x).eq_or_lt with h | h
    · simp [← h]
    exact mul_nonneg (potential_bounds hf hk ht ha h).1 h.le
  · have h := abs_avg_potential_mul_le hf hk ht ha
      (integrable_regular hf hk ht ha (Regular.const f 1)) (fun _ _ => zero_le_one)
    have he : avg (Observation.cond f k t a) (fun _ => 1) = 1 := by
      simp only [avg, Observation.cond, one_mul, integral_div]
      exact div_self (observation_pos hf hk ht ha).ne'
    simp only [he, mul_one] at h
    exact (le_abs_self _).trans h

theorem abs_M_le (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    |avg (Observation.cond f k t a) (potential f)| ≤ a / t := by
  obtain ⟨h, h'⟩ := M_bounds hf hk ht ha
  exact (abs_of_nonneg h).trans_le h'

theorem abs_B_le (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    |scalarMoment (Observation.cond f k t a) (fun x => residual f t a x ^ 2)
      (potential f)| ≤ a / t * widthSecond f k t a := by
  have hi : Integrable (fun x => residual f t a x ^ 2 * Observation.cond f k t a x) := by
    simpa only [one_mul] using integrable_test hf hk ht ha (Regular.const f 1) 2
  unfold scalarMoment widthSecond
  simp_rw [mul_comm (residual f t a _ ^ 2)]
  apply abs_avg_mul_le (cond_nonneg hf hk ht ha) hi (fun x _ => sq_nonneg _)
  intro x hx
  obtain ⟨hU, hU'⟩ := potential_bounds hf hk ht ha hx
  obtain ⟨hM, hM'⟩ := M_bounds hf hk ht ha
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hM).trans hU'.le, (sub_le_self _ hU).trans hM'⟩

theorem abs_B_div_P_le (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    |scalarMoment (Observation.cond f k t a) (fun x => residual f t a x ^ 2)
      (potential f) / widthSecond f k t a| ≤ a / t := by
  have hP : 0 ≤ widthSecond f k t a :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (cond_nonneg hf hk ht ha x)
  rcases hP.eq_or_lt with h | h
  · rw [← h, div_zero, abs_zero]
    exact (div_pos ha ht).le
  rw [abs_div, abs_of_pos h, div_le_iff₀ h]
  exact abs_B_le hf hk ht ha

/-- One half-dilation controls the loss of a single residual power for
every nonnegative integer moment, including the zeroth moment. -/
theorem inverse_weighted_bound (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Icc (0:ℝ) 1)
    (ha : 0 < a) (m : ℕ) :
    Integrable (fun x => (residual f t a x)⁻¹ * residual f t a x ^ m *
      Observation.cond f k t a x) ∧
    a * avg (Observation.cond f k t a)
      (fun x => (residual f t a x)⁻¹ * residual f t a x ^ m) ≤
      2^(n+1) * avg (Observation.cond f k t a) (fun x => residual f t a x ^ m) := by
  have hk' : 1 ≤ k := by omega
  have hj : 1 ≤ k+m-1 := by omega
  have he := mixed_avg_eq hf hk' (show 1 < k+m by omega) t a (fun _ => 1)
  simp only [one_mul, pow_one, div_eq_inv_mul] at he
  have hN := N_pos hf hk' ht ha
  constructor
  · apply Integrable.of_integral_ne_zero
    exact he.trans_ne (mul_pos (inv_pos.mpr hN) (N_pos hf hj ht ha)).ne'
  · rw [he, avg_residual_pow hf hk', ← div_eq_inv_mul, ← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hN.le
    simpa only [pow_one, Nat.add_zero, Nat.sub_add_cancel (show 1 ≤ k+m by omega)] using
      (one_test hf).N_half (fun _ => zero_le_one) hf hj ht ha 1

end SharpSlicing.ScalarFluxBounds

end
