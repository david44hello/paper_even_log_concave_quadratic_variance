-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationContinuityWeight

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open SharpSlicing.Observation
open scoped Topology

namespace SharpSlicing.ObservationContinuity

variable {n k : ℕ} {f : Density n} {a t : ℝ}

variable {m : ℕ} {b : Vec n → ℝ}

/-- Dilation comparison before integration. The residual at the midpoint
dominates both the original residual and half the observation. -/
theorem weight_half (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1)
    (ha : 0 < a) (p : ℕ) (x : Vec n) :
    (a/2)^p * weight f k t a x ≤ weight f (k+p) t a ((1/2:ℝ) • x) := by
  by_cases hx : 0 < f x
  · obtain ⟨hy,hv⟩ := potential_dilation hf hf.pos_zero (1/2) (by norm_num) (by norm_num) x hx
    have hu := hf.potential_nonneg hx
    have hv' : potential f ((1/2:ℝ) • x) ≤ potential f x := by linarith
    rcases le_or_gt (residual f t a x) 0 with hq | hq
    · have he : weight f k t a x = 0 := by
        rw [weight, ite_eq_left hx, max_eq_right hq, zero_pow (by omega : k ≠ 0), mul_zero]
      rw [he, mul_zero]
      exact weight_nonneg _ _ _ _ _
    have hq' : residual f t a x ≤ residual f t a ((1/2:ℝ) • x) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hv' ht.1) _
    have hl : a / 2 ≤ residual f t a ((1/2:ℝ) • x) := by
      unfold Observation.residual at hq ⊢
      linarith only [hq, mul_le_mul_of_nonneg_left hv ht.1]
    rw [weight, weight, ite_eq_left hx, ite_eq_left hy, pow_add, mul_comm ((a/2)^p), mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hv' (neg_nonpos.mpr (sub_nonneg.mpr ht.2))))
      (mul_le_mul (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ hq') _)
        (pow_le_pow_left₀ (by positivity) (le_max_of_le_left hl) _) (by positivity)
        (by positivity)) (by positivity) (Real.exp_pos _).le
  · rw [show weight f k t a x = 0 by simp [weight, hx], mul_zero]
    exact weight_nonneg _ _ _ _ _

theorem Test.N_half (hb : Test f b m) (hn : ∀ x, 0 ≤ b x)
    (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) (p : ℕ) :
    a^p * N f k t a b ≤ 2^(n+m+p) * N f (k+p) t a b := by
  have hi : Test (weight f (k+p) t a) b m :=
    ⟨hb.meas, hb.scale, hb.int_weight hf (by omega) ht ha⟩
  have hr : (0:ℝ) < 1/2 := by norm_num
  have h : (∫ x, (a/2)^p * (b x * weight f k t a x)) ≤
      ∫ x, b x * weight f (k+p) t a ((1/2:ℝ) • x) := by
    apply integral_mono ((hb.int_weight hf hk ht ha).const_mul _) (hi.scaled_int hr)
    intro x
    dsimp only
    rw [mul_left_comm ((a/2)^p)]
    exact mul_le_mul_of_nonneg_left (weight_half hf hk ht ha p x) (hn x)
  rw [integral_const_mul, hb.scale_integral _ hr, one_div, inv_pow, inv_inv, div_pow,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < 2^p)] at h
  rw [pow_add (2:ℝ) (n+m), mul_right_comm]
  exact h

/-- Section 7 inverse-width estimate. The exponent is n+k+m, where
m is zero for mass and two for a squared linear form. -/
theorem Test.pathwidth (hb : Test f b m) (hn : ∀ x, 0 ≤ b x)
    (hf : Law f) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) {j : ℕ} (hj : j < k) :
    N f (k-j) t a b ≤ (2:ℝ)^(n+k+m) / a^j * N f k t a b := by
  have h := hb.N_half hn hf (show 1 ≤ k-j by omega) ht ha j
  rw [Nat.sub_add_cancel hj.le] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha j), mul_comm _ (a^j)]
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega : n+m+j ≤ n+k+m))
    (integral_nonneg fun x => mul_nonneg (hn x) (weight_nonneg _ _ _ _ _)))

theorem weight_mul_pow (hk : 1 ≤ k) (f : Density n) (t a : ℝ) (p : ℕ) (x : Vec n) :
    residual f t a x ^ p * weight f k t a x = weight f (k+p) t a x := by
  simp only [weight]
  split_ifs
  · rcases le_total 0 (residual f t a x) with h | h
    · rw [max_eq_left h, pow_add]
      ring
    · simp [max_eq_right h, zero_pow (by omega : k ≠ 0), zero_pow (by omega : k+p ≠ 0)]
  · rw [mul_zero]

theorem weight_div_pow {j : ℕ} (hj : j < k) (f : Density n) (t a : ℝ) (x : Vec n) :
    weight f k t a x / residual f t a x ^ j = weight f (k-j) t a x := by
  by_cases h : residual f t a x = 0
  · simp [weight, h, zero_pow (by omega : k ≠ 0), zero_pow (by omega : k-j ≠ 0)]
  have he := weight_mul_pow (show 1 ≤ k-j by omega) f t a j x
  rw [Nat.sub_add_cancel hj.le] at he
  rw [← he, mul_div_cancel_left₀ _ (pow_ne_zero _ h)]

theorem Test.inverse_width (hb : Test f b m) (hn : ∀ x, 0 ≤ b x)
    (hf : Law f) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) {j : ℕ} (hj : j < k) :
    Integrable (fun x => b x / residual f t a x ^ j * cond f k t a x) ∧
    avg (cond f k t a) (fun x => b x / residual f t a x ^ j) ≤
      (2:ℝ)^(n+k+m) / a^j * avg (cond f k t a) b := by
  have hk : 1 ≤ k := by omega
  have he (x : Vec n) : b x / residual f t a x ^ j * cond f k t a x =
      b x * weight f (k-j) t a x / N f k t a (fun _ => 1) := by
    rw [cond_eq hf hk, ← weight_div_pow hj]
    ring
  constructor
  · simp_rw [he]
    exact (hb.int_weight hf (by omega) ht ha).div_const _
  · rw [avg_eq hf hk t a b, avg]
    simp_rw [he, integral_div]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hb.pathwidth hn hf ht ha hj) (N_pos hf hk ht ha).le

theorem avg_residual_pow (hf : Law f) (hk : 1 ≤ k) (t a : ℝ) (p : ℕ) :
    avg (cond f k t a) (fun x => residual f t a x ^ p) =
      N f (k+p) t a (fun _ => 1) / N f k t a (fun _ => 1) := by
  rw [avg_eq hf hk]
  simp only [N, weight_mul_pow hk, one_mul]

theorem mean_eq (hf : Law f) (hk : 1 ≤ k) (t a : ℝ) :
    widthMean f k t a = N f (k+1) t a (fun _ => 1) / N f k t a (fun _ => 1) := by
  simpa only [pow_one, widthMean] using avg_residual_pow hf hk t a 1

theorem second_eq (hf : Law f) (hk : 1 ≤ k) (t a : ℝ) :
    widthSecond f k t a = N f (k+2) t a (fun _ => 1) / N f k t a (fun _ => 1) :=
  avg_residual_pow hf hk t a 2

theorem mean_pos (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    0 < widthMean f k t a := by
  rw [mean_eq hf hk]
  exact div_pos (N_pos hf (by omega) ht ha) (N_pos hf hk ht ha)

theorem second_pos (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    0 < widthSecond f k t a := by
  rw [second_eq hf hk]
  exact div_pos (N_pos hf (by omega) ht ha) (N_pos hf hk ht ha)

theorem weight_int (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    Integrable (weight f k t a) := by
  simpa only [one_mul] using (one_test hf).int_weight hf hk ht ha

theorem mean_sq_le (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    widthMean f k t a ^ 2 ≤ widthSecond f k t a := by
  let r := widthMean f k t a
  let W := fun j => weight f j t a
  have hi (j : ℕ) (hj : 1 ≤ j) : Integrable (W j) := weight_int hf hj ht ha
  have h : (∫ x, 2*r * W (k+1) x) ≤ ∫ x, W (k+2) x + r^2 * W k x := by
    refine integral_mono ((hi (k+1) (by omega)).const_mul _)
      ((hi (k+2) (by omega)).add ((hi k hk).const_mul _)) ?_
    intro x
    dsimp only [W]
    rw [← weight_mul_pow hk, ← weight_mul_pow hk, pow_one]
    linarith only [mul_nonneg (sq_nonneg (residual f t a x - r)) (weight_nonneg f k t a x)]
  rw [integral_const_mul, integral_add (hi (k+2) (by omega)) ((hi k hk).const_mul _),
    integral_const_mul] at h
  have h0 := N_pos hf hk ht ha
  have he : N f (k+1) t a (fun _ => 1) = r * N f k t a (fun _ => 1) :=
    (div_eq_iff h0.ne').mp (mean_eq hf hk t a).symm
  rw [second_eq hf hk, le_div_iff₀ h0]
  change r^2 * _ ≤ _
  simp only [N, one_mul] at he ⊢
  unfold W at h
  linarith only [h, congrArg (fun z => (2*r)*z) he]

theorem second_le (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    widthSecond f k t a ≤ a^2 := by
  rw [second_eq hf hk, div_le_iff₀ (N_pos hf hk ht ha)]
  simp only [N, one_mul, ← integral_const_mul]
  apply integral_mono (weight_int hf (by omega) ht ha) ((weight_int hf hk ht ha).const_mul _)
  intro x
  dsimp only [weight]
  split_ifs with hx
  · rw [pow_add, ← mul_assoc, mul_comm (a^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le
      (sub_le_self _ (mul_nonneg ht.1 (hf.potential_nonneg hx))) ha.le) _
  · simp

theorem width_bounds (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    (a / 2^(n+1))^2 ≤ widthMean f k t a ^ 2 ∧
    widthMean f k t a ^ 2 ≤ widthSecond f k t a ∧ widthSecond f k t a ≤ a^2 := by
  refine ⟨pow_le_pow_left₀ (by positivity) ?_ _, mean_sq_le hf hk ht ha, second_le hf hk ht ha⟩
  rw [mean_eq hf hk, div_le_div_iff₀ (by positivity) (N_pos hf hk ht ha), mul_comm _ (2^_)]
  simpa only [pow_one, Nat.add_zero] using
    (one_test hf).N_half (fun _ => zero_le_one) hf hk ht ha 1

theorem inverse_moment (hf : Law f) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a)
    {j : ℕ} (hj : j < k) :
    avg (cond f k t a) (fun x => (residual f t a x ^ j)⁻¹) ≤ 2^(n+k) / a^j := by
  have hk : 1 ≤ k := by omega
  have h := ((one_test hf).inverse_width (fun _ => zero_le_one) hf ht ha hj).2
  rw [avg_eq hf hk t a (fun _ => 1), div_self (N_pos hf hk ht ha).ne', mul_one] at h
  simpa only [one_div, Nat.add_zero] using h

end SharpSlicing.ObservationContinuity

end
