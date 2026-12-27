-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.SmallGain

/-- Tilt parameter at which to compare volumes in Lemma 10.2. -/
def s₀ (n : ℕ) : ℝ := 2 / ((n : ℝ) + 3)

variable {n : ℕ} {t m v : ℝ} {H D W : ℝ → ℝ}

theorem s₀_pos (n : ℕ) : 0 < s₀ n := by unfold s₀; positivity

theorem s₀_lt_one (n : ℕ) : s₀ n < 1 := by
  rw [s₀, div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The hypotheses for the scalar comparison. D and W denote the first and second
derivatives. The differential inequality only needs a witness for the third derivative. -/
structure DifferentialData (n : ℕ) (H D W : ℝ → ℝ) (m v : ℝ) : Prop where
  zero : H 0 = 0
  mean : D 0 = m
  variance : W 0 = v
  first : ∀ t ∈ Icc 0 (s₀ n), HasDerivAt H (D t) t
  second : ∀ t ∈ Icc 0 (s₀ n), HasDerivAt D (W t) t
  first_nonneg : ∀ t ∈ Icc 0 (s₀ n), 0 ≤ D t
  second_nonneg : ∀ t ∈ Icc 0 (s₀ n), 0 ≤ W t
  third : ∀ t ∈ Icc 0 (s₀ n), ∃ c, HasDerivAt W c t ∧
    c ≤ (((n : ℝ) + 2) / (1 - t) - D t) * W t

private theorem compare_zero {F : ℝ → ℝ} {s : ℝ}
    (hd : ∀ x ∈ Icc 0 s, ∃ d, HasDerivAt F d x ∧ d ≤ 0)
    (ht : t ∈ Icc 0 s) : F t ≤ F 0 := by
  have hdiff (x : ℝ) (hx : x ∈ Icc 0 s) := (hd x hx).choose_spec.1
  have ha : AntitoneOn F (Icc 0 s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d, h, hle⟩ := hd x (interior_subset hx)
      rwa [h.deriv]
  exact ha (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

/-- The integrating factor avoids division by W, including for uniform laws. -/
theorem DifferentialData.weighted_second_le (h : DifferentialData n H D W m v)
    (ht : t ∈ Icc 0 (s₀ n)) : (1 - t) ^ (n + 2) * W t ≤ v := by
  let F := fun x : ℝ => (1 - x) ^ (n + 2) * W x
  have h0 : F 0 = v := by simp [F, h.variance]
  refine (compare_zero (F := F) ?_ ht).trans_eq h0
  intro x hx
  have hx1 : 0 < 1 - x := sub_pos.mpr (hx.2.trans_lt (s₀_lt_one n))
  obtain ⟨c, hd, hc⟩ := h.third x hx
  refine ⟨_, (((hasDerivAt_id' x).const_sub 1).pow (n+2)).mul hd, ?_⟩
  have hle : c ≤ ((n : ℝ) + 2) / (1 - x) * W x :=
    hc.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (h.first_nonneg x hx))
      (h.second_nonneg x hx))
  rw [div_mul_eq_mul_div, le_div_iff₀ hx1] at hle
  simp only [Nat.cast_add, Nat.cast_ofNat, Pi.pow_apply, show n+2-1 = n+1 by omega]
  rw [pow_succ (1 - x) (n+1)]
  linarith only [mul_le_mul_of_nonneg_left hle (pow_nonneg hx1.le (n+1))]

private theorem inv_pow_le (ht : t ∈ Icc 0 (s₀ n)) :
    (1 - t)⁻¹ ^ (n + 2) ≤ 32 := by
  have hpos : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt (s₀_lt_one n))
  have ha : 0 < (n : ℝ) + 1 := by positivity
  have hb : 0 < (n : ℝ) + 3 := by positivity
  have hle : (1 - t)⁻¹ ≤ 2 / ((n : ℝ) + 1) + 1 := by
    rw [inv_le_iff_one_le_mul₀ hpos, mul_comm]
    calc
      1 = (1 - s₀ n) * (2 / ((n : ℝ) + 1) + 1) := by
        unfold s₀
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left ht.2 _) (by positivity)
  apply (pow_le_pow_left₀ (by positivity) hle (n+2)).trans
  by_cases hn : n = 0
  · subst n
    norm_num
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  calc
    _ ≤ Real.exp (2 / ((n : ℝ) + 1)) ^ (n + 2) :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ ≤ Real.exp (1 : ℝ) ^ 3 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.exp_le_exp]
      push_cast
      rw [← mul_div_assoc, div_le_iff₀ ha]
      linarith
    _ ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    _ ≤ 32 := by norm_num

theorem DifferentialData.second_le (h : DifferentialData n H D W m v)
    (ht : t ∈ Icc 0 (s₀ n)) : W t ≤ 32 * v := by
  have hpos : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt (s₀_lt_one n))
  have hv : 0 ≤ v := h.variance ▸ h.second_nonneg 0 (left_mem_Icc.mpr (s₀_pos n).le)
  calc
    W t ≤ (1 - t)⁻¹ ^ (n + 2) * v := by
      rw [inv_pow, le_inv_mul_iff₀ (pow_pos hpos _)]
      exact h.weighted_second_le ht
    _ ≤ _ := mul_le_mul_of_nonneg_right (inv_pow_le ht) hv

theorem DifferentialData.first_le (h : DifferentialData n H D W m v)
    (ht : t ∈ Icc 0 (s₀ n)) : D t ≤ m + 32 * v * t := by
  have hd (x : ℝ) (hx : x ∈ Icc 0 (s₀ n)) :
      ∃ d, HasDerivAt (fun y => D y - 32 * v * y) d x ∧ d ≤ 0 :=
    ⟨_, (h.second x hx).sub ((hasDerivAt_id' x).const_mul (32 * v)),
      by simpa using sub_nonpos.mpr (h.second_le hx)⟩
  have hle := compare_zero hd ht
  simp only [h.mean, mul_zero, sub_zero] at hle
  exact sub_le_iff_le_add.mp hle

theorem DifferentialData.upper (h : DifferentialData n H D W m v)
    (ht : t ∈ Icc 0 (s₀ n)) : H t ≤ m * t + 16 * v * t ^ 2 := by
  let F := fun x => H x - (m * x + 16 * v * x ^ 2)
  have hd (x : ℝ) (hx : x ∈ Icc 0 (s₀ n)) : ∃ d, HasDerivAt F d x ∧ d ≤ 0 := by
    have hi := hasDerivAt_id' x
    refine ⟨_, (h.first x hx).sub ((hi.const_mul m).add ((hi.pow 2).const_mul (16*v))), ?_⟩
    norm_num
    linarith only [h.first_le hx]
  have hle := compare_zero hd ht
  simpa [F, h.zero, sub_nonpos] using hle

/-- The intermediate estimate before imposing the small variance condition. -/
theorem DifferentialData.comparison (h : DifferentialData n H D W m v) :
    2 / ((n : ℝ) + 3) * (m - 32 * (((n : ℝ) + 2) / ((n : ℝ) + 3)) * v) ≤
      2 * m - ((n : ℝ) + 2) * H (s₀ n) := by
  have he := h.upper (right_mem_Icc.mpr (s₀_pos n).le)
  refine le_trans (le_of_eq ?_) (sub_le_sub_left
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n : ℝ) + 2)) (2*m))
  unfold s₀
  field_simp
  ring

theorem DifferentialData.gain (h : DifferentialData n H D W m v) (hv : v ≤ m / 64) :
    m / ((n : ℝ) + 3) ≤ 2 * m - ((n : ℝ) + 2) * H (s₀ n) := by
  have hv0 : 0 ≤ v := h.variance ▸ h.second_nonneg 0 (left_mem_Icc.mpr (s₀_pos n).le)
  have hr : ((n : ℝ) + 2) / ((n : ℝ) + 3) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  apply le_trans _ h.comparison
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  linarith only [hv, mul_le_mul_of_nonneg_right hr hv0]

end SharpSlicing.SmallGain

end
