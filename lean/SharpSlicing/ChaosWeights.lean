-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

/-- The three Hermite sums use masses n tr(A Aₙ), zero below degree two. -/
theorem chaos_weights {m : ℕ → ℝ} (hm : ∀ i, 0 ≤ m i)
    (h0 : m 0 = 0) (h1 : m 1 = 0) {p q z : ℝ}
    (hz : HasSum m z)
    (hp : HasSum (fun i => m i / ((i:ℝ)+1)) p)
    (hq : HasSum (fun i => m i / ((i:ℝ)+1)^2) q) :
    0 ≤ p ∧ 0 ≤ q ∧ 3*p ≤ z ∧ p^2 ≤ q*z := by
  have hp0 : 0 ≤ p :=
    hasSum_le (fun i => show (0 : ℝ) ≤ m i / ((i : ℝ) + 1) from
      div_nonneg (hm i) (add_nonneg (Nat.cast_nonneg i) zero_le_one)) hasSum_zero hp
  have hq0 : 0 ≤ q :=
    hasSum_le (fun i => show (0 : ℝ) ≤ m i / ((i : ℝ) + 1) ^ 2 from
      div_nonneg (hm i) (sq_nonneg _)) hasSum_zero hq
  have h3p_le : ∀ i : ℕ, 3 * (m i / ((i : ℝ) + 1)) ≤ m i := by
    intro i
    by_cases hi0 : i = 0
    · simp [hi0, h0]
    · by_cases hi1 : i = 1
      · simp [hi1, h1]
      · have hi2 : (2 : ℝ) ≤ (i : ℝ) := by
          exact_mod_cast (show 2 ≤ i by omega)
        have hpos : (0 : ℝ) < (i : ℝ) + 1 := by linarith
        rw [← mul_div_assoc, div_le_iff₀ hpos, mul_comm 3]
        exact mul_le_mul_of_nonneg_left (by linarith) (hm i)
  have h3p : 3 * p ≤ z :=
    hasSum_le h3p_le (hp.mul_left 3) hz
  have hterm : ∀ i : ℕ,
      p ^ 2 * m i - 2 * p * z * (m i / ((i : ℝ) + 1)) +
        z ^ 2 * (m i / ((i : ℝ) + 1) ^ 2) =
      m i * (p - z / ((i : ℝ) + 1)) ^ 2 := by
    intro i
    rw [sub_sq, div_pow]
    simp only [div_eq_mul_inv]
    ring
  have hquad :
      HasSum (fun i => p ^ 2 * m i - 2 * p * z * (m i / ((i : ℝ) + 1)) +
        z ^ 2 * (m i / ((i : ℝ) + 1) ^ 2))
        (p ^ 2 * z - 2 * p * z * p + z ^ 2 * q) :=
    ((hz.mul_left (p ^ 2)).sub (hp.mul_left (2 * p * z))).add (hq.mul_left (z ^ 2))
  have hquad_nonneg : 0 ≤ p ^ 2 * z - 2 * p * z * p + z ^ 2 * q :=
    hasSum_le (fun i => show (0 : ℝ) ≤
        p ^ 2 * m i - 2 * p * z * (m i / ((i : ℝ) + 1)) +
          z ^ 2 * (m i / ((i : ℝ) + 1) ^ 2) from by
      rw [hterm i]
      exact mul_nonneg (hm i) (sq_nonneg _)) hasSum_zero hquad
  have hp2 : p ^ 2 ≤ q * z := by
    rcases lt_or_eq_of_le (show 0 ≤ z by linarith) with hz_pos | hz_eq
    · by_contra h
      have hlt : q * z - p ^ 2 < 0 := sub_neg.mpr (lt_of_not_ge h)
      have hneg : z * (q * z - p ^ 2) < 0 := mul_neg_of_pos_of_neg hz_pos hlt
      have heq : z * (q * z - p ^ 2) =
          p ^ 2 * z - 2 * p * z * p + z ^ 2 * q := by ring
      linarith
    · have hp_eq : p = 0 := by linarith
      simp [hp_eq, ← hz_eq]
  exact ⟨hp0, hq0, h3p, hp2⟩

end SharpSlicing

end
