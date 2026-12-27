-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationContinuityLog

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open SharpSlicing.Observation
open scoped Topology

namespace SharpSlicing.ObservationContinuity

variable {n k : ℕ} {f : Density n} {a t : ℝ}

/-- Integrable envelope with any fixed polynomial power. Keeping the gamma
density explicit makes it possible to absorb poles in a at zero as well. -/
def envelope (k m : ℕ) (a : ℝ) :=
  (1+a)^m * (gammaDensity k a * logScale a)

theorem envelope_nonneg (k m : ℕ) (ha : 0 < a) : 0 ≤ envelope k m a :=
  mul_nonneg (by positivity)
    (mul_nonneg (ObservationEnd.gamma_nonneg k a) (logScale_pos ha).le)

theorem envelope_int (hk : 1 ≤ k) (m : ℕ) : Integrable (envelope k m) := by
  induction m generalizing k with
  | zero =>
    have h := ((ObservationEnd.gamma_int k).add (ObservationEnd.gamma_first_int k)).add
      (ObservationEnd.gamma_log_int hk).norm
    refine h.congr (ae_of_all _ fun a => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (ObservationEnd.gamma_nonneg k a), envelope, logScale, pow_zero, one_mul]
    ring
  | succ m ih =>
    refine ((ih hk).add ((ih (by omega : 1 ≤ k+1)).const_mul ((k:ℝ)+1))).congr
      (ae_of_all _ fun a => ?_)
    simp only [Pi.add_apply, envelope, pow_succ]
    linear_combination -(1+a)^m * logScale a * (ObservationEnd.gamma_succ k a)

theorem envelope_div_int (m : ℕ) {j : ℕ} (hj : j < k) :
    Integrable (fun a => envelope k m a / a^j) := by
  induction j generalizing k with
  | zero => simpa using envelope_int (show 1 ≤ k by omega) m
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      refine ((ih (show j < k by omega)).div_const ((k:ℝ)+1)).congr
        (ae_of_all _ fun a => ?_)
      dsimp only [envelope]
      by_cases ha : a = 0
      · have hz : gammaDensity k 0 = 0 := by
          rw [ObservationEnd.gamma_eq _ le_rfl, zero_pow (by omega : k ≠ 0)]
          ring
        simp [ha, hz]
      · have h := ObservationEnd.gamma_succ k a
        rw [pow_succ]
        field_simp
        linear_combination (1+a)^m * logScale a * h

theorem density_upper (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    observation f k t a ≤ Real.exp 1 * (1+a)^n * gammaDensity k a := by
  rw [density_eq hf hk]
  refine (mul_le_mul_of_nonneg_left (pathbounds hf hk ht ha).2
    (prefactor_pos hf k a).le).trans_eq ?_
  have h0 := hf.pos_zero
  rw [prefactor, upperFactor, ObservationEnd.gamma_eq k ha.le]
  field_simp

/-- The envelope for a test of order (1+a)^m times the logarithmic scale.
The constant C and growth estimate may be supplied by a derivative calculation. -/
theorem weighted_bound (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a)
    {m : ℕ} {C y : ℝ} (hC : 0 ≤ C) (hy : |y| ≤ C * (1+a)^m * logScale a) :
    ‖y * observation f k t a‖ ≤ C * Real.exp 1 * envelope k (n+m) a := by
  rw [norm_mul, Real.norm_of_nonneg (density_pos hf hk ht ha).le, Real.norm_eq_abs]
  refine (mul_le_mul hy (density_upper hf hk ht ha) (density_pos hf hk ht ha).le
    (mul_nonneg (by positivity) (logScale_pos ha).le)).trans_eq ?_
  rw [envelope, pow_add]
  ring

/-- One majorant works simultaneously for the entropy, the horizontal
log determinant, and the vertical second-moment logarithm. Every fixed
extra polynomial factor and every pole of order less than k are allowed. -/
theorem common_majorant (hf : Law f) (hk : 1 ≤ k) :
    ∃ B : ℝ → ℝ, Integrable B ∧
      (∀ m j : ℕ, j < k → Integrable (fun a => (1+a)^m * B a / a^j)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ a : ℝ, 0 < a →
        ‖observation f k t a * Real.log (observation f k t a)‖ ≤ B a ∧
        ‖Real.log (cov (cond f k t a)).det * observation f k t a‖ ≤ B a ∧
        ‖Real.log (widthSecond f k t a) * observation f k t a‖ ≤ B a := by
  obtain ⟨C,hC,h⟩ := log_bounds hf hk
  refine ⟨fun a => C * Real.exp 1 * envelope k n a, (envelope_int hk n).const_mul _, ?_, ?_⟩
  · intro m j hj
    refine ((envelope_div_int (n+m) hj).const_mul (C * Real.exp 1)).congr
      (ae_of_all _ fun a => ?_)
    simp only [envelope, pow_add]
    ring
  intro t ht a ha
  have hl (y : ℝ) (hy : |y| ≤ C * logScale a) :
      ‖y * observation f k t a‖ ≤ C * Real.exp 1 * envelope k n a := by
    exact weighted_bound (m := 0) hf hk ht ha hC.le (by simpa only [pow_zero, mul_one] using hy)
  obtain ⟨hd,hh,hv⟩ := h t ht a ha
  rw [mul_comm (observation f k t a)]
  exact ⟨hl _ hd, hl _ hh, hl _ hv⟩

/-- Once the pointwise derivative is bounded by a polynomial times the density
and the logarithmic scale, this supplies a time-independent integrable bound.
The possible pole at zero is absorbed by k powers of the observation. -/
theorem growth_majorant (hf : Law f) {j : ℕ} (hj : j < k) (m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ a : ℝ, 0 < a →
      C * (1+a)^m * logScale a * observation f k t a / a^j ≤ B a := by
  refine ⟨_, (envelope_div_int (n+m) hj).const_mul (C * Real.exp 1), ?_⟩
  intro t ht a ha
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (pow_pos ha _).le
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply weighted_bound hf (by omega) ht ha hC
  rw [abs_of_nonneg (mul_nonneg (by positivity) (logScale_pos ha).le)]

end SharpSlicing.ObservationContinuity

end
