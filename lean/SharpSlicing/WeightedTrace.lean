-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.TraceControl
public import SharpSlicing.FluxMomentsScore

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Observation
open ObservationContinuity WidthMoments FluxMoments

variable {n k : ℕ} {f : Density n} {t a : ℝ}

def Uweight (f : Density n) (k : ℕ) (t a : ℝ) (j : ℕ) (x : Vec n) :=
  potential f x / residual f t a x ^ j * Observation.cond f k t a x

theorem Uweight_int (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    {j : ℕ} (hj : j ≤ 1) (i l : Fin n) :
    Integrable (fun x => x i * x l * Uweight f k t a j x) := by
  have hb := (regular_entry f i l).mul (regular_potential f)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl|rfl
  · simpa only [Uweight,pow_zero,div_one,mul_assoc] using integrable_regular hf hk ht ha hb
  · simpa only [Uweight,pow_one,div_eq_mul_inv,mul_assoc] using integrable_test_inv hf hk ht ha hb

theorem potential_between (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (x : Vec n) (hx : 0 < Observation.cond f k t a x) :
    0 ≤ potential f x ∧ potential f x ≤ a/t := by
  obtain ⟨h1,h2⟩ := (cond_pos_iff hf hk ht ha x).mp hx
  refine ⟨hf.potential_nonneg h1,(le_div_iff₀ ht).mpr ?_⟩
  rw [mul_comm]
  exact (sub_pos.mp h2).le

theorem Uweight_trace (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) {j : ℕ} (hj : j ≤ 1) :
    let g := Observation.cond f k t a
    |((cov g)⁻¹ * cov (Uweight f k t a j)).trace| ≤
      (a/t * ((2:ℝ)^(n+k+2)/a^j)) * n := by
  have hg := cond_law hf hk ht.1 ht.2 ha
  let g := Observation.cond f k t a
  apply trace_relative hg.posDef
  intro v
  obtain ⟨hi,he⟩ := direction_integral (Uweight_int hf hk ht.1 ha hj) v
  rw [← he,← (direction_integral hg.int_coord_pair v).2]
  obtain ⟨hi',hdir⟩ := direction_inverse_width hf ⟨ht.1.le,ht.2⟩ ha (show j < k by omega) v
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hdir (div_pos ha ht.1).le)
  unfold avg
  rw [← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi'.const_mul _)
  refine ae_of_all _ fun x => ?_
  obtain hzero|hp := (hg.nonneg x).eq_or_lt
  · simp [Uweight,← hzero]
  obtain ⟨h0,hu⟩ := potential_between hf hk ht.1 ha x hp
  have hr := ((cond_pos_iff hf hk ht.1 ha x).mp hp).2
  have hd := direction_nonneg v x
  unfold Uweight
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ = potential f x * (direction v x / residual f t a x ^ j * g x) := by
      unfold g
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (mul_nonneg (div_nonneg hd (by positivity)) hp.le)

end Observation

end SharpSlicing

end
