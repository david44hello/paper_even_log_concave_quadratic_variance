-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationContinuityDirection

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open SharpSlicing.Observation
open scoped Topology

namespace SharpSlicing.ObservationContinuity

variable {n k : ℕ} {f : Density n} {a t : ℝ}

/-- Common growth scale of the three logarithms on the positive half-line. -/
def logScale (a : ℝ) := 1 + a + |Real.log a|

theorem one_le_scale (ha : 0 < a) : 1 ≤ logScale a := by
  unfold logScale
  linarith [abs_nonneg (Real.log a)]

theorem le_scale (a : ℝ) : a ≤ logScale a := by
  unfold logScale
  linarith [abs_nonneg (Real.log a)]

theorem log_le_scale (ha : 0 < a) : |Real.log a| ≤ logScale a := by
  unfold logScale
  linarith

theorem logScale_pos (ha : 0 < a) : 0 < logScale a :=
  zero_lt_one.trans_le (one_le_scale ha)

def logFactor (c C : ℝ) (k m : ℕ) := |Real.log c| + |Real.log C| + k + m

theorem log_sandwich {x c C : ℝ} {m : ℕ} (hc : 0 < c) (hC : 0 < C) (ha : 0 < a)
    (hl : c * a^k * (min a 1)^m ≤ x) (hu : x ≤ C * a^k * (1+a)^m) :
    |Real.log x| ≤ logFactor c C k m * logScale a := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  have h1 := Real.log_le_log (by positivity) hl
  have h2 := Real.log_le_log hx hu
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hc.ne' (by positivity),
    Real.log_pow, Real.log_pow] at h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hC.ne' (by positivity),
    Real.log_pow, Real.log_pow] at h2
  have hm : -logScale a ≤ Real.log (min a 1) := by
    rcases le_total a 1 with h | h
    · rw [min_eq_left h]
      exact (abs_le.mp (log_le_scale ha)).1
    · rw [min_eq_right h, Real.log_one]
      exact neg_nonpos.mpr (logScale_pos ha).le
  have hp : Real.log (1+a) ≤ logScale a :=
    (Real.log_le_self (by positivity)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have h3 := mul_le_mul_of_nonneg_right (one_le_scale ha)
    (add_nonneg (abs_nonneg (Real.log c)) (abs_nonneg (Real.log C)))
  obtain ⟨h4,h5⟩ := abs_le.mp (log_le_scale ha)
  unfold logFactor
  rw [abs_le]
  constructor
  · linarith only [h1,h3,neg_le_abs (Real.log c),abs_nonneg (Real.log C),
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) m)]
  · linarith only [h2,h3,le_abs_self (Real.log C),abs_nonneg (Real.log c),
      mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) m)]

def massLogFactor (f : Density n) (k : ℕ) :=
  logFactor (lowerFactor f k 0) (upperFactor f) k n

theorem log_mass_bound (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    |Real.log (N f k t a (fun _ => 1))| ≤ massLogFactor f k * logScale a :=
  log_sandwich (lowerFactor_pos hf k 0) (upperFactor_pos hf) ha
    (pathbounds hf hk ht ha).1 (pathbounds hf hk ht ha).2

def densityLogFactor (f : Density n) (k : ℕ) :=
  1 + |Real.log (f 0)| + |Real.log k.factorial| + massLogFactor f k

theorem log_density_bound (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    |Real.log (observation f k t a)| ≤ densityLogFactor f k * logScale a := by
  rw [density_eq hf hk, Real.log_mul (prefactor_pos hf _ _).ne' (N_pos hf hk ht ha).ne',
    prefactor, Real.log_div (mul_pos (Real.exp_pos _) hf.pos_zero).ne' (by positivity),
    Real.log_mul (Real.exp_pos _).ne' hf.pos_zero.ne', Real.log_exp, densityLogFactor]
  simp only [add_mul, one_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (log_mass_bound hf hk ht ha))
  refine (abs_sub _ _).trans (add_le_add ?_ (le_mul_of_one_le_right (abs_nonneg _) (one_le_scale ha)))
  refine (abs_add_le _ _).trans (add_le_add ?_ (le_mul_of_one_le_right (abs_nonneg _) (one_le_scale ha)))
  rw [abs_neg, abs_of_pos ha]
  exact le_scale a

def widthLogFactor (n : ℕ) := logFactor ((1 / (2:ℝ)^(n+1))^2) 1 2 0

theorem log_width_bound (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    |Real.log (widthSecond f k t a)| ≤ widthLogFactor n * logScale a := by
  obtain ⟨hl,hm,hu⟩ := width_bounds hf hk ht ha
  apply log_sandwich (by positivity) zero_lt_one ha
  · refine le_trans (le_of_eq ?_) (hl.trans hm)
    ring
  · simpa using hu

theorem log_det_bound (hf : Law f) (hk : 1 ≤ k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ a : ℝ, 0 < a →
      |Real.log (cov (cond f k t a)).det| ≤ D * logScale a := by
  obtain ⟨c,C,hc,hC,h⟩ := directional_pathbounds hf hk
  let D := logFactor c C k (n+2) + massLogFactor f k
  refine ⟨(n:ℝ) * D, ?_, ?_⟩
  · unfold D massLogFactor logFactor
    positivity
  intro t ht a ha
  let A := cov_hermitian (cond f k t a)
  have he (i : Fin n) : |Real.log (A.eigenvalues i)| ≤ D * logScale a := by
    obtain ⟨hl,hu⟩ := h t ht a ha _ (A.eigenvectorBasis.orthonormal.1 i)
    have hp : 0 < N f k t a (direction (A.eigenvectorBasis i)) :=
      lt_of_lt_of_le (by positivity) hl
    rw [show A.eigenvalues i = _ from eigenvalue_eq hf hk ht ha i,
      Real.log_div hp.ne' (N_pos hf hk ht ha).ne', show D = logFactor c C k (n+2) + massLogFactor f k by rfl, add_mul]
    exact (abs_sub _ _).trans (add_le_add (log_sandwich hc hC ha hl hu)
      (log_mass_bound hf hk ht ha))
  rw [A.det_eq_prod_eigenvalues]
  change |Real.log (∏ i, A.eigenvalues i)| ≤ _
  rw [Real.log_prod (fun i _ => (eigenvalue_pos hf hk ht ha i).ne')]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, D * logScale a := Finset.sum_le_sum fun i _ => he i
    _ = _ := by simp [mul_assoc]

/-- Uniform bounds for all three logarithms, before multiplying by the density. -/
theorem log_bounds (hf : Law f) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ a : ℝ, 0 < a →
      |Real.log (observation f k t a)| ≤ C * logScale a ∧
      |Real.log (cov (cond f k t a)).det| ≤ C * logScale a ∧
      |Real.log (widthSecond f k t a)| ≤ C * logScale a := by
  obtain ⟨D,hD,h⟩ := log_det_bound hf hk
  let C := 1 + D + densityLogFactor f k + widthLogFactor n
  have hF : 0 ≤ densityLogFactor f k := by
    unfold densityLogFactor massLogFactor logFactor
    positivity
  have hW : 0 ≤ widthLogFactor n := by unfold widthLogFactor logFactor; positivity
  refine ⟨C, by unfold C; positivity, fun t ht a ha => ?_⟩
  have hs := (logScale_pos ha).le
  exact ⟨(log_density_bound hf hk ht ha).trans (mul_le_mul_of_nonneg_right
    (by unfold C; linarith) hs), (h t ht a ha).trans (mul_le_mul_of_nonneg_right
    (by unfold C; linarith) hs), (log_width_bound hf hk ht ha).trans
    (mul_le_mul_of_nonneg_right (by unfold C; linarith) hs)⟩

end SharpSlicing.ObservationContinuity

end
