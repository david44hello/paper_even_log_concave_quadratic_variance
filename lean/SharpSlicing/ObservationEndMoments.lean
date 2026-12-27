-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationEndCube
public import SharpSlicing.Affine

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open SharpSlicing.Observation

namespace SharpSlicing.ObservationEnd

variable {n k : ℕ} {f : Density n} {a : ℝ}

/-- Height of the uniform density above x, with zero assigned off the support of f. -/
def sectionHeight (f : Density n) (k : ℕ) (a : ℝ) (x : Vec n) :=
  if 0 < f x then (volume.real (fiber f k a))⁻¹ else 0

def sectionMass (f : Density n) (k : ℕ) (a : ℝ) (x : Vec n) :=
  (2 * max (residual f 1 a x) 0)^k * sectionHeight f k a x

theorem first_symm (x : Vec n) (y : Vec k) :
    firstBlock ((splitBlocks n k).symm (x,y)) = x :=
  congrArg Prod.fst ((splitBlocks n k).apply_symm_apply (x,y))

theorem last_symm (x : Vec n) (y : Vec k) :
    lastBlock ((splitBlocks n k).symm (x,y)) = y :=
  congrArg Prod.snd ((splitBlocks n k).apply_symm_apply (x,y))

theorem section_eq (f : Density n) (a : ℝ) (x : Vec n) (y : Vec k) :
    uniform (fiber f k a) ((splitBlocks n k).symm (x,y)) =
      (box k (residual f 1 a x)).indicator (fun _ => sectionHeight f k a x) y := by
  have he : (splitBlocks n k).symm (x,y) ∈ fiber f k a ↔
      0 < f x ∧ y ∈ box k (residual f 1 a x) := by
    rw [fiber_iff, first_symm, last_symm]
    simp only [box, mem_ofPred_eq, Observation.residual, one_mul, le_sub_iff_add_le']
  by_cases hx : 0 < f x <;> by_cases hy : y ∈ box k (residual f 1 a x) <;>
    simp [uniform, indicator, he, hx, hy, sectionHeight]

theorem section_integral (f : Density n) (k : ℕ) (a : ℝ) (x : Vec n) :
    (∫ y : Vec k, uniform (fiber f k a) ((splitBlocks n k).symm (x,y))) =
      sectionMass f k a x := by
  simp_rw [section_eq, box_mass]
  rfl

theorem section_total (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    (∫ x, sectionMass f k a x) = 1 := by
  have hK := (fiber_body hf hk ha).uniform_law
  have h := hK.mass
  rw [integral_blocks hK.int] at h
  simpa only [section_integral] using h

/-- Factor relating the joint density to the unnormalized volume of a section. -/
def factor (f : Density n) (k : ℕ) (a : ℝ) :=
  f 0 / Real.Gamma ((k:ℝ)+1) * Real.exp (-a) / 2^k

theorem factor_pos (hf : Law f) (k : ℕ) (a : ℝ) : 0 < factor f k a :=
  div_pos (mul_pos (div_pos hf.pos_zero (Real.Gamma_pos_of_pos (by positivity)))
    (Real.exp_pos _)) (by positivity)

theorem joint_section (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) (x : Vec n) :
    gammaDensity k (a - 1 * potential f x) * f x =
      (factor f k a * volume.real (fiber f k a)) * sectionMass f k a x := by
  have hvol := (fiber_body hf hk ha).vol_pos
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · simp [sectionMass, sectionHeight, ← hx]
  have hexp : Real.exp (-(a - potential f x)) * f x = Real.exp (-a) * f 0 := by
    rw [neg_sub, potential, sub_right_comm, Real.exp_sub, Real.exp_sub,
      Real.exp_log hf.pos_zero, Real.exp_log hx, Real.exp_neg]
    field_simp
  simp only [sectionMass, sectionHeight, ite_eq_left hx, Observation.residual, one_mul,
    gammaDensity, ProbabilityTheory.gammaPDFReal, Real.one_rpow, add_sub_cancel_right,
    Real.rpow_natCast]
  split_ifs with h
  · rw [max_eq_left h, mul_pow, factor]
    rw [mul_assoc _ (Real.exp _) (f x), hexp]
    field_simp
  · rw [max_eq_right (le_of_not_ge h), mul_zero, zero_pow (by omega : k ≠ 0)]
    ring

theorem density_one (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    observation f k 1 a = factor f k a * volume.real (fiber f k a) := by
  simp only [observation, avg, joint_section hf hk ha, integral_const_mul,
    section_total hf hk ha, mul_one]

theorem density_one_pos (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    0 < observation f k 1 a := by
  rw [density_one hf hk ha]
  exact mul_pos (factor_pos hf _ _) (fiber_body hf hk ha).vol_pos

theorem cond_eq_section (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) (x : Vec n) :
    cond f k 1 a x = sectionMass f k a x := by
  rw [Observation.cond, joint_section hf hk ha, ← density_one hf hk ha,
    mul_div_cancel_left₀ _ (density_one_pos hf hk ha).ne']

/-- At time one, the conditional density is exactly the horizontal marginal. -/
theorem marginal (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) (x : Vec n) :
    (∫ y : Vec k, uniform (fiber f k a) ((splitBlocks n k).symm (x,y))) =
      cond f k 1 a x := by
  rw [section_integral, cond_eq_section hf hk ha]

theorem cond_mass (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    (∫ x, cond f k 1 a x) = 1 := by
  simp_rw [cond_eq_section hf hk ha, section_total hf hk ha]

theorem cov_fiber_integral (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) (i j : Fin (n+k)) :
    cov (uniform (fiber f k a)) i j =
      ∫ x : Vec n, ∫ y : Vec k, (splitBlocks n k).symm (x,y) i *
        (splitBlocks n k).symm (x,y) j *
        (box k (residual f 1 a x)).indicator (fun _ => sectionHeight f k a x) y := by
  simp only [cov, Matrix.of_apply, avg,
    integral_blocks (Affine.integrable_second_moment_uniform (fiber_body hf hk ha).compact i j),
    section_eq]

theorem horizontal_block (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) (i j : Fin n) :
    cov (uniform (fiber f k a)) (Fin.castAdd k i) (Fin.castAdd k j) =
      cov (cond f k 1 a) i j := by
  rw [cov_fiber_integral hf hk ha]
  change (∫ x : Vec n, ∫ y : Vec k, firstBlock ((splitBlocks n k).symm (x,y)) i *
      firstBlock ((splitBlocks n k).symm (x,y)) j *
      (box k (residual f 1 a x)).indicator (fun _ => sectionHeight f k a x) y) = _
  simp only [first_symm, integral_const_mul, box_mass, cov, Matrix.of_apply, avg,
    cond_eq_section hf hk ha, sectionMass]

theorem mixed_block (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) (i : Fin n) (j : Fin k) :
    cov (uniform (fiber f k a)) (Fin.castAdd k i) (Fin.natAdd n j) = 0 := by
  rw [cov_fiber_integral hf hk ha]
  change (∫ x : Vec n, ∫ y : Vec k, firstBlock ((splitBlocks n k).symm (x,y)) i *
      lastBlock ((splitBlocks n k).symm (x,y)) j *
      (box k (residual f 1 a x)).indicator (fun _ => sectionHeight f k a x) y) = _
  simp only [first_symm, last_symm, mul_assoc, integral_const_mul, box_first, mul_zero,
    integral_zero]

theorem vertical_block (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) (i j : Fin k) :
    cov (uniform (fiber f k a)) (Fin.natAdd n i) (Fin.natAdd n j) =
      if i = j then widthSecond f k 1 a / 3 else 0 := by
  rw [cov_fiber_integral hf hk ha]
  change (∫ x : Vec n, ∫ y : Vec k, lastBlock ((splitBlocks n k).symm (x,y)) i *
      lastBlock ((splitBlocks n k).symm (x,y)) j *
      (box k (residual f 1 a x)).indicator (fun _ => sectionHeight f k a x) y) = _
  simp only [last_symm, box_second]
  by_cases h : i = j
  · simp only [ite_eq_left h, widthSecond, avg, cond_eq_section hf hk ha, sectionMass,
      div_mul_eq_mul_div, integral_div]
  · simp [h]

/-- Reindex the original covariance matrix by the two coordinate blocks. -/
theorem cov_blocks (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    (cov (uniform (fiber f k a))).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (cov (cond f k 1 a)) 0 0
        (Matrix.diagonal (fun _ : Fin k => widthSecond f k 1 a / 3)) := by
  ext (i | i) (j | j)
  · exact horizontal_block hf hk ha i j
  · exact mixed_block hf hk ha i j
  · change cov (uniform (fiber f k a)) (Fin.natAdd n i) (Fin.castAdd k j) = 0
    convert mixed_block hf hk ha j i using 1
    simp only [cov, Matrix.of_apply, avg, mul_comm]
  · simpa only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
      Matrix.diagonal_apply] using vertical_block hf hk ha i j

theorem cov_det (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    (cov (uniform (fiber f k a))).det =
      (cov (cond f k 1 a)).det * (widthSecond f k 1 a / 3)^k := by
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := n) (n := k)),
    cov_blocks hf hk ha, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem cond_posDef (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    (cov (cond f k 1 a)).PosDef := by
  have he : cov (cond f k 1 a) =
      (cov (uniform (fiber f k a))).submatrix (Fin.castAdd k) (Fin.castAdd k) :=
    Matrix.ext fun i j => (horizontal_block hf hk ha i j).symm
  rw [he]
  exact (padded_cov_uniform_posDef (fiber_body hf hk ha)).submatrix (Fin.castAdd_injective n k)

theorem widthSecond_pos (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    0 < widthSecond f k 1 a := by
  let i : Fin k := ⟨0,hk⟩
  have h := (padded_cov_uniform_posDef (fiber_body hf hk ha)).diag_pos
    (i := Fin.natAdd n i)
  rw [vertical_block hf hk ha, ite_eq_left rfl] at h
  linarith

theorem log_cov_det (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    Real.log (cov (uniform (fiber f k a))).det =
      Real.log (cov (cond f k 1 a)).det +
      k * (Real.log (widthSecond f k 1 a) - Real.log 3) := by
  have hp := widthSecond_pos hf hk ha
  rw [cov_det hf hk ha, Real.log_mul (cond_posDef hf hk ha).det_pos.ne' (by positivity),
    Real.log_pow, Real.log_div hp.ne' (by norm_num)]

end SharpSlicing.ObservationEnd

end
