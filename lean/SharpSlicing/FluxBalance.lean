-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FluxFunctions
public import SharpSlicing.MatrixFlux
public import SharpSlicing.CovariancePositive

@[expose] public section
noncomputable section

namespace SharpSlicing.FluxBalance

open Set Observation WidthMoments FluxMoments
open scoped Matrix.Norms.Operator

/-! Section 7. At each positive observation the time derivative of the
cost and the spatial derivative of the current give the bracket excess
weighted by the observation density. -/

variable {n k : ℕ} {f : Density n} {t a : ℝ}

theorem det_cov_pos (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    0 < (cov (Observation.cond f k t a)).det := by
  have hg := cond_law hf hk ht.1 ht.2.le ha
  exact (covariance_positive hg hg.zero_interior fun i j =>
    integrable_regular hf hk ht.1 ha (regular_entry f i j)).det_pos

theorem widthSecond_pos (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    0 < widthSecond f k t a := by
  rw [widthSecond_eq hf hk ht.1 ht.2.le ha]
  exact mul_pos (pow_pos (widthMean_pos hf hk ht.1 ha) 2)
    (add_pos_of_pos_of_nonneg zero_lt_one (dValue_nonneg (cond_law hf hk ht.1 ht.2.le ha) _))

private theorem hasDerivAt_entropy {p : ℝ → ℝ} {pt : ℝ}
    (hp : p t ≠ 0) (hd : HasDerivAt p pt t) :
    HasDerivAt (fun s => -(p s * Real.log (p s))) (-(pt * (Real.log (p t) + 1))) t := by
  refine (hd.fun_mul (hd.log hp)).neg.congr_deriv ?_
  rw [mul_div_cancel₀ _ hp, mul_add, mul_one]

/-- The time derivative with the three raw time derivatives kept explicit
for estimating the integral. -/
theorem hasDerivAt_cost_t (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    let p := observation f k t a
    let C := cov (Observation.cond f k t a)
    let P := widthSecond f k t a
    let pt := deriv (fun s => observation f k s a) t
    let Ct := deriv (fun s => cov (Observation.cond f k s a)) t
    let Pt := deriv (fun s => widthSecond f k s a) t
    HasDerivAt (fun s => Observation.cost f k s a)
      ((2 - 1/100) * (-(pt * (Real.log p + 1))) +
        (pt * Real.log C.det + p * (C⁻¹ * Ct).trace) +
        k * (pt * Real.log P + p * (Pt / P))) t := by
  have hp := (hasDerivAt_p_t hf hk ht.1 ha).differentiableAt.hasDerivAt
  have hC := (hasDerivAt_C_t hf hk ht.1 ha).differentiableAt.hasDerivAt
  have hP := (hasDerivAt_P_t hf hk ht.1 ha).differentiableAt.hasDerivAt
  have he := hasDerivAt_entropy (p := fun s => observation f k s a)
    (observation_pos hf hk ht.1 ha).ne' hp
  have hc := MatrixFlux.hasDerivAt_weighted_logdet (C := fun s => cov (Observation.cond f k s a))
    (det_cov_pos hf hk ht ha).ne' hp hC
  have hv := hp.fun_mul (hP.log (widthSecond_pos hf hk ht ha).ne')
  exact ((he.const_mul (2 - 1/100)).add hc).add (hv.const_mul (k : ℝ))

section Spatial

variable {p M P B : ℝ → ℝ} {C D : ℝ → Mat n} {pt Pt : ℝ} {Ct : Mat n}

/-- The spatial entropy current cancels the time score up to p M'. -/
private theorem entropy_current (hp : DifferentiableAt ℝ p a) (hm : DifferentiableAt ℝ M a)
    (hp0 : p a ≠ 0) (hpt : pt = -deriv (fun d => p d * M d) a) :
    HasDerivAt (fun d => -(p d * M d * Real.log (p d)))
      (- (-(pt * (Real.log (p a) + 1))) + p a * deriv M a) a := by
  have h := hp.hasDerivAt.fun_mul hm.hasDerivAt
  refine (h.fun_mul (hp.hasDerivAt.log hp0)).neg.congr_deriv ?_
  rw [hpt, h.deriv]
  field_simp
  ring

/-- For the horizontal current only the derivative of the weighted
centered moment p D is needed. -/
private theorem horizontal_current (hdet : (C a).det ≠ 0)
    (hm : DifferentiableAt ℝ (fun d => p d * M d) a)
    (hc : DifferentiableAt ℝ C a) (hd : DifferentiableAt ℝ (fun d => p d • D d) a)
    (hpt : pt = -deriv (fun d => p d * M d) a)
    (hct : p a • Ct = -(p a * M a) • deriv C a - deriv (fun d => p d • D d) a) :
    HasDerivAt (fun d => p d * M d * Real.log (C d).det + ((C d)⁻¹ * (p d • D d)).trace)
      (-(pt * Real.log (C a).det + p a * ((C a)⁻¹ * Ct).trace) -
        p a * ((C a)⁻¹ * deriv C a * (C a)⁻¹ * D a).trace) a := by
  have h := (MatrixFlux.hasDerivAt_weighted_logdet hdet hm.hasDerivAt hc.hasDerivAt).add
    (MatrixFlux.hasDerivAt_trace_inv_mul hdet hc.hasDerivAt hd.hasDerivAt)
  refine h.congr_deriv ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hpt,
    MatrixFlux.trace_balance (A := (C a)⁻¹) hct]
  ring

/-- The scalar quotient rule contributes the inverse square of P. -/
private theorem vertical_current (hP0 : P a ≠ 0)
    (hm : DifferentiableAt ℝ (fun d => p d * M d) a)
    (hP : DifferentiableAt ℝ P a) (hb : DifferentiableAt ℝ (fun d => p d * B d) a)
    (hpt : pt = -deriv (fun d => p d * M d) a)
    (hPt : p a * Pt = -(p a * M a) * deriv P a - deriv (fun d => p d * B d) a) :
    HasDerivAt (fun d => p d * M d * Real.log (P d) + p d * B d / P d)
      (-(pt * Real.log (P a) + p a * (Pt / P a)) -
        p a * (B a * deriv P a / P a ^ 2)) a := by
  have h := (hm.hasDerivAt.fun_mul (hP.hasDerivAt.log hP0)).add
    (hb.hasDerivAt.div hP.hasDerivAt hP0)
  refine h.congr_deriv ?_
  rw [hpt, ← mul_div_assoc (p a) Pt, hPt]
  field_simp
  ring

end Spatial

/-- Assemble the three components, using the bracket for the coefficient 2
and the score of M for the correction of 1/100. -/
private theorem combine {m c v z b : ℝ} (p e h u : ℝ) (ht : 0 < t)
    (hm : m = k * z / t) (hb : t * (2 * m - c - k * v) = k * b) :
    (2 - 1/100) * (-e + p * m) + (-h - p * c) + k * (-u - p * v) =
      k * p / t * (b - z / 100) - ((2 - 1/100) * e + h + k * u) := by
  calc
    _ = p / t * (t * (2 * m - c - k * v) - m * t / 100) -
        ((2 - 1/100) * e + h + k * u) := by
      field_simp
      ring
    _ = _ := by
      rw [hb, (eq_div_iff ht.ne').mp hm]
      ring

/-- Exact pointwise balance before using the bracket inequality. -/
theorem hasDerivAt_current_a (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    let g := Observation.cond f k t a
    let w := normWidth f k t a
    HasDerivAt (Observation.current f k t)
      (k * observation f k t a / t * (bracket g w k - zValue g w / 100) -
        deriv (fun s => Observation.cost f k s a) t) a := by
  let p := observation f k t
  let M (d : ℝ) := avg (Observation.cond f k t d) (potential f)
  let C (d : ℝ) := cov (Observation.cond f k t d)
  let D (d : ℝ) := moment (Observation.cond f k t d) (potential f)
  let P := widthSecond f k t
  let B (d : ℝ) := scalarMoment (Observation.cond f k t d)
    (fun x => residual f t d x ^ 2) (potential f)
  have hpt := (hasDerivAt_p_t hf hk ht.1 ha).deriv
  have hpm := (hasDerivAt_pM_a hf hk ht.1 ha).differentiableAt
  have he := entropy_current (p := p) (M := M)
    (hasDerivAt_p_a hf hk ht.1 ha).differentiableAt
    (hasDerivAt_M_a hf hk ht.1 ha).differentiableAt
    (observation_pos hf hk ht.1 ha).ne' hpt
  have hc := horizontal_current (p := p) (M := M) (C := C) (D := D)
    (det_cov_pos hf hk ht ha).ne' hpm
    (hasDerivAt_C_a hf hk ht.1 ha).differentiableAt
    (hasDerivAt_pB_C_a hf hk ht.1 ha).differentiableAt
    hpt (p_smul_deriv_C_t hf hk ht.1 ha)
  have hv := vertical_current (p := p) (M := M) (P := P) (B := B)
    (widthSecond_pos hf hk ht ha).ne' hpm
    (hasDerivAt_P_a hf hk ht.1 ha).differentiableAt
    (hasDerivAt_pB_P_a hf hk ht.1 ha).differentiableAt
    hpt (p_mul_deriv_P_t hf hk ht.1 ha)
  refine (((he.const_mul (2 - 1/100)).add hc).add (hv.const_mul (k : ℝ))).congr_deriv ?_
  rw [(hasDerivAt_cost_t hf hk ht ha).deriv]
  exact combine (p a) _ _ _ ht.1 (hasDerivAt_M_z hf hk ht.1 ht.2.le ha).deriv
    (pathbracket hf hk ht.1 ht.2.le ha)

theorem balance (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    let g := Observation.cond f k t a
    let w := normWidth f k t a
    deriv (fun s => Observation.cost f k s a) t + deriv (Observation.current f k t) a =
      k * observation f k t a / t * (bracket g w k - zValue g w / 100) := by
  dsimp only
  rw [(hasDerivAt_current_a hf hk ht ha).deriv]
  ring

/-- A nonnegative pointwise balance given the conditional bracket inequality. -/
theorem exists_hasDerivAt_current (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a)
    (h : zValue (Observation.cond f k t a) (normWidth f k t a) / 100 ≤
      bracket (Observation.cond f k t a) (normWidth f k t a) k) :
    ∃ r, HasDerivAt (Observation.current f k t) r a ∧
      0 ≤ deriv (fun s => Observation.cost f k s a) t + r := by
  refine ⟨deriv (Observation.current f k t) a,
    (hasDerivAt_current_a hf hk ht ha).differentiableAt.hasDerivAt, ?_⟩
  rw [balance hf hk ht ha]
  exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (observation_pos hf hk ht.1 ha).le) ht.1.le) (sub_nonneg.mpr h)

end SharpSlicing.FluxBalance

end
