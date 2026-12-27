-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.WidthDual

@[expose] public section
noncomputable section

open MeasureTheory
open scoped Matrix

namespace SharpSlicing.WidthDual

/- Section 8. MixedVariance states (8.1) in the original coordinates.
Its proof by curvature and approximation is separate. The deduction below gives
(8.2) and the scalar H estimate used in Section 9. -/

open Observation
open ProbabilityTheory hiding moment

variable {n k : ℕ} {g : Density n} {w : Vec n → ℝ}

/-- In raw coordinates the symmetric matrix A represents the whitened matrix
C^(1/2) A C^(1/2), where C is the covariance of the conditional law. -/
def MixedVariance (g : Density n) (w : Vec n → ℝ) (k : ℕ) : Prop :=
  ∀ A : Mat n, A.IsSymm → ∀ F : ℝ → ℝ, IsTest F →
    var g (quad A + (F ∘ w)) ≤
      549/100 * (A * cov g * A * cov g).trace + energy g w F / k

open scoped MatrixOrder in
/-- Convert the printed (8.1) to raw coordinates by testing with Λ = S A S,
where S is the positive square root of the covariance. -/
theorem mixedVariance_of_whitened (hg : Law g)
    (hm : ∀ Λ : Mat n, Λ.IsSymm → ∀ F : ℝ → ℝ, IsTest F →
      var g ((fun x => quad Λ ((CFC.sqrt (cov g))⁻¹ *ᵥ x)) + (F ∘ w)) ≤
        549/100 * (Λ * Λ).trace + energy g w F / k) :
    MixedVariance g w k := by
  let S := CFC.sqrt (cov g)
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSS : S*S = cov g := CFC.sqrt_mul_sqrt_self _ hg.posDef.posSemidef.nonneg
  have hu : IsUnit S.det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply ((Commute.refl S).isUnit_mul_iff.mp ?_).1
    rw [hSS]
    exact hg.posDef.isUnit
  have hs := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hi := Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian
  intro A hA F hF
  have hΛ : (S * A * S).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hs.eq, hA.eq, Matrix.mul_assoc]
  have hq : (fun x => quad (S * A * S) (S⁻¹ *ᵥ x)) = quad A := by
    funext x
    rw [Variance.quad_map hi]
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
      Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  have ht : (S * A * S * (S * A * S)).trace = (A * cov g * A * cov g).trace := by
    rw [← hSS]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm S]
    simp only [Matrix.mul_assoc]
  have h := hm _ hΛ F hF
  rw [hq, ht] at h
  exact h

theorem quad_mem (hg : Law g) (A : Mat n) : MemLp (quad A) 2 (densityMeasure g) := by
  apply (memLp_two_iff_integrable_sq (by unfold quad; fun_prop)).mpr
  rw [densityMeasure, integrable_withDensity_iff_integrable_smul'
    hg.upper.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hg.nonneg _), smul_eq_mul, mul_comm (g _) _]
  exact Variance.int_quad_pow hg A 2

private theorem coord_product_mem (hg : Law g) (i j : Fin n) :
    MemLp (fun x : Vec n => x i * x j) 2 (densityMeasure g) := by
  have he : quad (Matrix.single i j (1:ℝ)) = fun x : Vec n => x i * x j := by
    funext x
    rw [Variance.quad_dot, Matrix.single_mulVec, one_mul]
    change x ⬝ᵥ Pi.single i (x j) = _
    rw [dotProduct_single]
  rw [← he]
  exact quad_mem hg _

/-- The centered moment matrix is paired with the raw quadratic by the trace. -/
theorem cov_quad (hg : Law g) {φ : Vec n → ℝ} (hφ : MemLp φ 2 (densityMeasure g))
    (A : Mat n) :
    covariance φ (quad A) (densityMeasure g) = (A * moment g φ).trace := by
  let _ := prob hg
  let t (i j : Fin n) (x : Vec n) := A i j * (x j * x i)
  have ht (i j : Fin n) : MemLp (t i j) 2 (densityMeasure g) :=
    (coord_product_mem hg j i).const_mul (A i j)
  have hrow (i : Fin n) : MemLp (fun x => ∑ j, t i j x) 2 (densityMeasure g) :=
    memLp_finsetSum _ fun j _ => ht i j
  have he : quad A = fun x => ∑ i, ∑ j, t i j x := by
    funext x
    unfold quad t
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [covariance_comm, he, covariance_fun_sum_left hrow hφ]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [covariance_fun_sum_left (ht i) hφ]
  apply Finset.sum_congr rfl
  intro j _
  unfold t
  rw [covariance_const_mul_left, moment_entry hg hφ]

/-- Raw form of the choice Λ = Tφ / γ in the whitened variables. -/
def dualMatrix (g : Density n) (φ : Vec n → ℝ) : Mat n :=
  (549/100 : ℝ)⁻¹ • ((cov g)⁻¹ * moment g φ * (cov g)⁻¹)

theorem dualMatrix_symm (hg : Law g) (φ : Vec n → ℝ) : (dualMatrix g φ).IsSymm := by
  have hc := Matrix.isHermitian_iff_isSymm.mp hg.posDef.inv.isHermitian
  have hm : (moment g φ)ᵀ = moment g φ := by
    ext i j
    simp only [Matrix.transpose_apply, moment, Matrix.of_apply]
    apply congrArg (avg g)
    funext x
    rw [mul_comm (x j) (x i)]
  unfold dualMatrix
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hc.eq, hm, Matrix.mul_assoc]

theorem cov_dualMatrix (hg : Law g) {φ : Vec n → ℝ}
    (hφ : MemLp φ 2 (densityMeasure g)) :
    covariance φ (quad (dualMatrix g φ)) (densityMeasure g) = pairing g φ φ / (549/100) := by
  rw [cov_quad hg hφ, dualMatrix, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    pairing, div_eq_inv_mul _ (549/100 : ℝ)]

theorem dualMatrix_penalty (hg : Law g) (φ : Vec n → ℝ) :
    549/100 * (dualMatrix g φ * cov g * dualMatrix g φ * cov g).trace =
      pairing g φ φ / (549/100) := by
  have hc : IsUnit (cov g).det := isUnit_iff_ne_zero.mpr hg.posDef.det_pos.ne'
  have he : dualMatrix g φ * cov g = (549/100 : ℝ)⁻¹ • ((cov g)⁻¹ * moment g φ) := by
    rw [dualMatrix, Matrix.smul_mul, Matrix.nonsing_inv_mul_cancel_right _ _ hc]
  rw [Matrix.mul_assoc (dualMatrix g φ * cov g), he, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← Matrix.mul_assoc, pairing]
  ring

theorem IsTest.smul {F : ℝ → ℝ} (hF : IsTest F) (r : ℝ) : IsTest (r • F) := by
  obtain ⟨c,a,b,he⟩ := hF
  refine ⟨r*c,r*a,r*b,fun x => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, he]
  ring

theorem energy_smul (g : Density n) (w : Vec n → ℝ) (F : ℝ → ℝ) (r : ℝ) :
    energy g w (r • F) = r^2 * energy g w F := by
  unfold energy avg
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [deriv_const_smul_field r F, smul_eq_mul]
  ring

/-- Applying (8.1) to kF removes the denominator in the derivative term. -/
theorem MixedVariance.rescaled (hm : MixedVariance g w k) (A : Mat n) (hA : A.IsSymm)
    {F : ℝ → ℝ} (hF : IsTest F) :
    var g (quad A + (k : ℝ) • (F ∘ w)) ≤
      549/100 * (A * cov g * A * cov g).trace + k * energy g w F := by
  have he : energy g w ((k : ℝ) • F) / k = k * energy g w F := by
    rw [energy_smul, sq, mul_assoc]
    by_cases hk : (k : ℝ) = 0
    · simp [hk]
    · rw [mul_div_cancel_left₀ _ hk]
  have h := hm A hA _ (hF.smul k)
  rw [he] at h
  exact h

/-- Nonnegativity of the variance of the residual φ - ψ. -/
theorem twice_cov_le (hg : Law g) {φ ψ : Vec n → ℝ}
    (hφ : MemLp φ 2 (densityMeasure g)) (hψ : MemLp ψ 2 (densityMeasure g)) :
    2 * covariance φ ψ (densityMeasure g) ≤ var g φ + var g ψ := by
  let _ := prob hg
  have h : 0 ≤ var g (φ - ψ) := by
    rw [var, Variance.avg_measure hg]
    exact integral_nonneg fun _ => sq_nonneg _
  rw [← covariance_self hg, covariance_sub_sub hφ hψ hφ hψ,
    covariance_self hg, covariance_self hg, covariance_comm ψ φ] at h
  linarith only [h]

/-- Equation (8.2) follows from (8.1) for every square-integrable observable.
The only scalar function used on the right of the residual is kF. -/
theorem MixedVariance.mixedDual (hm : MixedVariance g w k) (h : WidthLaw g w) :
    MixedDual g w k := by
  let _ := prob h.law
  intro φ hφ F hF
  have hq := quad_mem h.law (dualMatrix g φ)
  have hf := (hF.mem h).1.const_smul (k : ℝ)
  have hres := twice_cov_le h.law hφ (hq.add hf)
  rw [covariance_add_right hφ hq hf, cov_dualMatrix h.law hφ, covariance_smul_right] at hres
  have hvar := hm.rescaled _ (dualMatrix_symm h.law φ) hF
  rw [dualMatrix_penalty h.law] at hvar
  linarith only [hres, hvar]

/-- Setting the matrix to zero in (8.1) gives the scalar variance estimate. -/
theorem MixedVariance.scalar (hm : MixedVariance g w k) (hg : Law g)
    {F : ℝ → ℝ} (hF : IsTest F) :
    k * var g (F ∘ w) ≤ energy g w F := by
  have hzero : quad (0 : Mat n) = 0 := by
    funext x
    simp [quad]
  have h := hm 0 Matrix.isSymm_zero F hF
  simp only [hzero, zero_add, zero_mul, Matrix.trace_zero, mul_zero] at h
  rcases (Nat.cast_nonneg (α := ℝ) k).eq_or_lt with hk | hk
  · rw [← hk, zero_mul, energy, Variance.avg_measure hg]
    exact integral_nonneg fun _ => sq_nonneg _
  · rw [mul_comm]
    exact (le_div_iff₀ hk).mp h

/-- The width discrepancy as a scalar function, before composition with w. -/
def Htest (r : ℝ) := (r-1) - (1-r⁻¹)

theorem Htest_eq : Htest = test 0 (-1) := by
  funext r
  simp [Htest, test]

theorem isTest_Htest : IsTest Htest := Htest_eq.symm ▸ isTest_test 0 (-1)

theorem weighted_deriv_Htest {r : ℝ} (hr : 0 < r) :
    r * deriv Htest r = (r-1) + (1-r⁻¹) := by
  rw [Htest_eq, weighted_deriv_test _ _ hr]
  ring

theorem energy_Htest (h : WidthLaw g w) :
    energy g w Htest = 4*zValue g w + var g (H w) + zValue g w^2 := by
  rw [Htest_eq, energy_test h]
  ring

/-- The hvar input of Observation.bracket_bound, valid also when z is zero. -/
theorem MixedVariance.hvar (hm : MixedVariance g w k) (h : WidthLaw g w) :
    k * var g (H w) ≤ 4*zValue g w + var g (H w) + zValue g w^2 := by
  rw [← energy_Htest h]
  exact hm.scalar h.law isTest_Htest

/-- Section 9 with both uses of the curvature lemma supplied by (8.1). -/
theorem bracket_bound_of_mixedVariance (h : WidthLaw g w) (hk : 11 ≤ k)
    (hz : 0 < zValue g w)
    (hkz : k * zValue g w ≤ 1)
    (hkd : ((k:ℝ)+1)*dValue g w ≤ 1)
    (hcs : (dValue g w-zValue g w)^2 ≤ var g (H w) * dValue g w)
    (hc : dValue g w * (1 + dValue g w / zValue g w) ≤ cross g w)
    (hm : MixedVariance g w k) :
    zValue g w / 100 ≤ bracket g w k :=
  bracket_bound_of_mixedDual h hk hz hkz hkd hcs (hm.hvar h) hc (hm.mixedDual h)

end SharpSlicing.WidthDual

end
