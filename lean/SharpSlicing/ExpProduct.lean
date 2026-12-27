-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

/-!
# The symmetric exponential example in Section 1

The gamma integral gives the moments of a single coordinate. Factoring
integrals over the product then gives the identity covariance and the
variance of the sum of the squared coordinates.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace SharpSlicing.ExpProduct

variable {n : ℕ}

/-- The variance-one symmetric exponential density on the line. -/
def laplace (t : ℝ) : ℝ := Real.exp (-(Real.sqrt 2 * |t|)) / Real.sqrt 2

theorem laplace_pos (t : ℝ) : 0 < laplace t := by
  unfold laplace
  positivity

theorem laplace_even (t : ℝ) : laplace (-t) = laplace t := by
  simp only [laplace, abs_neg]

/-- The absolute moments include the mass at order zero. -/
theorem abs_moment (k : ℕ) :
    (∫ t : ℝ, |t| ^ k * laplace t) = (k.factorial : ℝ) / Real.sqrt 2 ^ k := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < (k : ℝ) + 1 by positivity) hs
  rw [Real.Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [← Nat.cast_add_one, Real.rpow_natCast] at h
  simp only [laplace, ← mul_div_assoc]
  rw [integral_div, integral_comp_abs
    (f := fun t : ℝ => t ^ k * Real.exp (-(Real.sqrt 2 * t))), h, div_pow, one_pow, pow_succ]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem laplace_mass : (∫ t, laplace t) = 1 := by
  simpa using abs_moment 0

theorem integrable_moment (k : ℕ) : Integrable (fun t : ℝ => t ^ k * laplace t) := by
  rw [← integrable_norm_iff (by unfold laplace; fun_prop)]
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (laplace_pos _)]
  apply Integrable.of_integral_ne_zero
  rw [abs_moment]
  have hk := Nat.factorial_pos k
  positivity

/-- The scalar probability measure whose products are used below. -/
def laplaceMeasure : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (laplace t))

theorem laplaceMeasure_apply (s : Set ℝ) :
    laplaceMeasure s = ENNReal.ofReal (∫ t in s, laplace t) := by
  have hi : Integrable laplace := Integrable.of_integral_ne_zero (laplace_mass.trans_ne one_ne_zero)
  rw [laplaceMeasure, withDensity_apply', ofReal_integral_eq_lintegral_ofReal hi.restrict
    (ae_of_all _ fun t => (laplace_pos t).le)]

instance : IsProbabilityMeasure laplaceMeasure where
  measure_univ := by rw [laplaceMeasure_apply, setIntegral_univ, laplace_mass, ENNReal.ofReal_one]

theorem integral_laplaceMeasure (g : ℝ → ℝ) :
    (∫ t, g t ∂laplaceMeasure) = ∫ t, g t * laplace t := by
  have hm : Measurable laplace := by unfold laplace; fun_prop
  rw [laplaceMeasure, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (laplace_pos _).le, smul_eq_mul, mul_comm]

theorem first_moment : (∫ t : ℝ, t * laplace t) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => t * laplace t) volume
  simp only [laplace_even, neg_mul, integral_neg] at h
  linarith

theorem second_moment : (∫ t : ℝ, t ^ 2 * laplace t) = 1 := by
  simpa [sq_abs, Real.sq_sqrt, Nat.factorial] using abs_moment 2

theorem fourth_moment : (∫ t : ℝ, t ^ 4 * laplace t) = 6 := by
  have h := abs_moment 4
  simp only [show 4 = 2 * 2 from rfl, pow_mul, sq_abs,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  norm_num [Nat.factorial] at h
  simpa only [← pow_mul] using h

theorem laplace_variance :
    ProbabilityTheory.variance (fun t : ℝ => t) laplaceMeasure = 1 := by
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop)]
  simp only [integral_laplaceMeasure, first_moment, sub_zero, second_moment]

/-- Density of the independent product on the coordinate space of the paper. -/
def density (n : ℕ) : Density n := fun x => ∏ i, laplace (x i)

theorem density_pos (x : Vec n) : 0 < density n x :=
  Finset.prod_pos fun _ _ => laplace_pos _

theorem density_mass (n : ℕ) : (∫ x, density n x) = 1 := by
  unfold density
  rw [integral_fintype_prod_volume_eq_pow laplace, laplace_mass, one_pow]

theorem log_density (x : Vec n) :
    Real.log (density n x) = ∑ i, (-(Real.sqrt 2 * |x i|) - Real.log (Real.sqrt 2)) := by
  rw [density, Real.log_prod (fun _ _ => (laplace_pos _).ne')]
  simp only [laplace, Real.log_div (Real.exp_pos _).ne' (by positivity : Real.sqrt 2 ≠ 0),
    Real.log_exp]

theorem density_law (n : ℕ) : Law (density n) := by
  refine ⟨fun x => (density_pos x).le, ?_, ?_, ?_, density_mass n⟩
  · apply Continuous.upperSemicontinuous
    unfold density laplace
    fun_prop
  · intro x
    simp only [density, Pi.neg_apply, laplace_even]
  · have hset : {x | 0 < density n x} = univ := Set.eq_univ_of_forall density_pos
    rw [hset]
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [log_density, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have ht := abs_add_le (a * x i) (b * y i)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at ht
    linarith only [mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg 2),
      congrArg (fun r => r * Real.log (Real.sqrt 2)) hab]

/-- The law with this density is exactly the independent product of the
one-dimensional symmetric exponential probabilities. -/
theorem densityMeasure_eq_pi (n : ℕ) :
    densityMeasure (density n) = Measure.pi (fun _ : Fin n => laplaceMeasure) := by
  symm
  apply Measure.pi_eq
  intro s _
  have hi : Integrable (density n) :=
    Integrable.of_integral_ne_zero ((density_mass n).trans_ne one_ne_zero)
  rw [densityMeasure, withDensity_apply', ← ofReal_integral_eq_lintegral_ofReal hi.restrict
    (ae_of_all _ fun x => (density_pos x).le), volume_pi, Measure.restrict_pi_pi]
  change ENNReal.ofReal (∫ x : Vec n, ∏ i, laplace (x i)
    ∂Measure.pi (fun i => volume.restrict (s i))) = _
  rw [integral_fintype_prod_eq_prod (fun _ => laplace),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg fun t => (laplace_pos t).le)]
  simp only [laplaceMeasure_apply]

/-- Factorization of expectations for products of coordinate functions. -/
theorem avg_prod (g : Fin n → ℝ → ℝ) :
    avg (density n) (fun x => ∏ i, g i (x i)) = ∏ i, ∫ t, g i t * laplace t := by
  simp only [avg, density, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun i t => g i t * laplace t)

theorem avg_coord (i : Fin n) (g : ℝ → ℝ) :
    avg (density n) (fun x => g (x i)) = ∫ t, g t * laplace t := by
  let u := fun (k : Fin n) (t : ℝ) => if k = i then g t else 1
  have he (x : Vec n) : g (x i) = ∏ k, u k (x k) := by simp [u]
  simp_rw [he, avg_prod]
  rw [Finset.prod_eq_single i]
  · simp [u]
  · intro k _ hk
    simp [u, hk, laplace_mass]
  · simp

theorem avg_coord_pair {i j : Fin n} (hij : i ≠ j) (g : ℝ → ℝ) :
    avg (density n) (fun x => g (x i) * g (x j)) = (∫ t, g t * laplace t) ^ 2 := by
  let u := fun (k : Fin n) (t : ℝ) =>
    (if k = i then g t else 1) * (if k = j then g t else 1)
  have he (x : Vec n) : g (x i) * g (x j) = ∏ k, u k (x k) := by
    unfold u
    rw [Finset.prod_mul_distrib]
    simp
  let m := ∫ t, g t * laplace t
  have hm (k : Fin n) : (∫ t, u k t * laplace t) =
      (if k = i then m else 1) * (if k = j then m else 1) := by
    by_cases hi : k = i
    · subst k
      simp [u, m, hij]
    by_cases hj : k = j
    · subst k
      simp [u, m, hij.symm]
    simp [u, hi, hj, laplace_mass]
  simp_rw [he, avg_prod, hm]
  rw [Finset.prod_mul_distrib]
  simp [m, sq]

theorem density_cov (n : ℕ) : cov (density n) = 1 := by
  ext i j
  rw [cov, Matrix.of_apply]
  by_cases hij : i = j
  · subst j
    simp_rw [← sq]
    rw [avg_coord i (fun t => t ^ 2), second_moment, Matrix.one_apply_eq]
  · rw [avg_coord_pair hij (fun t => t), first_moment, Matrix.one_apply_ne hij]
    norm_num

/-- The diagonal terms contribute six and the off-diagonal terms one. -/
theorem avg_sq_mul_sq (i j : Fin n) :
    avg (density n) (fun x => x i ^ 2 * x j ^ 2) =
      1 + (if j = i then 5 else 0) := by
  by_cases hij : i = j
  · subst j
    simp_rw [show ∀ t : ℝ, t ^ 2 * t ^ 2 = t ^ 4 by intro t; ring]
    rw [avg_coord i (fun t => t ^ 4), fourth_moment]
    norm_num
  · rw [avg_coord_pair hij (fun t => t ^ 2), second_moment]
    norm_num [Ne.symm hij]

-- A nonzero Bochner integral certifies integrability. This applies to every
-- summand in both raw moments, before we subtract the square of the mean.
private theorem avg_sum (g : Fin n → Vec n → ℝ)
    (h : ∀ i, avg (density n) (g i) ≠ 0) :
    avg (density n) (fun x => ∑ i, g i x) = ∑ i, avg (density n) (g i) := by
  simp only [avg, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => Integrable.of_integral_ne_zero (h i)

theorem quad_one (x : Vec n) : quad 1 x = ∑ i, x i ^ 2 := by
  simp [quad, Matrix.one_apply, sq]

theorem avg_quad_one (n : ℕ) : avg (density n) (quad 1) = n := by
  have h (i : Fin n) : avg (density n) (fun x => x i ^ 2) = 1 :=
    (avg_coord i (fun t => t ^ 2)).trans second_moment
  rw [show quad (1 : Mat n) = (fun x => ∑ i, x i ^ 2) from funext quad_one,
    avg_sum (fun i x => x i ^ 2) (fun i => (h i).trans_ne one_ne_zero)]
  simp [h]

theorem avg_quad_one_sq (n : ℕ) :
    avg (density n) (fun x => quad 1 x ^ 2) = (n : ℝ) * (n + 5) := by
  have hrow (i : Fin n) :
      avg (density n) (fun x => ∑ j, x i ^ 2 * x j ^ 2) = (n : ℝ) + 5 := by
    rw [avg_sum (fun j x => x i ^ 2 * x j ^ 2)]
    · simp [avg_sq_mul_sq, Finset.sum_add_distrib]
    · intro j
      rw [avg_sq_mul_sq]
      split <;> norm_num
  have hq (x : Vec n) : quad 1 x ^ 2 = ∑ i, ∑ j, x i ^ 2 * x j ^ 2 := by
    rw [sq, quad_one, Finset.sum_mul_sum]
  simp_rw [hq]
  rw [avg_sum (fun i x => ∑ j, x i ^ 2 * x j ^ 2)]
  · simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro i
    rw [hrow]
    positivity

/-- The variance attains five times the dimension for the identity matrix. -/
theorem density_var (n : ℕ) : var (density n) (quad 1) = 5 * n := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [var, avg, quad]
  have hm := avg_quad_one n
  have hs := avg_quad_one_sq n
  unfold avg at hm hs
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne (by positivity))
  have hi₂ := Integrable.of_integral_ne_zero (hs.trans_ne (by positivity))
  have hf := Integrable.of_integral_ne_zero ((density_mass n).trans_ne one_ne_zero)
  have hex (x : Vec n) : (quad 1 x - n) ^ 2 * density n x =
      (quad 1 x ^ 2 * density n x - (2 * n) * (quad 1 x * density n x)) +
        (n : ℝ) ^ 2 * density n x := by ring
  simp only [var, avg, hm, hex]
  rw [integral_add (hi₂.sub' (hi.const_mul (2 * (n : ℝ)))) (hf.const_mul _),
    integral_sub hi₂ (hi.const_mul _), integral_const_mul, integral_const_mul,
    hm, hs, density_mass]
  ring

/-- The explicit product example in Section 1. -/
theorem symmetric_exponential_product (n : ℕ) :
    Law (density n) ∧ cov (density n) = 1 ∧ var (density n) (quad 1) = 5 * n :=
  ⟨density_law n, density_cov n, density_var n⟩

/-- Even the trace inequality alone needs a coefficient of at least five
in each positive dimension. -/
theorem five_le_of_trace_bound (hn : 1 ≤ n) {C : ℝ}
    (h : ∀ f : Density n, Law f → cov f = 1 → var f (quad 1) ≤ C * n) : 5 ≤ C := by
  have h' := h (density n) (density_law n) (density_cov n)
  rw [density_var] at h'
  exact le_of_mul_le_mul_right h' (by positivity)

/-- Every coefficient valid for all symmetric matrices in a fixed positive
dimension is at least five. -/
theorem five_le_of_variance_bound (hn : 1 ≤ n) {C : ℝ}
    (h : ∀ f : Density n, Law f → cov f = 1 →
      ∀ M : Mat n, M.IsSymm → var f (quad M) ≤ C * (M * M).trace) : 5 ≤ C := by
  apply five_le_of_trace_bound hn
  intro f hf hc
  simpa only [one_mul, Matrix.trace_one, Fintype.card_fin] using
    h f hf hc 1 Matrix.isSymm_one

/-- The special case of the paper's bound for the identity matrix. -/
theorem trace_bound (h : VarianceBound) {f : Density n}
    (hf : Law f) (hc : cov f = 1) :
    var f (quad 1) ≤ (549 / 100) * n := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [var, avg, quad]
  simpa only [one_mul, Matrix.trace_one, Fintype.card_fin] using
    h hn f hf hc 1 Matrix.isSymm_one

end SharpSlicing.ExpProduct

end
