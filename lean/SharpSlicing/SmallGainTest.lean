-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SmallGainMeasure
public import SharpSlicing.SmallGainCentered

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.SmallGain

open scoped ENNReal

variable {n : ℕ} {f : Density n} {r : ℝ}

private def weight (f : Density n) (k : ℕ) (s : ℝ) := s ^ k * (Real.exp (-s) * f 0)

private theorem weight_val (hf : Law f) (r : ℝ) (k : ℕ) {x : Vec n} (hx : 0 < f x) :
    weight f k (r * potential f x) =
      r^k * (potential f x ^ k * Real.exp ((1-r) * potential f x) * f x) := by
  have he : Real.exp (-(r * potential f x)) * f 0 =
      Real.exp ((1-r) * potential f x) * f x := by
    conv_lhs => rhs; rw [← Real.exp_log hf.pos_zero]
    conv_rhs => rhs; rw [← Real.exp_log hx]
    rw [← Real.exp_add, ← Real.exp_add, potential]
    congr 1
    ring
  rw [weight, he, mul_pow]
  ring

private theorem weight_integrable (hf : Law f) (k : ℕ) :
    Integrable (weight f k) (levelMeasure f 1) := by
  rw [levelMeasure, integrable_map_measure
    (by unfold weight; fun_prop) (measurable_scaled_potential hf 1).aemeasurable]
  refine (hf.int_potential_pow k).integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const hf.upper.measurable)]
    with x hx
  rw [Function.comp_apply, weight_val hf 1 k (show 0 < f x from hx)]
  simp

/-- The k-th moment test after scaling the height by r and multiplying by r^n. -/
def scaledMoment (f : Density n) (k : ℕ) (r : ℝ) :=
  r ^ (n + k) * moment f k (1 - r)

private theorem weight_integral (hf : Law f) (hr : 0 < r) (k : ℕ) :
    (∫ s, weight f k s ∂(ENNReal.ofReal (r^n) • levelMeasure f r)) =
      scaledMoment f k r := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hr.le _), smul_eq_mul,
    levelMeasure, integral_map (measurable_scaled_potential hf r).aemeasurable
      (by unfold weight; fun_prop), scaledMoment, pow_add, mul_assoc]
  congr 1
  rw [moment, avg, ← integral_const_mul]
  refine (setIntegral_congr_fun (measurableSet_lt measurable_const hf.upper.measurable)
    (fun _ hx => weight_val hf r k hx)).trans ?_
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz := le_antisymm (not_lt.mp (show ¬ 0 < f x from hx)) (hf.nonneg x)
  simp [hz]

private def test (f : Density n) (b s : ℝ) :=
  weight f 2 s - 2 * b * weight f 1 s + b ^ 2 * weight f 0 s

private theorem test_nonneg (hf : Law f) (b s : ℝ) : 0 ≤ test f b s := by
  have he : test f b s = (s-b)^2 * (Real.exp (-s) * f 0) := by unfold test weight; ring
  rw [he]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le hf.pos_zero.le)

private theorem test_int {μ : Measure ℝ} (b : ℝ)
    (h : ∀ k, Integrable (weight f k) μ) : Integrable (test f b) μ :=
  ((h 2).sub ((h 1).const_mul (2*b))).add ((h 0).const_mul (b^2))

def scaledTest (f : Density n) (b r : ℝ) :=
  scaledMoment f 2 r - 2 * b * scaledMoment f 1 r + b ^ 2 * scaledMoment f 0 r

private theorem test_integral (hn : 1 ≤ n) (hf : Law f) (b : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    (∫ s, test f b s ∂(ENNReal.ofReal (r^n) • levelMeasure f r)) = scaledTest f b r := by
  have h (k : ℕ) := (weight_integrable hf k).mono_measure (levelMeasure_le hn hf hr hr1)
  unfold test scaledTest
  rw [integral_add (by exact (h 2).sub ((h 1).const_mul _)) ((h 0).const_mul _),
    integral_sub (h 2) ((h 1).const_mul _), integral_const_mul, integral_const_mul,
    weight_integral hf hr, weight_integral hf hr, weight_integral hf hr]

/-- Compare the test at two scales before differentiating. -/
theorem scaledTest_le (hn : 1 ≤ n) (hf : Law f) (b : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    scaledTest f b r ≤ scaledTest f b 1 := by
  rw [← test_integral hn hf b hr hr1, ← test_integral hn hf b zero_lt_one le_rfl,
    one_pow, ENNReal.ofReal_one, one_smul]
  exact integral_mono_measure (levelMeasure_le hn hf hr hr1)
    (ae_of_all _ (test_nonneg hf b)) (test_int b (weight_integrable hf))

theorem scaledMoment_hasDerivAt (hf : Law f) (k : ℕ) :
    HasDerivAt (scaledMoment f k)
      (((n : ℝ) + k) * moment f k 0 - moment f (k+1) 0) 1 := by
  have hi := hasDerivAt_id' (1:ℝ)
  have hd := (moment_hasDerivAt hf (show (1:ℝ)-1 < 1 by norm_num) k).comp 1 (hi.const_sub 1)
  convert (hi.pow (n+k)).mul hd using 1
  · rfl
  simp
  ring

/-- Differentiating a nonnegative test at scale one yields the sublevel moment inequality.
This argument does not require a density for the law of the potential. -/
theorem test_derivative_nonneg (hn : 1 ≤ n) (hf : Law f) (b : ℝ) :
    0 ≤ (((n : ℝ) + 2) * moment f 2 0 - moment f 3 0) -
        2 * b * (((n : ℝ) + 1) * moment f 1 0 - moment f 2 0) +
        b ^ 2 * ((n : ℝ) * moment f 0 0 - moment f 1 0) := by
  have hd := ((scaledMoment_hasDerivAt hf 2).sub ((scaledMoment_hasDerivAt hf 1).const_mul
    (2*b))).add ((scaledMoment_hasDerivAt hf 0).const_mul (b^2))
  norm_num only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero,
    show 2+1 = (3:ℕ) by rfl, show 1+1 = (2:ℕ) by rfl, zero_add] at hd
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with r hrl hr
  have hr1 : r ≤ 1 := (show r < 1 from hrl).le
  rw [slope_comm, slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (scaledTest_le hn hf b hr hr1)) (sub_nonneg.mpr hr1)

theorem moment_zero (f : Density n) (k : ℕ) :
    moment f k 0 = avg f (fun x => potential f x ^ k) := by simp [moment]

/-- The centered estimate applied to each normalized power law in Lemma 10.2. -/
theorem cross_le (hn : 1 ≤ n) (hf : Law f) : cross f ≤ ((n : ℝ) + 2) * varV f := by
  have hh := test_derivative_nonneg hn hf (meanV f)
  have h0 : moment f 0 0 = 1 := by simp [moment, avg, hf.mass]
  have h1 : moment f 1 0 = meanV f := by simp [moment_zero, meanV]
  rw [h0, h1, moment_zero, moment_zero] at hh
  rw [cross_eq hf, variance_eq hf]
  linarith only [hh]

end SharpSlicing.SmallGain

end
