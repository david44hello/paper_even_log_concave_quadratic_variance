-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SmallGainBounds
public import SharpSlicing.SmallGainMoments

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.SmallGain

variable {n : ℕ} {f : Density n} {t : ℝ}

/-- The centered sublevel moment used in Lemma 10.2. -/
def cross (f : Density n) :=
  avg f (fun x => potential f x * (potential f x - meanV f) ^ 2)

theorem variance_eq (hf : Law f) :
    varV f = avg f (fun x => potential f x ^ 2) - meanV f ^ 2 := by
  have he (x : Vec n) : (potential f x - meanV f) ^ 2 * f x =
      potential f x ^ 2 * f x - 2 * meanV f * (potential f x * f x) +
      meanV f ^ 2 * f x := by ring
  change (∫ x, (potential f x - meanV f) ^ 2 * f x) = _
  simp_rw [he]
  rw [integral_add (by exact (hf.int_potential_pow 2).sub (hf.first_integrable.const_mul _))
    (hf.int.const_mul _), integral_sub (hf.int_potential_pow 2)
    (hf.first_integrable.const_mul _), integral_const_mul, integral_const_mul, hf.mass]
  change _ - 2 * meanV f * meanV f + _ = _
  unfold avg
  ring

theorem cross_eq (hf : Law f) :
    cross f = avg f (fun x => potential f x ^ 3) -
      2 * meanV f * avg f (fun x => potential f x ^ 2) + meanV f ^ 3 := by
  have he (x : Vec n) : potential f x * (potential f x - meanV f) ^ 2 * f x =
      potential f x ^ 3 * f x - 2 * meanV f * (potential f x ^ 2 * f x) +
      meanV f ^ 2 * (potential f x * f x) := by ring
  unfold cross avg
  simp_rw [he]
  rw [integral_add (by exact (hf.int_potential_pow 3).sub ((hf.int_potential_pow 2).const_mul _))
    (hf.first_integrable.const_mul _), integral_sub (hf.int_potential_pow 3)
    ((hf.int_potential_pow 2).const_mul _), integral_const_mul, integral_const_mul]
  change _ + meanV f ^ 2 * meanV f = _
  ring

theorem power_variance_eq (hf : Law f) (ht : t < 1) :
    varV (powerLaw f (1 - t)) = (1 - t)^2 * tiltedVariance f t := by
  rw [variance_eq (law_power hf (sub_pos.mpr ht)).2, power_moment_eq hf ht,
    power_mean_eq hf ht, tiltedVariance]
  ring

theorem power_cross_eq (hf : Law f) (ht : t < 1) :
    cross (powerLaw f (1 - t)) =
      (1 - t)^3 * (tiltedThird f t + tiltedMean f t * tiltedVariance f t) := by
  rw [cross_eq (law_power hf (sub_pos.mpr ht)).2, power_moment_eq hf ht,
    power_moment_eq hf ht, power_mean_eq hf ht, tiltedThird, tiltedVariance]
  ring

private theorem power_centered (hf : Law f) (ht : t < 1) (k : ℕ) :
    avg (powerLaw f (1 - t)) (fun x =>
      (potential (powerLaw f (1 - t)) x - meanV (powerLaw f (1 - t)))^k) =
    (1 - t)^k * avg (powerLaw f (1 - t)) (fun x => (potential f x - tiltedMean f t)^k) := by
  rw [avg, avg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · simp only [powerLaw, ← hx, Real.zero_rpow (sub_pos.mpr ht).ne', zero_div, mul_zero]
  · rw [Tilt.power_potential hf (sub_pos.mpr ht) hx, power_mean_eq hf ht, ← mul_sub,
      mul_pow, mul_assoc]

theorem tiltedMean_eq (hf : Law f) (ht : t < 1) :
    tiltedMean f t = avg (powerLaw f (1 - t)) (potential f) := by
  simpa only [tiltedMean, pow_one] using normalized_eq hf ht 1

theorem tiltedVariance_eq (hf : Law f) (ht : t < 1) :
    tiltedVariance f t = var (powerLaw f (1 - t)) (potential f) := by
  apply mul_left_cancel₀ (pow_pos (sub_pos.mpr ht) 2).ne'
  rw [← power_variance_eq hf ht, var, ← tiltedMean_eq hf ht, ← power_centered hf ht]
  rfl

private theorem cube_eq (hf : Law f) :
    avg f (fun x => (potential f x - meanV f)^3) = cross f - meanV f * varV f := by
  have hi : Integrable (fun x => (potential f x - meanV f)^3 * f x) := by
    refine (hf.int_centered_pow 3).mono' ?_ (ae_of_all _ fun x => ?_)
    · have hm : Measurable (potential f) := measurable_const.sub hf.upper.measurable.log
      exact (((hm.sub measurable_const).pow_const _).mul hf.upper.measurable).aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hf.nonneg x), hf.centered_eq]
  have hj : Integrable (fun x => (potential f x - meanV f)^2 * f x) := by
    simpa only [hf.centered_eq, sq_abs] using hf.int_centered_pow 2
  have he (x : Vec n) : potential f x * (potential f x - meanV f)^2 * f x =
      (potential f x - meanV f)^3 * f x + meanV f * ((potential f x - meanV f)^2 * f x) := by
    ring
  rw [eq_sub_iff_add_eq, cross, avg, avg]
  simp_rw [he]
  rw [integral_add hi (hj.const_mul _), integral_const_mul]
  rfl

/-- The third derivative is the centered third moment of the original potential
under the normalized tilt. -/
theorem tiltedThird_eq (hf : Law f) (ht : t < 1) :
    tiltedThird f t = avg (powerLaw f (1 - t)) (fun x => (potential f x - tiltedMean f t)^3) := by
  apply mul_left_cancel₀ (pow_pos (sub_pos.mpr ht) 3).ne'
  rw [← power_centered hf ht, cube_eq (law_power hf (sub_pos.mpr ht)).2,
    power_cross_eq hf ht, power_mean_eq hf ht, power_variance_eq hf ht]
  ring

theorem tiltedMean_nonneg (hf : Law f) (ht : t < 1) : 0 ≤ tiltedMean f t := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ht)
  rw [← power_mean_eq hf ht]
  exact (law_power hf (sub_pos.mpr ht)).2.mean_nonneg

theorem tiltedVariance_nonneg (hf : Law f) (ht : t < 1) : 0 ≤ tiltedVariance f t := by
  apply nonneg_of_mul_nonneg_right _ (pow_pos (sub_pos.mpr ht) 2)
  rw [← power_variance_eq hf ht]
  exact (law_power hf (sub_pos.mpr ht)).2.var_nonneg

theorem tiltedVariance_zero (hf : Law f) : tiltedVariance f 0 = varV f := by
  simpa [power_one hf] using (power_variance_eq hf zero_lt_one).symm

/-- The actual third derivative, using the sublevel estimate only for this one tilt. -/
theorem third_le_of_cross (hf : Law f) (ht : t < 1)
    (h : cross (powerLaw f (1 - t)) ≤ ((n : ℝ) + 2) * varV (powerLaw f (1 - t))) :
    tiltedThird f t ≤ (((n : ℝ) + 2) / (1 - t) - tiltedMean f t) * tiltedVariance f t := by
  rw [power_cross_eq hf ht, power_variance_eq hf ht] at h
  have hpos := sub_pos.mpr ht
  rw [sub_mul, le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hpos]
  apply le_of_mul_le_mul_left _ (pow_pos hpos 2)
  linarith only [h]

theorem differentialData_of_cross (hf : Law f)
    (h : ∀ t ∈ Icc 0 (s₀ n), cross (powerLaw f (1 - t)) ≤
      ((n : ℝ) + 2) * varV (powerLaw f (1 - t))) :
    DifferentialData n (logMGF f) (tiltedMean f) (tiltedVariance f) (meanV f) (varV f) := by
  have lt {t : ℝ} (ht : t ∈ Icc 0 (s₀ n)) := ht.2.trans_lt (s₀_lt_one n)
  exact ⟨logMGF_zero hf, tiltedMean_zero hf, tiltedVariance_zero hf,
    fun _ ht => logMGF_hasDerivAt hf (lt ht),
    fun _ ht => tiltedMean_hasDerivAt hf (lt ht),
    fun _ ht => tiltedMean_nonneg hf (lt ht),
    fun _ ht => tiltedVariance_nonneg hf (lt ht),
    fun t ht => ⟨_, tiltedVariance_hasDerivAt hf (lt ht),
      third_le_of_cross hf (lt ht) (h t ht)⟩⟩

end SharpSlicing.SmallGain

end
