-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Tilt

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.SmallGain

variable {n : ℕ} {f : Density n} {t : ℝ}

/-- Unnormalized tilted moments of the original potential. -/
def moment (f : Density n) (k : ℕ) (t : ℝ) : ℝ :=
  avg f (fun x => potential f x ^ k * Real.exp (t * potential f x))

def logMGF (f : Density n) (t : ℝ) : ℝ :=
  Real.log (avg f (fun x => Real.exp (t * potential f x)))

theorem logMGF_eq (f : Density n) (t : ℝ) : logMGF f t = Real.log (moment f 0 t) := by
  simp only [logMGF, moment, pow_zero, one_mul]

private theorem exp_mul_density (hf : Law f) (ht : t < 1) (x : Vec n) :
    Real.exp (t * potential f x) * f x =
      Real.exp (t * Real.log (f 0)) * f x ^ (1 - t) := by
  rcases (hf.nonneg x).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (sub_pos.mpr ht).ne', mul_zero, mul_zero]
  rw [Real.rpow_def_of_pos h, ← Real.exp_add, potential]
  conv_lhs => rhs; rw [← Real.exp_log h]
  rw [← Real.exp_add]
  congr 1
  ring

theorem mass_eq (hf : Law f) (ht : t < 1) :
    moment f 0 t = Real.exp (t * Real.log (f 0)) * (∫ x, f x ^ (1 - t)) := by
  simp only [moment, avg, pow_zero, one_mul, exp_mul_density hf ht, integral_const_mul]

theorem mass_pos (hf : Law f) (ht : t < 1) : 0 < moment f 0 t := by
  rw [mass_eq hf ht]
  exact mul_pos (Real.exp_pos _) (law_power hf (sub_pos.mpr ht)).1

theorem exp_integrable (hf : Law f) (ht : t < 1) :
    Integrable (fun x => Real.exp (t * potential f x) * f x) := by
  simp_rw [exp_mul_density hf ht]
  exact (Integrable.of_integral_ne_zero (law_power hf (sub_pos.mpr ht)).1.ne').const_mul _

/-- Differentiation of actual integrals on the whole open half-line. No regularity of
the potential is needed off the support of the law. -/
theorem moment_hasDerivAt (hf : Law f) (ht : t < 1) (k : ℕ) :
    HasDerivAt (moment f k) (moment f (k+1) t) t := by
  let μ := (volume : Measure (Vec n)).withDensity (fun x => ENNReal.ofReal (f x))
  have hM := hf.upper.measurable.ennreal_ofReal
  have htop : ∀ᵐ x ∂volume, ENNReal.ofReal (f x) < ⊤ := by simp
  have hdom : Iio (1 : ℝ) ⊆ ProbabilityTheory.integrableExpSet (potential f) μ := by
    intro s hs
    apply (integrable_withDensity_iff hM htop).mpr
    simp only [ENNReal.toReal_ofReal (hf.nonneg _)]
    exact exp_integrable hf hs
  have hi := interior_maximal hdom isOpen_Iio (show t ∈ Iio (1 : ℝ) from ht)
  have he (j : ℕ) (s : ℝ) :
      (∫ x, potential f x ^ j * Real.exp (s * potential f x) ∂μ) = moment f j s := by
    rw [integral_withDensity_eq_integral_toReal_smul hM htop]
    simp only [moment, avg, ENNReal.toReal_ofReal (hf.nonneg _), smul_eq_mul,
      mul_comm (f _)]
  have hd := ProbabilityTheory.hasDerivAt_integral_pow_mul_exp_real hi k
  simp_rw [he] at hd
  exact hd

def normalized (f : Density n) (k : ℕ) (t : ℝ) := moment f k t / moment f 0 t

def tiltedMean (f : Density n) := normalized f 1

def tiltedVariance (f : Density n) (t : ℝ) :=
  normalized f 2 t - tiltedMean f t ^ 2

def tiltedThird (f : Density n) (t : ℝ) :=
  normalized f 3 t - 3 * tiltedMean f t * normalized f 2 t + 2 * tiltedMean f t ^ 3

theorem normalized_hasDerivAt (hf : Law f) (ht : t < 1) (k : ℕ) :
    HasDerivAt (normalized f k)
      (normalized f (k+1) t - normalized f k t * tiltedMean f t) t := by
  have hd := (moment_hasDerivAt hf ht k).div (moment_hasDerivAt hf ht 0) (mass_pos hf ht).ne'
  convert hd using 1
  · rfl
  unfold tiltedMean normalized
  field_simp [(mass_pos hf ht).ne']

theorem logMGF_hasDerivAt (hf : Law f) (ht : t < 1) :
    HasDerivAt (logMGF f) (tiltedMean f t) t := by
  rw [show logMGF f = (fun s => Real.log (moment f 0 s)) from funext (logMGF_eq f)]
  exact (moment_hasDerivAt hf ht 0).log (mass_pos hf ht).ne'

theorem tiltedMean_hasDerivAt (hf : Law f) (ht : t < 1) :
    HasDerivAt (tiltedMean f) (tiltedVariance f t) t := by
  simpa only [tiltedVariance, tiltedMean, sq] using normalized_hasDerivAt hf ht 1

theorem tiltedVariance_hasDerivAt (hf : Law f) (ht : t < 1) :
    HasDerivAt (tiltedVariance f) (tiltedThird f t) t := by
  have hd := (normalized_hasDerivAt hf ht 2).sub ((tiltedMean_hasDerivAt hf ht).pow 2)
  convert hd using 1
  · rfl
  unfold tiltedThird tiltedVariance
  norm_num
  ring

/-- Normalizing the exponential tilt gives precisely the project's power law. -/
theorem normalized_eq (hf : Law f) (ht : t < 1) (k : ℕ) :
    normalized f k t = avg (powerLaw f (1 - t)) (fun x => potential f x ^ k) := by
  rw [normalized, mass_eq hf ht, moment, avg, avg, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_assoc, exp_mul_density hf ht, powerLaw]
  have hz := (law_power hf (sub_pos.mpr ht)).1
  field_simp

theorem power_moment_eq (hf : Law f) (ht : t < 1) (k : ℕ) :
    avg (powerLaw f (1 - t)) (fun x => potential (powerLaw f (1 - t)) x ^ k) =
      (1 - t) ^ k * normalized f k t := by
  rw [normalized_eq hf ht, avg, avg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · simp only [powerLaw, ← hx, Real.zero_rpow (sub_pos.mpr ht).ne', zero_div, mul_zero]
  · rw [Tilt.power_potential hf (sub_pos.mpr ht) hx, mul_pow, mul_assoc]

theorem power_mean_eq (hf : Law f) (ht : t < 1) :
    meanV (powerLaw f (1 - t)) = (1 - t) * tiltedMean f t := by
  simpa only [meanV, tiltedMean, pow_one] using power_moment_eq hf ht 1

theorem logMGF_zero (hf : Law f) : logMGF f 0 = 0 := by
  simp [logMGF, avg, hf.mass]

theorem tiltedMean_zero (hf : Law f) : tiltedMean f 0 = meanV f := by
  simp [tiltedMean, normalized, moment, meanV, avg, hf.mass]

end SharpSlicing.SmallGain

end
