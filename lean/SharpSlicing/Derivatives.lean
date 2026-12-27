-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Tilt
public import SharpSlicing.IntervalMoments
public import SharpSlicing.LogDet
public import SharpSlicing.Spectral

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Tilt

variable {n : ℕ} {f : Density n}

theorem mass_derivative (hf : Law f) :
    HasDerivAt (fun t : ℝ => ∫ x, f x ^ t) (-entropy f) 1 := by
  have h := raw_derivative hf (pg_one f)
  simp only [avg, one_mul] at h
  rw [entropy, neg_neg]
  simpa only [mul_comm] using h

theorem normalized_derivative (hf : Law f) {Y : Vec n → ℝ} (hy : PolynomialGrowth f Y) :
    HasDerivAt (fun t => avg (powerLaw f t) Y)
      (-avg f (fun x => Y x * centered f x)) 1 := by
  have hmass : (∫ x, f x ^ (1:ℝ)) = 1 := by simp [hf.mass]
  have h := (raw_derivative hf hy).div (mass_derivative hf) (hmass.trans_ne one_ne_zero)
  simp only [Real.rpow_one,hf.mass,one_pow,mul_one,div_one] at h
  have he : (fun t => avg (powerLaw f t) Y) =
      (fun t : ℝ => (∫ x, Y x * f x ^ t)/(∫ x, f x ^ t)) := by
    funext t
    simp only [avg,powerLaw,← mul_div_assoc,integral_div]
  rw [he]
  convert h using 1
  have hi := (hy.mul (pg_log hf)).int hf
  have heq (x : Vec n) : -(Y x*centered f x*f x) =
      Y x*Real.log (f x)*f x - (Y x*f x)*(-entropy f) := by
    unfold centered
    ring
  unfold avg
  rw [← integral_neg]
  simp_rw [heq]
  rw [integral_sub hi ((hy.int hf).mul_const _),integral_mul_const]

theorem pg_centered (hf : Law f) : PolynomialGrowth f (centered f) := by
  refine ⟨hf.upper.measurable.log.neg.sub measurable_const, 1+meanV f,
    by linarith [hf.mean_nonneg], 1, ?_⟩
  intro x hx
  rw [hf.centered_eq,abs_le,pow_one]
  have hu := hf.potential_nonneg hx
  have hm := hf.mean_nonneg
  constructor <;> nlinarith

theorem entropy_formula (hf : Law f) {t : ℝ} (ht : 0 < t) :
    entropy (powerLaw f t) = t * (avg (powerLaw f t) (centered f) + entropy f)
      + Real.log (∫ x, f x ^ t) := by
  obtain ⟨hZ,hg⟩ := law_power hf ht
  let Z := ∫ x, f x ^ t
  let g := powerLaw f t
  have he (x : Vec n) : -(g x * Real.log (g x)) =
      t * (centered f x * g x) + (t * entropy f + Real.log Z)*g x := by
    rcases (hf.nonneg x).eq_or_lt with h | h
    · have hz : g x = 0 := by simp [g,powerLaw,← h,Real.zero_rpow ht.ne']
      simp [hz]
    · have hlog : Real.log (g x) = t*Real.log (f x) - Real.log Z := by
        rw [show g x = f x ^ t / Z from rfl, Real.log_div (Real.rpow_pos_of_pos h t).ne'
          hZ.ne',Real.log_rpow h]
      rw [hlog, centered]
      ring
  have hi := ((pg_centered hf).power hf ht).int hg
  change -(∫ x, g x * Real.log (g x)) = _
  rw [← integral_neg]
  simp_rw [he]
  rw [integral_add (hi.const_mul _) (hg.int.const_mul _), integral_const_mul,
    integral_const_mul, show (∫ x, g x) = 1 from hg.mass]
  unfold Z avg
  ring

theorem entropy_derivative (hf : Law f) :
    HasDerivAt (fun t => entropy (powerLaw f t)) (-varV f) 1 := by
  have hm : (∫ x, f x ^ (1:ℝ)) = 1 := by simp [hf.mass]
  have h := ((hasDerivAt_id' (1:ℝ)).mul
    ((normalized_derivative hf (pg_centered hf)).add_const (entropy f))).add
      ((mass_derivative hf).log (hm.trans_ne one_ne_zero))
  simp only [power_one hf, hf.centered_mean, ← pow_two, hf.centered_second, hm, div_one,
    zero_add, one_mul, add_neg_cancel_comm] at h
  have hg : (fun t => entropy (powerLaw f t)) =ᶠ[𝓝 (1:ℝ)]
      (fun t => t*(avg (powerLaw f t) (centered f) + entropy f) + Real.log (∫ x, f x ^ t)) := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with t ht
    exact entropy_formula hf ht
  apply HasDerivAt.congr_of_eventuallyEq _ hg
  exact h

def mixed (f : Density n) : Mat n :=
  Matrix.of fun i j => avg f (fun x => x i*x j * centered f x)

theorem mixed_symm (f : Density n) : (mixed f).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [mixed,Matrix.of_apply,mul_comm]

theorem covariance_derivative (hf : Law f) (i j : Fin n) :
    HasDerivAt (fun t => cov (powerLaw f t) i j) (-(mixed f i j)) 1 :=
  normalized_derivative hf (pg_coord hf i j)

theorem phi_derivative (hf : Law f) (hi : cov f = 1) :
    HasDerivAt (fun t => phi (powerLaw f t)) (2*varV f - (mixed f).trace) 1 := by
  have hd := logdet_hasDerivAt_one (mixed f) (fun t => cov (powerLaw f t))
    (by rw [power_one hf, hi]) (covariance_derivative hf)
  have h := (hd.const_add ((n:ℝ)*Real.log 12)).sub ((entropy_derivative hf).const_mul 2)
  rw [show 2*varV f - (mixed f).trace = -(mixed f).trace - 2*(-varV f) by ring]
  exact h

end Tilt

end SharpSlicing

end
