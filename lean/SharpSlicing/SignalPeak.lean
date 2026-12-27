-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SignalEntropy

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

open Set

/-- A lower bound along a segment gives a bound on its length times the
smaller endpoint density. -/
theorem segment_mass_bound {p : ℝ → ℝ} (hp : ∀ x, 0 ≤ p x) (hm : (∫ x, p x) = 1)
    (hc : ConcaveOn ℝ {x | 0 < p x} (fun x => Real.log (p x)))
    {b y : ℝ} (hb : 0 < p b) (hy : 0 < p y) :
    |y-b| * min (p b) (p y) ≤ 1 := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hle (z : ℝ) (hz : z ∈ uIcc b y) : min (p b) (p y) ≤ p z := by
    rw [← segment_eq_uIcc] at hz
    have hpos : 0 < p z := hc.1.segment_subset hb hy hz
    apply (Real.log_le_log_iff (lt_min hb hy) hpos).mp
    exact le_trans (le_min (Real.log_le_log (lt_min hb hy) (min_le_left _ _))
      (Real.log_le_log (lt_min hb hy) (min_le_right _ _))) (hc.ge_on_segment hb hy hz)
  have hs : volume.real (uIcc b y) = |y-b| := by
    rcases le_total b y with h | h
    · rw [uIcc_of_le h, Real.volume_real_Icc_of_le h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [uIcc_of_ge h, Real.volume_real_Icc_of_le h, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h)]
  calc
    _ = ∫ _ in uIcc b y, min (p b) (p y) := by
      rw [setIntegral_const, hs, smul_eq_mul]
    _ ≤ ∫ z in uIcc b y, p z :=
      setIntegral_mono_on (integrableOn_const isCompact_uIcc.measure_lt_top.ne)
        hi.integrableOn measurableSet_uIcc hle
    _ ≤ ∫ z, p z := setIntegral_le_integral hi (ae_of_all _ hp)
    _ = _ := hm

/-- Interpolation at one third of the segment gives a cubic inequality.
No maximizer of p needs to be chosen. -/
theorem third_density {p : ℝ → ℝ}
    (hc : ConcaveOn ℝ {x | 0 < p x} (fun x => Real.log (p x)))
    {b x : ℝ} (hb : 0 < p b) (hx : 0 < p x) :
    0 < p ((x + 2*b)/3) ∧ p b ^ 2 * p x ≤ p ((x + 2*b)/3) ^ 3 := by
  have he : (x + 2*b)/3 = (2/3:ℝ) • b + (1/3:ℝ) • x := by simp only [smul_eq_mul]; ring
  rw [he]
  have hy : 0 < p ((2/3:ℝ) • b + (1/3:ℝ) • x) :=
    hc.1 hb hx (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hy, (Real.log_le_log_iff (mul_pos (pow_pos hb _) hx) (pow_pos hy _)).mp ?_⟩
  rw [Real.log_mul (pow_pos hb _).ne' hx.ne', Real.log_pow, Real.log_pow]
  have h := @hc.2 b hb x hx (2/3) (1/3) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h ⊢
  push_cast
  linarith only [h]

/-- A pointwise second moment bound using the original density and a dilation. -/
theorem peak_pointwise {p : ℝ → ℝ} (hp : ∀ x, 0 ≤ p x) (hm : (∫ x, p x) = 1)
    (hc : ConcaveOn ℝ {x | 0 < p x} (fun x => Real.log (p x)))
    {b : ℝ} (hb : 0 < p b) (x : ℝ) :
    p b ^ 2 * ((x-b)^2 * p x) ≤ 9 * (p x + p ((x+2*b)/3)) := by
  let y := (x+2*b)/3
  change _ ≤ 9 * (p x + p y)
  rcases (hp x).eq_or_lt with hz | hx
  · rw [← hz, mul_zero, mul_zero, zero_add]
    exact mul_nonneg (by norm_num) (hp y)
  obtain ⟨hy, hcub⟩ := third_density hc hb hx
  have hseg := segment_mass_bound hp hm hc hb hy
  have hdist : |y-b| = |x-b| / 3 := by
    rw [show y-b = (x-b)/3 by unfold y; ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have hlen : |x-b| * min (p b) (p y) ≤ 3 := by
    change |y-b| * min (p b) (p y) ≤ 1 at hseg
    rw [hdist] at hseg
    linarith only [hseg]
  have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (lt_min hb hy).le) hlen 2
  rw [mul_pow, sq_abs, show (3:ℝ)^2 = 9 by norm_num] at hsq
  rcases le_total (p b) (p y) with h | h
  · rw [min_eq_left h] at hsq
    calc
      _ = (x-b)^2 * p b ^ 2 * p x := by ring
      _ ≤ 9 * p x := mul_le_mul_of_nonneg_right hsq hx.le
      _ ≤ _ := by linarith only [hp y]
  · rw [min_eq_right h] at hsq
    calc
      _ = (x-b)^2 * (p b ^ 2 * p x) := by ring
      _ ≤ (x-b)^2 * p y ^ 3 := mul_le_mul_of_nonneg_left hcub (sq_nonneg _)
      _ = (x-b)^2 * p y ^ 2 * p y := by ring
      _ ≤ 9 * p y := mul_le_mul_of_nonneg_right hsq hy.le
      _ ≤ _ := by linarith only [hx]

/-- In particular the variance times the squared density at any point is at most 36. -/
theorem peak_moment {p : ℝ → ℝ} (hp : ∀ x, 0 ≤ p x) (hm : (∫ x, p x) = 1)
    (hc : ConcaveOn ℝ {x | 0 < p x} (fun x => Real.log (p x)))
    {b : ℝ} (hb : 0 < p b) :
    p b ^ 2 * (∫ x, (x-b)^2 * p x) ≤ 36 := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hs : (∫ x, p ((x+2*b)/3)) = 3 := by
    rw [integral_add_right_eq_self (fun x : ℝ => p (x/3)) (2*b),
      Measure.integral_comp_div, hm, smul_eq_mul]
    norm_num
  have hsi := Integrable.of_integral_ne_zero (hs.trans_ne (by norm_num))
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ x, 9 * (p x + p ((x+2*b)/3)) :=
      integral_mono_of_nonneg (ae_of_all _ fun x =>
        mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hp x)))
        ((hi.add hsi).const_mul _) (ae_of_all _ (peak_pointwise hp hm hc hb))
    _ = 36 := by rw [integral_const_mul, integral_add hi hsi, hm, hs]; norm_num

theorem shifted_second {μ : Measure ℝ} [IsProbabilityMeasure μ] {m v : ℝ}
    (hfirst : HasMean μ (fun x => x) m)
    (hvar : HasMean μ (fun x => (x-m)^2) v) (b : ℝ) :
    HasMean μ (fun x => (x-b)^2) (v + (m-b)^2) :=
  ((hvar.add (hfirst.scale (2*(m-b)))).add (HasMean.const μ (b^2 - m^2))).congr
    (by intro x; ring) (by ring)

/-- A normalized real log-concave density bounded by one has finite entropy
and the requisite lower bound when its variance is finite and positive. -/
theorem entropy_lower {p : ℝ → ℝ} (hpm : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (hu : ∀ x, p x ≤ 1) (hm : (∫ x, p x) = 1)
    (hc : ConcaveOn ℝ {x | 0 < p x} (fun x => Real.log (p x)))
    {m v : ℝ} (hv : 0 < v)
    (hfirst : HasMean (weighted volume p) (fun x => x) m)
    (hvar : HasMean (weighted volume p) (fun x => (x-m)^2) v) :
    Real.log v / 2 - Real.log 36 / 2 ≤ entropyR p := by
  have := prob_weighted hpm hp hm
  have hlog := log_mean hpm hp hu hvar.int
  have hbound : ∀ᵐ b ∂weighted volume p, Real.log (p b) ≤
      Real.log 36 / 2 - Real.log v / 2 := by
    filter_upwards [pos_weighted volume hpm] with b hb
    have h := peak_moment hp hm hc hb
    have he := (shifted_second hfirst hvar b).eq
    rw [integral_weighted hpm hp] at he
    rw [he] at h
    have hle : p b ^ 2 * v ≤ 36 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)).trans h
    have hln := Real.log_le_log (mul_pos (pow_pos hb _) hv) hle
    rw [Real.log_mul (pow_pos hb _).ne' hv.ne', Real.log_pow] at hln
    push_cast at hln
    linarith only [hln]
  have hint := integral_mono_ae hlog.int (integrable_const _) hbound
  rw [hlog.eq, integral_const, probReal_univ, one_smul] at hint
  linarith only [hint]

/-- This is the sole shape property of the noisy density used in the entropy argument. -/
def ObservationLogConcave {n : ℕ} (f : Density n) : Prop :=
  ConcaveOn ℝ {a | 0 < observation f 11 1 a} (fun a => Real.log (observation f 11 1 a))

def entropyConstant : ℝ := Real.log 36 / 2 + entropyR (gammaDensity 11)

theorem information_entropy_lower_of_logConcave {n : ℕ} {f : Density n} (hf : Law f)
    (hc : ObservationLogConcave f) :
    Real.log (varV f + 12) / 2 - entropyConstant ≤ information f 11 1 := by
  have := prob_input hf
  have hfirst := output_first hf
  have hvar := output_variance hf
  rw [snd_joint, output_input hf] at hfirst hvar
  have hm := output_meas (input f)
  have hp := output_nonneg (input f)
  have hu := output_le_one (input f)
  rw [output_input hf] at hm hp hu
  have h := entropy_lower hm hp hu (observation_mass_univ hf 11 1) hc
    (by linarith only [hf.var_nonneg] : 0 < varV f + 12) hfirst hvar
  unfold information entropyConstant
  linarith only [h]

end SharpSlicing.Signal

end
