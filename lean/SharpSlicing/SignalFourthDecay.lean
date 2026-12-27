-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SignalFourthShape

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

open Set

/-- One radius works for small and large variance. Half this radius is at
least sixteen and is at least sixteen standard deviations. -/
def tailRadius (v : ℝ) := 32 * Real.sqrt (1 + v)

theorem tailRadius_sq {v : ℝ} (hv : 0 ≤ v) : tailRadius v ^ 2 = 1024 * (1+v) := by
  rw [tailRadius, mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem tailRadius_le {v : ℝ} (hv : 0 ≤ v) : 32 ≤ tailRadius v := by
  have h := Real.sqrt_le_sqrt (show 1 ≤ 1+v by linarith)
  rw [Real.sqrt_one] at h
  unfold tailRadius
  linarith

section Decay

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m v R : ℝ}

theorem far_prob (hv : HasMean μ (fun u => (u-m)^2) v)
    (hR : 0 < R) (hscale : 1024*v ≤ R^2)
    {S : Set ℝ} (hS : MeasurableSet S) (hfar : ∀ u ∈ S, R/2 ≤ |u-m|) :
    μ.real S ≤ 1/256 := by
  have h : μ.real S * (R/2)^2 ≤ v := by
    calc
      _ = ∫ _ in S, (R/2)^2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ u in S, (u-m)^2 ∂μ := by
        refine setIntegral_mono_on (integrable_const _).integrableOn hv.int.integrableOn hS
          (fun u hu => ?_)
        simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) (hfar u hu) 2
      _ ≤ ∫ u, (u-m)^2 ∂μ := setIntegral_le_integral hv.int (ae_of_all _ fun _ => sq_nonneg _)
      _ = _ := hv.eq
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (R/2)^2)
  linarith only [h,hscale]

theorem exp_half_small (hR : 32 ≤ R) : Real.exp (-(R/2)) ≤ 1/128 := by
  have h : 128 ≤ Real.exp (R/2) := by
    have hr : 16 ≤ R/2 := by linarith
    have h₁ := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ R/2)
    linarith only [hr, h₁, pow_le_pow_left₀ (by norm_num) hr 2]
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

theorem survival_right_small (hv : HasMean μ (fun u => (u-m)^2) v)
    (hR : 32 ≤ R) (hscale : 1024*v ≤ R^2) :
    survival (expDensity μ) (m+R) ≤ 1/64 := by
  have hpos : 0 < R := by linarith
  have h₁ := far_prob hv hpos hscale (S := Ioi (m+R)) measurableSet_Ioi
    (fun u hu => le_trans (by linarith only [show m+R < u from hu, hpos]) (le_abs_self (u-m)))
  have h₂ := far_prob hv hpos hscale (S := Ioi (m+R-R/2)) measurableSet_Ioi
    (fun u hu => le_trans (by linarith only [show m+R-R/2 < u from hu]) (le_abs_self (u-m)))
  rw [exp_survival]
  linarith only [h₁, h₂, expDensity_cut μ (m+R) (R/2), exp_half_small hR]

theorem survival_left_large (hv : HasMean μ (fun u => (u-m)^2) v)
    (hR : 0 < R) (hscale : 1024*v ≤ R^2) :
    1/2 ≤ survival (expDensity μ) (m-R) := by
  have h := far_prob hv hR hscale (S := Iic (m-R)) measurableSet_Iic
    (fun u hu => le_trans (by linarith only [show u ≤ m-R from hu, hR]) (neg_le_abs (u-m)))
  rw [exp_survival, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  linarith only [h, expDensity_nonneg μ (m-R)]

theorem upper_tail_step (hc : LogShape (expDensity μ))
    (hv : HasMean μ (fun u => (u-m)^2) v) (hR : 32 ≤ R) (hscale : 1024*v ≤ R^2)
    {t : ℝ} (ht : R ≤ t) :
    32 * μ.real (Ioi (m+(t+2*R))) ≤ μ.real (Ioi (m+t)) := by
  have hi := expDensity_int μ
  have hp := expDensity_nonneg μ
  have hS := hc.survival_shape hp hi
  have hn (s : ℝ) : 0 ≤ survival (expDensity μ) s :=
    integral_nonneg (fun _ => hp _)
  rw [← add_assoc]
  apply upper_step_of_hazard hc hp hi (exp_survival μ) (by linarith)
  apply hS.step hn (s := m-R) (by linarith) (by linarith)
    (survival_left_large hv (by linarith) hscale)
  rw [show m-R+2*R = m+R by ring]
  exact survival_right_small hv hR hscale

theorem lower_tail_step (hc : LogShape (fun s => μ.real (Iio s)))
    (hv : HasMean μ (fun u => (u-m)^2) v) (hR : 32 ≤ R) (hscale : 1024*v ≤ R^2)
    {t : ℝ} (ht : R ≤ t) :
    32 * μ.real (Iio (m-(t+2*R))) ≤ μ.real (Iio (m-t)) := by
  have hp : 0 < R := by linarith
  have h₁ := far_prob hv hp hscale (S := Ici (m+R)) measurableSet_Ici
    (fun u hu => le_trans (by linarith only [show m+R ≤ u from hu, hp]) (le_abs_self (u-m)))
  have h₂ := far_prob hv hp hscale (S := Iio (m-R)) measurableSet_Iio
    (fun u hu => le_trans (by linarith only [show u < m-R from hu, hp]) (neg_le_abs (u-m)))
  have hL : LogShape (fun x => μ.real (Iio (m-x))) := by
    apply hc.comp (fun x => m-x)
    intro x y a b hab
    simp only [smul_eq_mul]
    linear_combination -m * hab
  refine hL.step (fun _ => measureReal_nonneg) (s := -R) (by linarith) (by linarith) ?_ ?_
  · rw [sub_neg_eq_add, ← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
    linarith only [h₁]
  · rw [show -R + 2*R = R by ring]
    linarith only [h₂]

theorem abs_tail_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {u | t < |u-m|} = μ.real (Iio (m-t)) + μ.real (Ioi (m+t)) := by
  have he : {u | t < |u-m|} = Iio (m-t) ∪ Ioi (m+t) := by
    ext u
    simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Iio, mem_Ioi]
    constructor <;> rintro (h | h) <;> first | left; linarith | right; linarith
  rw [he, measureReal_union _ measurableSet_Ioi]
  exact Set.disjoint_left.mpr fun x hx hy => by
    linarith only [show x < m-t from hx, show m+t < x from hy, ht]

/-- Doubling the radius contracts the two-sided tail once it is past 2R. -/
theorem double_tail (hU : LogShape (fun s => μ.real (Iio s)))
    (hT : LogShape (expDensity μ)) (hv : HasMean μ (fun u => (u-m)^2) v)
    (hR : 32 ≤ R) (hscale : 1024*v ≤ R^2) {t : ℝ} (ht : 2*R ≤ t) :
    32 * μ.real {u | 2*t < |u-m|} ≤ μ.real {u | t < |u-m|} := by
  have ht' : R ≤ t := by linarith
  have hs : {u | 2*t < |u-m|} ⊆ {u | t+2*R < |u-m|} :=
    fun _ hu => lt_of_le_of_lt (show t + 2*R ≤ 2*t by linarith only [ht]) hu
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hs) (by norm_num : (0:ℝ) ≤ 32)).trans ?_
  rw [abs_tail_eq μ m (by linarith : 0 ≤ t+2*R), abs_tail_eq μ m (by linarith : 0 ≤ t), mul_add]
  exact add_le_add (lower_tail_step hU hv hR hscale ht') (upper_tail_step hT hv hR hscale ht')

end Decay

end SharpSlicing.Signal

end
