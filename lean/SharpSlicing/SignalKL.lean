-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Hellinger

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

/-- The pointwise difference is twice the square root times its KL integrand. -/
theorem sqrt_sub_one_sq_le_klFun {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x - 1)^2 ≤ klFun x := by
  have h : 0 ≤ 2 * Real.sqrt x * klFun (Real.sqrt x) :=
    mul_nonneg (by positivity) (klFun_nonneg (Real.sqrt_nonneg _))
  rw [klFun, Real.log_sqrt hx] at h
  unfold klFun
  nlinarith only [h, Real.sq_sqrt hx, congrArg (fun t => t * Real.log x) (Real.sq_sqrt hx)]

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Take Q itself as reference measure, so the second density is identically one. -/
theorem hellinger_le_klDiv (h : P ≪ Q) (hi : Integrable (llr P Q) P) :
    Integrable (fun x => (Real.sqrt (P.rnDeriv Q x).toReal - 1)^2) Q ∧
    (∫ x, (Real.sqrt (P.rnDeriv Q x).toReal - 1)^2 ∂Q) ≤ (klDiv P Q).toReal := by
  have hk := (integrable_klFun_rnDeriv_iff h).mpr hi
  have hm := (Measure.measurable_rnDeriv P Q).ennreal_toReal
  have hl (x : Ω) := sqrt_sub_one_sq_le_klFun (x := (P.rnDeriv Q x).toReal)
    ENNReal.toReal_nonneg
  have hh : Integrable (fun x => (Real.sqrt (P.rnDeriv Q x).toReal - 1)^2) Q :=
    hk.mono' ((((Real.continuous_sqrt.measurable.comp hm).sub
      measurable_const).pow_const 2).aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hl x)
  rw [toReal_klDiv_eq_integral_klFun h]
  exact ⟨hh, integral_mono hh hk hl⟩

/-- Cauchy--Schwarz in Hellinger form with all changes of measure made explicit. -/
theorem moment_le_klDiv (h : P ≪ Q) (hi : Integrable (llr P Q) P)
    {g : Ω → ℝ} (hp : Integrable g P) (hq : Integrable g Q)
    (hp₂ : Integrable (fun x => g x ^ 2) P) (hq₂ : Integrable (fun x => g x ^ 2) Q) :
    ((∫ x, g x ∂P) - ∫ x, g x ∂Q)^2 ≤
      (2 * ((∫ x, g x ^ 2 ∂P) + ∫ x, g x ^ 2 ∂Q)) * (klDiv P Q).toReal := by
  obtain ⟨hH, hle⟩ := hellinger_le_klDiv h hi
  have h₁ := (integrable_toReal_rnDeriv_mul_iff h).mpr hp
  have h₂ := (integrable_toReal_rnDeriv_mul_iff h).mpr hp₂
  have hc := hellinger_moment Q (fun x => (P.rnDeriv Q x).toReal) (fun _ => 1) g
    (fun _ => ENNReal.toReal_nonneg) (fun _ => zero_le_one)
    (by simpa only [Real.sqrt_one] using hH)
    (by simp only [add_mul, one_mul]; exact h₂.add hq₂)
    (by simp only [sub_mul, one_mul]; exact h₁.sub hq)
  simp only [sub_mul, add_mul, one_mul, Real.sqrt_one, integral_sub h₁ hq,
    integral_add h₂ hq₂, integral_toReal_rnDeriv_mul h] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num)
    (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))))

end SharpSlicing.Signal

end
