-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

namespace SharpSlicing.CrossIBP

open MeasureTheory Filter

variable {n : ℕ} {a b : Density n}

private theorem continuous_partial (ha : ContDiff ℝ 1 a) (i : Fin n) :
    Continuous (partialD a i) :=
  (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const

/- The fixed factor supplies an integrable majorant for all translations. -/
private theorem deriv_translate_mul (ha : ContDiff ℝ 1 a) (ka : HasCompactSupport a)
    (hb : Continuous b) (kb : HasCompactSupport b) (v : Vec n) :
    HasDerivAt (fun t : ℝ => ∫ x, a (x + t • v) * b x)
      (∫ x, fderiv ℝ a x v * b x) 0 := by
  let F := fun (t : ℝ) (x : Vec n) => a (x + t • v) * b x
  let D := fun (t : ℝ) (x : Vec n) => fderiv ℝ a (x + t • v) v * b x
  have hc : Continuous (fun x => fderiv ℝ a x v) :=
    (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (ka.fderiv_apply ℝ v)
  have hm (t : ℝ) : Continuous (F t) :=
    (ha.continuous.comp (continuous_id.add continuous_const)).mul hb
  have hd : Continuous (D 0) :=
    (hc.comp (continuous_id.add continuous_const)).mul hb
  have bound : Integrable (fun x => C * ‖b x‖) volume :=
    (hb.integrable_of_hasCompactSupport kb).norm.const_mul C
  have hdiff (x : Vec n) (t : ℝ) : HasDerivAt (fun s => F s x) (D t x) t := by
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    exact ((ha.differentiable one_ne_zero (x + t • v)).hasFDerivAt.comp_hasDerivAt t
      hline).mul_const (b x)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (x₀ := (0 : ℝ)) univ_mem (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    ((hm 0).integrable_of_hasCompactSupport kb.mul_left) hd.aestronglyMeasurable
    (ae_of_all _ fun x t _ => by
      dsimp only [D]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    bound (ae_of_all _ fun x t _ => hdiff x t)
  simpa only [D, zero_smul, add_zero] using h.2

/- Integrate by parts before moving the translation onto the other factor. -/
private theorem translated_ibp (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (kb : HasCompactSupport b) (j : Fin n) (y : Vec n) :
    (∫ x, a (x + y) * partialD b j x) = -(∫ x, b (x + -y) * partialD a j x) := by
  let f : Density n := fun x => a (x + y)
  have hf : ContDiff ℝ 1 f := ha.comp (contDiff_id.add contDiff_const)
  have hk : HasCompactSupport (partialD b j) := kb.fderiv_apply ℝ (Pi.single j 1)
  calc
    _ = -(∫ x, partialD f j x * b x) :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (f := f) (g := b) (v := Pi.single j 1)
        (((continuous_partial hf j).mul hb.continuous).integrable_of_hasCompactSupport kb.mul_left)
        ((hf.continuous.mul (continuous_partial hb j)).integrable_of_hasCompactSupport hk.mul_left)
        ((hf.continuous.mul hb.continuous).integrable_of_hasCompactSupport kb.mul_left)
        (fun x _ => hf.differentiable one_ne_zero x)
        (fun x _ => hb.differentiable one_ne_zero x)
    _ = _ := by
      rw [← integral_add_right_eq_self (fun x => b (x + -y) * partialD a j x) y]
      simp only [partialD, f, fderiv_comp_add_right, add_neg_cancel_right, mul_comm]

/-- Exchange the two derivative indices under the volume integral using only C¹ regularity. -/
theorem swap {n : ℕ} {a b : Density n} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (ka : HasCompactSupport a) (kb : HasCompactSupport b) (i j : Fin n) :
    (∫ x, partialD a i x * partialD b j x) = ∫ x, partialD a j x * partialD b i x := by
  let v : Vec n := Pi.single i 1
  have h₁ := deriv_translate_mul ha ka (continuous_partial hb j)
    (kb.fderiv_apply ℝ (Pi.single j 1)) v
  have h₂ := (deriv_translate_mul hb kb (continuous_partial ha j)
    (ka.fderiv_apply ℝ (Pi.single j 1)) (-v)).neg
  have heq : (fun t : ℝ => ∫ x, a (x + t • v) * partialD b j x) =
      (fun t : ℝ => -(∫ x, b (x + t • (-v)) * partialD a j x)) := by
    funext t
    rw [smul_neg, translated_ibp ha hb kb j]
  rw [heq] at h₁
  simp only [map_neg, neg_mul, integral_neg, neg_neg] at h₂
  simpa only [v, partialD, mul_comm] using h₁.unique h₂

end SharpSlicing.CrossIBP

end
