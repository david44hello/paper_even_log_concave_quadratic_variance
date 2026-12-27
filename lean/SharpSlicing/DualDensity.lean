-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FieldPair
public import SharpSlicing.SteinIdentity

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff

namespace Variance
open Tests

variable {n : ℕ} {f b u : Density n} {g : ℕ → Density n}

theorem memLp_density (hf : Law f) (hb : Measurable b)
    (hi : Integrable (fun x => b x^2 * f x)) : MemLp b 2 (densityMeasure f) := by
  apply (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mpr
  rw [densityMeasure,integrable_withDensity_iff_integrable_smul'
    hf.upper.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (hf.nonneg _),smul_eq_mul,mul_comm (f _) _] using hi

theorem pairing_limit (hf : Law f) (hb : MemLp b 2 (densityMeasure f))
    (hu : FiniteEnergy f u)
    (hg : ∀ m, ContDiff ℝ ∞ (g m) ∧ HasCompactSupport (g m))
    (hl : Tendsto (fun m => avg f (fun x => (g m x - u x)^2)) atTop (𝓝 0)) :
    Tendsto (fun m => avg f (fun x => b x * g m x)) atTop (𝓝 (avg f (fun x => b x * u x))) := by
  let μ := densityMeasure f
  have hu2 := memLp_density hf hu.1.continuous.measurable hu.2.1
  have hg2 (m : ℕ) : MemLp (g m) 2 μ := by
    apply memLp_density hf (hg m).1.continuous.measurable
    obtain ⟨C,hC⟩ := (hg m).1.continuous.bounded_above_of_compact_support (hg m).2
    have hi : Integrable f := Integrable.of_integral_ne_zero (by rw [hf.mass]; exact one_ne_zero)
    apply (hi.const_mul (C^2)).mono'
      (((hg m).1.continuous.measurable.pow_const 2).mul hf.upper.measurable).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    simp only [Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.nonneg x))]
    apply mul_le_mul_of_nonneg_right _ (hf.nonneg x)
    exact (sq_le_sq' (abs_le.mp (hC x)).1 (abs_le.mp (hC x)).2)
  let A := ∫ x, b x ^ 2 ∂μ
  have hbound (m : ℕ) : ‖avg f (fun x => b x * g m x) - avg f (fun x => b x * u x)‖ ≤
      Real.sqrt (A * avg f (fun x => (g m x - u x)^2)) := by
    have h := sum_integral_cauchy (μ := μ) (fun x (_ : Unit) => b x)
      (fun x _ => g m x - u x) (fun _ => hb) (fun _ => (hg2 m).sub hu2)
    rw [avg_measure hf,avg_measure hf,avg_measure hf,Real.norm_eq_abs]
    have h1 : Integrable (fun x => b x * g m x) μ := hb.integrable_mul (hg2 m)
    have h2 : Integrable (fun x => b x * u x) μ := hb.integrable_mul hu2
    rw [← integral_sub h1 h2]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    simpa [A,μ,mul_sub] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hzero := (hl.const_mul A).sqrt
  rw [mul_zero,Real.sqrt_zero] at hzero
  exact squeeze_zero (fun _ => norm_nonneg _) hbound hzero

theorem extend_smooth (hden : Published.BartheKlartagDensity) (hn : 1 ≤ n)
    (hf : Law f) (hr : RegularLaw f) (hb : MemLp b 2 (densityMeasure f))
    {B : ℝ}
    (he : ∀ g, ContDiff ℝ ∞ g → HasCompactSupport g →
      (avg f (fun x => b x * g x))^2 ≤ B * avg f (fun x => normSq (grad g x))) :
    ∀ u, FiniteEnergy f u →
      (avg f (fun x => b x * u x))^2 ≤ B * avg f (fun x => normSq (grad u x)) := by
  intro u hu
  obtain ⟨g,hg,hl,hd⟩ := hden hn f hr u hu
  have h := le_of_tendsto_of_tendsto ((pairing_limit hf hb hu hg hl).pow 2) (hd.const_mul B)
    (Eventually.of_forall fun m => he (g m) (hg m).1 (hg m).2)
  exact h

end Variance

end SharpSlicing

end
