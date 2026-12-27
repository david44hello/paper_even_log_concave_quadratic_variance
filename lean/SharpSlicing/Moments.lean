-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Interval
public import SharpSlicing.Dilation
public import SharpSlicing.Mean

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Law

variable {n : ℕ} {f : Density n}

theorem int_potential_pow (hf : Law f) (k : ℕ) :
    Integrable (fun x => potential f x ^ k * f x) := by
  have hm : Measurable (potential f) := measurable_const.sub hf.upper.measurable.log
  refine (weighted_integrable hf hf.pos_zero hf.le_mode k).mono'
    (((hm.pow_const k).mul hf.upper.measurable).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · have hv := hf.potential_nonneg hx
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hv k) hx.le)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pow_nonneg hv k)
      (Real.one_le_exp_iff.mpr (by positivity))) hx.le

theorem int_centered_pow (hf : Law f) (k : ℕ) :
    Integrable (fun x => |centered f x| ^ k * f x) := by
  have hC : Measurable (centered f) := hf.upper.measurable.log.neg.sub measurable_const
  refine ((hf.int_potential_pow k).add (hf.int.const_mul (meanV f ^ k))).mono'
    (((hC.abs.pow_const k).mul hf.upper.measurable).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply]
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · have hv := hf.potential_nonneg hx
    have hm := hf.mean_nonneg
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) k) hx.le),
      ← add_mul, hf.centered_eq]
    apply mul_le_mul_of_nonneg_right _ hx.le
    rcases le_total (potential f x) (meanV f) with h | h
    · exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩ :
        |potential f x - meanV f| ≤ meanV f) k).trans (le_add_of_nonneg_left (pow_nonneg hv k))
    · exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩ :
        |potential f x - meanV f| ≤ potential f x) k).trans
        (le_add_of_nonneg_right (pow_nonneg hm k))

theorem var_pos (hf : Law f) (hnu : ¬ UniformLaw f) : 0 < varV f :=
  hf.var_pos_of_integrable hnu (by simpa only [sq_abs] using hf.int_centered_pow 2)

end Law

end SharpSlicing

end
