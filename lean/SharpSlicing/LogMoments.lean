-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Sublevels

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Law

variable {n : ℕ} {f : Density n}

theorem integrable_entropy (hf : Law f) :
    Integrable (fun x => f x * Real.log (f x)) := by
  have h := (hf.int.const_mul (Real.log (f 0))).sub hf.first_integrable
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply, potential]
  ring

theorem mean_entropy (hf : Law f) : meanV f = Real.log (f 0) + entropy f := by
  have he : (fun x => potential f x * f x) =
      (fun x => Real.log (f 0) * f x - f x * Real.log (f x)) := by
    funext x
    unfold potential
    ring
  unfold meanV avg
  rw [he, integral_sub (hf.int.const_mul _) hf.integrable_entropy, integral_const_mul,
    hf.mass, mul_one, entropy, sub_eq_add_neg]

theorem centered_eq (hf : Law f) (x : Vec n) :
    centered f x = potential f x - meanV f := by
  rw [hf.mean_entropy, centered, potential]
  ring

theorem int_centered (hf : Law f) : Integrable (fun x => centered f x * f x) := by
  simp_rw [hf.centered_eq, sub_mul]
  exact hf.first_integrable.sub (hf.int.const_mul _)

theorem centered_mean (hf : Law f) : avg f (centered f) = 0 := by
  unfold avg
  simp_rw [hf.centered_eq,sub_mul]
  rw [integral_sub hf.first_integrable (hf.int.const_mul _), integral_const_mul, hf.mass,
    mul_one]
  exact sub_self _

theorem centered_second (hf : Law f) :
    avg f (fun x => centered f x ^ 2) = varV f := by
  simp_rw [hf.centered_eq]
  rfl

theorem int_width (hf : Law f) (s : ℝ) :
    Integrable (fun x => width f s x * f x) := by
  have h := (hf.int.sub (hf.int_centered.const_mul s)).pos_part
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply, width, max_mul_of_nonneg _ _ (hf.nonneg x),
    sub_mul, one_mul, zero_mul, mul_assoc]

theorem mean_width_ge_one (hf : Law f) (s : ℝ) : 1 ≤ avg f (width f s) := by
  have he : (∫ x, f x - s*(centered f x*f x)) = 1 := by
    rw [integral_sub hf.int (hf.int_centered.const_mul s), integral_const_mul, hf.mass,
      show (∫ x, centered f x * f x) = 0 from hf.centered_mean]
    ring
  rw [← he]
  apply integral_mono (hf.int.sub (hf.int_centered.const_mul s)) (hf.int_width s)
  intro x
  change f x - s * (centered f x * f x) ≤ width f s x * f x
  simpa only [sub_mul, one_mul, mul_assoc, width] using
    mul_le_mul_of_nonneg_right (le_max_left (1-s*centered f x) 0) (hf.nonneg x)

theorem var_pos_of_integrable (hf : Law f) (hnu : ¬ UniformLaw f)
    (hi : Integrable (fun x => centered f x ^ 2 * f x)) : 0 < varV f := by
  rw [← hf.centered_second, avg, integral_pos_iff_support_of_nonneg
    (fun x => mul_nonneg (sq_nonneg _) (hf.nonneg x)) hi]
  apply Measure.measure_pos_of_mem_nhds volume (x := (0 : Vec n))
  have hm : potential f 0 < meanV f := by simpa [potential] using hf.mean_pos hnu
  filter_upwards [mem_interior_iff_mem_nhds.mp hf.zero_interior,
    hf.potential_continuous_zero.eventually (gt_mem_nhds hm)] with x hx hlt
  have hn : centered f x ≠ 0 := by rw [hf.centered_eq]; exact (sub_neg.mpr hlt).ne
  exact mul_ne_zero (pow_ne_zero _ hn) (show 0 < f x from hx).ne'

end Law

end SharpSlicing

end
