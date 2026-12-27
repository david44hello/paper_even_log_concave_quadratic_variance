-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Potential

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open ProbabilityTheory

theorem gamma_mass (k : ℕ) : (∫ x, gammaDensity k x) = 1 := by
  have hp : 0 < (k:ℝ)+1 := by positivity
  unfold gammaDensity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gammaPDFReal_nonneg hp zero_lt_one))
    (measurable_gammaPDFReal _ _).aestronglyMeasurable]
  change (∫⁻ x, gammaPDF ((k:ℝ)+1) 1 x).toReal = 1
  rw [lintegral_gammaPDF_eq_one hp zero_lt_one, ENNReal.toReal_one]

theorem shifted_gamma_mass (k : ℕ) (c : ℝ) :
    (∫ x, gammaDensity k (x-c)) = 1 := by
  rw [integral_sub_right_eq_self, gamma_mass]

variable {n : ℕ} {f : Density n}

/-- Integrate the joint density first in the observation coordinate.
Translation invariance removes the entire signal from that integral. -/
theorem observation_mass_univ (hf : Law f) (k : ℕ) (t : ℝ) :
    (∫ a, observation f k t a) = 1 := by
  let g := fun (x : Vec n) (a : ℝ) => gammaDensity k (a - t * potential f x) * f x
  have hmeas : Measurable (Function.uncurry g) := by
    have hm := hf.upper.measurable
    have hV : Measurable (potential f) := measurable_const.sub hm.log
    exact ((measurable_gammaPDFReal _ _).comp
      (measurable_snd.sub (measurable_const.mul (hV.comp measurable_fst)))).mul
      (hm.comp measurable_fst)
  have hsec (x : Vec n) : (∫ a, g x a) = f x := by
    unfold g
    rw [integral_mul_const, shifted_gamma_mass, one_mul]
  have hprod : Integrable (Function.uncurry g) (volume.prod volume) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · refine ae_of_all _ fun x => ?_
      have hi : Integrable (fun a => gammaDensity k (a - t * potential f x)) :=
        Integrable.of_integral_ne_zero ((shifted_gamma_mass k _).trans_ne one_ne_zero)
      exact hi.mul_const (f x)
    · have hn (x : Vec n) (a : ℝ) : ‖Function.uncurry g (x,a)‖ = g x a :=
        Real.norm_of_nonneg (mul_nonneg (gammaPDFReal_nonneg (by positivity) zero_lt_one _)
          (hf.nonneg x))
      simp_rw [hn, hsec]
      exact hf.int
  change (∫ a, ∫ x, g x a) = 1
  rw [← integral_integral_swap hprod]
  simp_rw [hsec]
  exact hf.mass

theorem observation_mass (hf : Law f) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ a in Ioi (0:ℝ), observation f k t a) = 1 := by
  rw [← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero,
    observation_mass_univ hf k t]
  intro a ha
  have ha' : a < 0 := lt_of_not_ge ha
  unfold observation avg
  have hz (x : Vec n) : gammaDensity k (a-t*potential f x) * f x = 0 := by
    rcases (hf.nonneg x).eq_or_lt with hx | hx
    · rw [← hx, mul_zero]
    · have hneg : a-t*potential f x < 0 :=
        lt_of_le_of_lt (sub_le_self _ (mul_nonneg ht (hf.potential_nonneg hx))) ha'
      simp [gammaDensity, gammaPDFReal, not_le_of_gt hneg]
  simp_rw [hz, integral_zero]

end SharpSlicing

end
