-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SignalFourthTail

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

open Set

/-- Density of U plus independent mean-one exponential noise. At zero the
gamma density with shape one takes the value one. -/
def expDensity (μ : Measure ℝ) (a : ℝ) := ∫ u, gammaDensity 0 (a-u) ∂μ

theorem expDensity_nonneg (μ : Measure ℝ) (a : ℝ) : 0 ≤ expDensity μ a :=
  integral_nonneg fun _ => gamma_nonneg _ _

theorem gamma_zero (r : ℝ) :
    gammaDensity 0 r = if 0 ≤ r then Real.exp (-r) else 0 := by
  simp [gamma_formula]

theorem exp_tail_slice (u s : ℝ) :
    (∫ a in Ioi s, gammaDensity 0 (a-u)) =
      (Ioi s).indicator (fun _ => (1:ℝ)) u + gammaDensity 0 (s-u) := by
  rcases lt_or_ge s u with h | h
  · rw [indicator_of_mem (show u ∈ Ioi s from h), gamma_zero (s-u),
      ite_eq_right (not_le.mpr (sub_neg.mpr h)), add_zero,
      setIntegral_eq_integral_of_forall_compl_eq_zero, shifted_gamma_mass]
    intro a ha
    have hneg : a-u < 0 := sub_neg.mpr ((not_lt.mp (show ¬s < a from ha)).trans_lt h)
    rw [gamma_zero, ite_eq_right (not_le.mpr hneg)]
  · rw [indicator_of_notMem (show u ∉ Ioi s from not_lt.mpr h), zero_add,
      gamma_zero (s-u), ite_eq_left (sub_nonneg.mpr h)]
    calc
      _ = ∫ a in Ioi s, Real.exp (-a) * Real.exp u := by
        refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
        rw [gamma_zero, ite_eq_left (sub_nonneg.mpr (h.trans (le_of_lt ha))),
          ← Real.exp_add, show -(a-u) = -a + u by ring]
      _ = _ := by rw [integral_mul_const, integral_exp_neg_Ioi, ← Real.exp_add]; ring_nf

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem exp_kernel_int (s : ℝ) : Integrable (fun u => gammaDensity 0 (s-u)) μ := by
  have hm : Measurable (fun u => gammaDensity 0 (s-u)) :=
    (gamma_meas _).comp (measurable_const.sub measurable_id')
  refine (integrable_const (μ := μ) (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (gamma_nonneg _ _)]
  exact gamma_le_one _ _

theorem exp_kernel_prod :
    Integrable (fun z : ℝ × ℝ => gammaDensity 0 (z.2-z.1)) (μ.prod volume) := by
  have hm : Measurable (fun z : ℝ × ℝ => gammaDensity 0 (z.2-z.1)) :=
    (gamma_meas _).comp (measurable_snd.sub measurable_fst)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · exact ae_of_all _ fun u => Integrable.of_integral_ne_zero
      ((shifted_gamma_mass 0 u).trans_ne one_ne_zero)
  · simp only [Real.norm_of_nonneg (gamma_nonneg _ _), shifted_gamma_mass]
    exact integrable_const _

theorem expDensity_int : Integrable (expDensity μ) :=
  (exp_kernel_prod μ).integral_prod_right

/-- In particular, the strict upper tail excludes the entire atom at s.
That atom contributes through the density term instead. -/
theorem exp_survival (s : ℝ) :
    survival (expDensity μ) s = μ.real (Ioi s) + expDensity μ s := by
  have hi : Integrable (Function.uncurry (fun u a : ℝ => gammaDensity 0 (a-u)))
      (μ.prod (volume.restrict (Ioi s))) :=
    (exp_kernel_prod μ).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  unfold survival expDensity
  rw [← integral_integral_swap hi]
  simp_rw [exp_tail_slice]
  rw [integral_add ((integrable_const _).indicator measurableSet_Ioi) (exp_kernel_int μ s),
    integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one]

/-- An elementary split on the value of U avoids needing any moment
estimates for the noisy variable. -/
theorem expDensity_cut (s r : ℝ) :
    expDensity μ s ≤ μ.real (Ioi (s-r)) + Real.exp (-r) := by
  let g := (Ioi (s-r)).indicator (fun _ => (1:ℝ))
  have hg : Integrable g μ := (integrable_const _).indicator measurableSet_Ioi
  calc
    _ ≤ ∫ u, g u + Real.exp (-r) ∂μ := by
      refine integral_mono (exp_kernel_int μ s) (hg.add (integrable_const _)) fun u => ?_
      unfold g
      by_cases hu : u ∈ Ioi (s-r)
      · rw [indicator_of_mem hu]
        exact (gamma_le_one _ _).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [indicator_of_notMem hu, zero_add, gamma_zero]
        split_ifs
        · apply Real.exp_le_exp.mpr
          linarith only [not_lt.mp (show ¬s-r < u from hu)]
        · exact (Real.exp_pos _).le
    _ = _ := by
      rw [integral_add hg (integrable_const _)]
      simp [g]

end SharpSlicing.Signal

end
