-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SignalFourthDecay

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

open Set

/-- Scale the variable by two on the part beyond four radii. This puts
the tail estimate at the same layer height on both sides. -/
def outerFourth (m R : ℝ) : ℝ → ℝ :=
  {u | 4*R < |u-m|}.indicator (fun u => ((u-m)/2)^4)

theorem outerFourth_nonneg (m R u : ℝ) : 0 ≤ outerFourth m R u :=
  indicator_nonneg (fun _ _ => by positivity) _

theorem outerFourth_int {μ : Measure ℝ} {m : ℝ}
    (hi : Integrable (fun u => (u-m)^4) μ) (R : ℝ) :
    Integrable (outerFourth m R) μ := by
  unfold outerFourth
  apply Integrable.indicator _ (measurableSet_lt measurable_const
    (measurable_id'.sub measurable_const).abs)
  simp_rw [div_pow]
  exact hi.div_const _

theorem fourth_level {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    t < x^4 ↔ Real.sqrt (Real.sqrt t) < |x| := by
  rw [Real.sqrt_lt (Real.sqrt_nonneg _) (abs_nonneg _), sq_abs,
    Real.sqrt_lt ht (sq_nonneg _)]
  ring_nf

theorem outerFourth_level {t : ℝ} (ht : 0 ≤ t) (m R : ℝ) :
    {u | t < outerFourth m R u} =
      {u | 2 * max (2*R) (Real.sqrt (Real.sqrt t)) < |u-m|} := by
  ext u
  simp only [mem_ofPred_eq, outerFourth, indicator_apply]
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), max_lt_iff]
  split_ifs with h
  · rw [fourth_level ht, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    constructor
    · intro hl
      constructor <;> linarith only [h, hl]
    · rintro ⟨_,hl⟩
      linarith only [hl]
  · exact iff_of_false (not_lt.mpr ht) (fun hh => h (by linarith only [hh.1]))

theorem fourth_core (m R u : ℝ) :
    (u-m)^4 ≤ (4*R)^2 * (u-m)^2 + 16 * outerFourth m R u := by
  unfold outerFourth
  rw [indicator_apply]
  split_ifs with h
  · have he : 16 * ((u-m)/2)^4 = (u-m)^4 := by ring
    rw [he]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · have hle : |u-m| ≤ 4*R := not_lt.mp h
    have hs := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs] at hs
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (u-m))]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m R v : ℝ}

/-- Compare the two functions by the measures of their strict superlevel sets.
The nonzero condition is only used to recover integrability of the right tail
integral from the Bochner layer cake formula. -/
theorem outerFourth_estimate (hi : Integrable (fun u => (u-m)^4) μ)
    (hne : (∫ u, (u-m)^4 ∂μ) ≠ 0)
    (hstep : ∀ t : ℝ, 2*R ≤ t →
      32 * μ.real {u | 2*t < |u-m|} ≤ μ.real {u | t < |u-m|}) :
    32 * (∫ u, outerFourth m R u ∂μ) ≤ ∫ u, (u-m)^4 ∂μ := by
  have h₁ := hi.integral_eq_integral_meas_lt (ae_of_all _ fun _ => by positivity)
  have h₂ := (outerFourth_int hi R).integral_eq_integral_meas_lt
    (ae_of_all _ (outerFourth_nonneg m R))
  rw [h₁] at hne
  rw [h₁, h₂, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (by norm_num)
    measureReal_nonneg) (Integrable.of_integral_ne_zero hne) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := le_of_lt (show 0 < t from ht)
  rw [outerFourth_level ht']
  refine (hstep _ (le_max_left _ _)).trans (measureReal_mono ?_)
  intro u hu
  exact (fourth_level ht' (u-m)).mpr (lt_of_le_of_lt (le_max_right _ _) hu)

/-- Absorb the outer part of the fourth moment, using the second moment
on the core. This argument works also for a deterministic input. -/
theorem fourth_of_double_tail (hv : HasMean μ (fun u => (u-m)^2) v)
    (hi : Integrable (fun u => (u-m)^4) μ)
    (hstep : ∀ t : ℝ, 2*R ≤ t →
      32 * μ.real {u | 2*t < |u-m|} ≤ μ.real {u | t < |u-m|}) :
    (∫ u, (u-m)^4 ∂μ) ≤ 32 * R^2 * v := by
  by_cases hz : (∫ u, (u-m)^4 ∂μ) = 0
  · rw [hz, ← hv.eq]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hout := outerFourth_estimate hi hz hstep
  have hcore : (∫ u, (u-m)^4 ∂μ) ≤ (4*R)^2 * v + 16 * (∫ u, outerFourth m R u ∂μ) := by
    rw [← hv.eq, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hv.int.const_mul _) ((outerFourth_int hi _).const_mul _)]
    exact integral_mono hi ((hv.int.const_mul _).add ((outerFourth_int hi _).const_mul _))
      (fourth_core m R)
  linarith only [hout, hcore]

end SharpSlicing.Signal

end
