-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationContinuityEnvelope
public import SharpSlicing.ObservationContinuityMoments

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open SharpSlicing.Observation
open scoped Topology

namespace SharpSlicing.ObservationContinuity

/-! Section 7, bounds and continuity. The dilation estimates in
`pathbounds`, `directional_pathbounds`, and `Test.pathwidth` imply uniform
logarithmic bounds. `common_majorant` controls all three integrands on
the closed time interval. `growth_majorant` allows polynomial factors
and poles of order strictly less than k for subsequent derivative bounds. -/

variable {n k : ℕ} {f : Density n} {a t : ℝ}

/-- A common form of dominated convergence for the outer observation integrals.
The bound only has to hold on the positive half-line. -/
theorem continuousOn_integral {F : ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    (hi : Integrable B) (hm : ∀ t ∈ Icc (0:ℝ) 1, Measurable (F t))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ a : ℝ, 0 < a → ‖F t a‖ ≤ B a)
    (hc : ∀ a : ℝ, 0 < a → ContinuousOn (fun t => F t a) (Icc (0:ℝ) 1)) :
    ContinuousOn (fun t => ∫ a in Ioi (0:ℝ), F t a) (Icc (0:ℝ) 1) := by
  refine continuousOn_of_dominated (F := F) (fun t ht => (hm t ht).aestronglyMeasurable)
    (fun t ht => ?_) hi.integrableOn ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact hb t ht a ha
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact hc a ha

theorem density_negative (hf : Law f) (k : ℕ) (ht : 0 ≤ t) (ha : a < 0) :
    observation f k t a = 0 := by
  unfold observation avg
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  dsimp only [Pi.zero_apply]
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, mul_zero]
  · rw [ObservationEnd.gamma_zero k ((sub_le_self a
      (mul_nonneg ht (hf.potential_nonneg hx))).trans_lt ha), zero_mul]

theorem entropyR_eq (hf : Law f) (k : ℕ) (ht : 0 ≤ t) :
    entropyR (observation f k t) =
      -(∫ a in Ioi (0:ℝ), observation f k t a * Real.log (observation f k t a)) := by
  rw [← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero,
    entropyR]
  intro a ha
  rw [density_negative hf k ht (lt_of_not_ge ha), zero_mul]

/-- Absolute integrability of each term at each time, including the endpoints. -/
theorem integrable_terms (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun a => observation f k t a * Real.log (observation f k t a)) ∧
    IntegrableOn (fun a => Real.log (cov (cond f k t a)).det * observation f k t a) (Ioi 0) ∧
    IntegrableOn (fun a => Real.log (widthSecond f k t a) * observation f k t a) (Ioi 0) := by
  obtain ⟨B,hB,_,hb⟩ := common_majorant hf hk
  have hd := density_meas hf hk t
  have hi : IntegrableOn (fun a => observation f k t a * Real.log (observation f k t a))
      (Ioi 0) := by
    refine hB.integrableOn.mono' (hd.mul hd.log).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact (hb t ht a ha).1
  constructor
  · rw [← integrableOn_Ici_iff_integrableOn_Ioi] at hi
    refine (hi.integrable_indicator measurableSet_Ici).congr (ae_of_all _ fun a => ?_)
    by_cases ha : 0 ≤ a
    · exact indicator_of_mem ha _
    · simp [indicator, ha, density_negative hf k ht.1 (lt_of_not_ge ha)]
  constructor
  · refine hB.integrableOn.mono' ((cov_det_meas hf hk t).log.mul hd).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact (hb t ht a ha).2.1
  · refine hB.integrableOn.mono' ((widthSecond_meas hf hk t).log.mul hd).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact (hb t ht a ha).2.2

theorem continuousOn_information (hf : Law f) (hk : 1 ≤ k) :
    ContinuousOn (information f k) (Icc (0:ℝ) 1) := by
  obtain ⟨B,hB,_,hb⟩ := common_majorant hf hk
  have h := continuousOn_integral
    (F := fun t a => observation f k t a * Real.log (observation f k t a))
    hB (fun t _ => (density_meas hf hk t).mul (density_meas hf hk t).log)
    (fun t ht a ha => (hb t ht a ha).1)
    (fun a ha => (continuousOn_density hf hk a).mul
      ((continuousOn_density hf hk a).log fun _ ht => (density_pos hf hk ht ha).ne'))
  refine (h.neg.sub (continuousOn_const (c := entropyR (gammaDensity k)))).congr ?_
  intro t ht
  exact congrArg (· - entropyR (gammaDensity k)) (entropyR_eq hf k ht.1)

theorem continuousOn_horizontal (hf : Law f) (hk : 1 ≤ k) :
    ContinuousOn (horizontal f k) (Icc (0:ℝ) 1) := by
  obtain ⟨B,hB,_,hb⟩ := common_majorant hf hk
  exact continuousOn_integral
    (F := fun t a => Real.log (cov (cond f k t a)).det * observation f k t a)
    hB (fun t _ => (cov_det_meas hf hk t).log.mul (density_meas hf hk t))
    (fun t ht a ha => (hb t ht a ha).2.1)
    (fun a ha => ((continuousOn_cov_det hf hk ha).log
      (fun _ ht => (cov_posDef hf hk ht ha).det_pos.ne')).mul (continuousOn_density hf hk a))

theorem continuousOn_vertical (hf : Law f) (hk : 1 ≤ k) :
    ContinuousOn (vertical f k) (Icc (0:ℝ) 1) := by
  obtain ⟨B,hB,_,hb⟩ := common_majorant hf hk
  exact continuousOn_integral
    (F := fun t a => Real.log (widthSecond f k t a) * observation f k t a)
    hB (fun t _ => (widthSecond_meas hf hk t).log.mul (density_meas hf hk t))
    (fun t ht a ha => (hb t ht a ha).2.2)
    (fun a ha => ((continuousOn_widthSecond hf hk ha).log
      (fun _ ht => (second_pos hf hk ht ha).ne')).mul (continuousOn_density hf hk a))

theorem continuousOn_flow (hf : Law f) (hk : 1 ≤ k) :
    ContinuousOn (flow f k) (Icc (0:ℝ) 1) :=
  ((((continuousOn_const.mul (continuousOn_information hf hk)).add
    (continuousOn_horizontal hf hk)).sub continuousOn_const).add
    (continuousOn_const.mul (continuousOn_vertical hf hk))).sub continuousOn_const

/-- Both continuity inputs to Observation.path_comparison, in its argument order. -/
theorem path_continuity (hf : Law f) (hk : 3 ≤ k) :
    ContinuousOn (flow f k) (Icc (0:ℝ) 1) ∧
    ContinuousOn (information f k) (Icc (0:ℝ) 1) :=
  ⟨continuousOn_flow hf (by omega), continuousOn_information hf (by omega)⟩

end SharpSlicing.ObservationContinuity

end
