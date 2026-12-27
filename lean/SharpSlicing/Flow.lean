-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Observation
public import SharpSlicing.Lift

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Observation

variable {n : ℕ} {f : Density n}

theorem horizontal_zero (hf : Law f) (k : ℕ) :
    horizontal f k 0 = Real.log (cov f).det := by
  unfold horizontal
  calc
    _ = ∫ a in Ioi (0:ℝ), Real.log (cov f).det * observation f k 0 a := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro a ha
      dsimp only
      rw [conditional_zero hf k ha]
    _ = _ := by rw [integral_const_mul, observation_mass hf k le_rfl, mul_one]

theorem vertical_zero (hf : Law f) (k : ℕ) :
    vertical f k 0 = 2 * ∫ a : ℝ, Real.log a * gammaDensity k a := by
  have he : (∫ a in Ioi (0:ℝ), Real.log a * gammaDensity k a) =
      ∫ a : ℝ, Real.log a * gammaDensity k a := by
    rw [← integral_Ici_eq_integral_Ioi]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro a ha
    have h : ¬ 0 ≤ a := ha
    simp [gammaDensity, ProbabilityTheory.gammaPDFReal, h]
  unfold vertical
  rw [← he, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a ha
  dsimp only
  rw [second_zero hf k ha, density_zero hf, Real.log_pow, Nat.cast_ofNat, mul_assoc]

theorem flow_zero (hf : Law f) (k : ℕ) : flow f k 0 = 0 := by
  rw [flow, information_zero hf, horizontal_zero hf, vertical_zero hf]
  ring

/-- The derivative comparison is needed only in the interior. Continuity includes both
endpoints, so the estimate survives taking t down to zero. -/
theorem compare_paths {F I : ℝ → ℝ} {η : ℝ}
    (hc : ContinuousOn F (Icc 0 1)) (hi : ContinuousOn I (Icc 0 1))
    (hF : F 0 = 0) (hI : I 0 = 0)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, ∃ dF dI : ℝ,
      HasDerivAt F dF t ∧ HasDerivAt I dI t ∧ η * (t*dI) ≤ t*dF) :
    η * I 1 ≤ F 1 := by
  let H := fun t => F t - η*I t
  have hH : ContinuousOn H (Icc 0 1) := hc.sub (continuousOn_const.mul hi)
  have hder (t : ℝ) (ht : t ∈ interior (Icc (0:ℝ) 1)) :
      DifferentiableAt ℝ H t ∧ 0 ≤ deriv H t := by
    rw [interior_Icc] at ht
    obtain ⟨dF,dI,hdf,hdi,hle⟩ := hd t ht
    have h := hdf.sub (hdi.const_mul η)
    refine ⟨h.differentiableAt,?_⟩
    change 0 ≤ deriv (F - fun t => η*I t) t
    rw [h.deriv]
    exact sub_nonneg.mpr (le_of_mul_le_mul_left (by linarith only [hle]) ht.1)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hH
    (fun t ht => (hder t ht).1.differentiableWithinAt) (fun t ht => (hder t ht).2)
  have h := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [H,hF,hI,sub_nonneg] using h

/-- Integrating a pointwise comparison against the observation density. -/
theorem average_bracket (hf : Law f) (k : ℕ) (t η : ℝ)
    (hi : IntegrableOn (observable f k t zValue) (Ioi 0))
    (hb : IntegrableOn (observable f k t (fun g w => bracket g w k)) (Ioi 0))
    (hpoint : ∀ a : ℝ, 0 < a →
      η * zValue (cond f k t a) (normWidth f k t a) ≤
        bracket (cond f k t a) (normWidth f k t a) k) :
    η * (∫ a in Ioi (0:ℝ), observable f k t zValue a) ≤
      ∫ a in Ioi (0:ℝ), observable f k t (fun g w => bracket g w k) a := by
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hi.const_mul η) hb measurableSet_Ioi
  intro a ha
  unfold observable
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hpoint a ha) (observation_nonneg hf k t a)

end Observation

end SharpSlicing

end
