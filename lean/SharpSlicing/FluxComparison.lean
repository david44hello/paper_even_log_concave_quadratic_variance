-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationContinuity

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Observation

/-- A one-sided integration by parts. Only the time derivative has to be
integrable. The spatial derivative can be estimated from below. -/
theorem flux_integral_nonneg {D J : ℝ → ℝ}
    (hi : IntegrableOn D (Ioi 0)) (h0 : Tendsto J (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto J atTop (𝓝 0))
    (h : ∀ a : ℝ, 0 < a → ∃ r, HasDerivAt J r a ∧ 0 ≤ D a + r) :
    0 ≤ ∫ a in Ioi (0:ℝ), D a := by
  have hJ (a : ℝ) (ha : 0 < a) : HasDerivAt J (deriv J a) a ∧ -D a ≤ deriv J a := by
    obtain ⟨r,hr,hle⟩ := h a ha
    rw [hr.deriv]
    exact ⟨hr,by linarith only [hle]⟩
  let F := Function.update J 0 0
  have he (b : ℝ) (hb : 0 < b) : (∫ a in (0:ℝ)..b, -D a) ≤ J b := by
    have hc : ContinuousOn F (Icc 0 b) := by
      rw [show F = Function.update J 0 0 by rfl,continuousOn_update_iff,Icc_sdiff_left]
      exact ⟨fun z hz => (hJ z hz.1).1.continuousAt.continuousWithinAt,
        fun _ => h0.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)⟩
    have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) b) : HasDerivAt F (deriv J x) x := by
      apply (hJ x hx.1).1.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx.1] with y hy
      exact Function.update_of_ne (ne_of_gt hy) _ _
    have hI : IntegrableOn (fun x => -D x) (Icc 0 b) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact hi.neg.mono_set Ioc_subset_Ioi_self
    simpa [F,hb.ne'] using intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
      hb.le hc (fun x hx => (hd x hx).hasDerivWithinAt) hI (fun x hx => (hJ x hx.1).2)
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hi.neg
    (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  have hle := le_of_tendsto_of_tendsto hlim hinf
    (Eventually.mono (eventually_gt_atTop 0) he)
  change (∫ x in Ioi (0:ℝ), -D x) ≤ (0:ℝ) at hle
  rw [integral_neg] at hle
  exact neg_nonpos.mp hle

theorem differentiable_integral {F : ℝ → ℝ → ℝ} {t : ℝ} {s : Set ℝ} {B : ℝ → ℝ}
    (hs : s ∈ 𝓝 t) (hm : ∀ r, Measurable (F r)) (hi : IntegrableOn (F t) (Ioi 0))
    (hb : IntegrableOn B (Ioi 0))
    (hd : ∀ a : ℝ, 0 < a → ∀ r ∈ s, DifferentiableAt ℝ (fun u => F u a) r ∧
      ‖deriv (fun u => F u a) r‖ ≤ B a) :
    let D := fun a => deriv (fun u => F u a) t
    IntegrableOn D (Ioi 0) ∧
      HasDerivAt (fun r => ∫ a in Ioi (0:ℝ), F r a) (∫ a in Ioi (0:ℝ), D a) t := by
  let d := fun r a => deriv (fun u => F u a) r
  have hmeas : AEStronglyMeasurable (d t) (volume.restrict (Ioi (0:ℝ))) := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] t)
      (f := fun r a => slope (fun u => F u a) t r)
    · intro r
      simp only [slope, vsub_eq_sub, smul_eq_mul]
      exact (measurable_const.mul ((hm r).sub (hm t))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      exact (hd a ha t (mem_of_mem_nhds hs)).1.hasDerivAt.tendsto_slope
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := d) hs
    (Eventually.of_forall fun r => (hm r).aestronglyMeasurable) hi hmeas ?_ hb ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact fun r hr => (hd a ha r hr).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact fun r hr => (hd a ha r hr).1.hasDerivAt

end Observation

end SharpSlicing

end
