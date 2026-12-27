-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.GammaMass

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

open Set
open scoped Topology

/-- Unnormalized cumulative integral. -/
def cumulative (p : ℝ → ℝ) (x : ℝ) := ∫ u in Iic x, p u

variable {p : ℝ → ℝ}

theorem cumulative_add_tail (hi : Integrable p) (x : ℝ) :
    cumulative p x + (∫ u in Ioi x, p u) = ∫ u, p u := by
  simpa only [compl_Iic, cumulative] using integral_add_compl (s := Iic x) measurableSet_Iic hi

theorem cumulative_eq (hi : Integrable p) :
    cumulative p = fun x => (∫ u in (0:ℝ)..x, p u) + cumulative p 0 := by
  funext x
  exact sub_eq_iff_eq_add.mp
    (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn)

theorem continuous_cumulative (hi : Integrable p) : Continuous (cumulative p) := by
  rw [cumulative_eq hi]
  exact (hi.continuous_primitive 0).add continuous_const

theorem cumulative_surj (hi : Integrable p) {t : ℝ}
    (ht : t ∈ Ioo 0 (∫ x, p x)) : ∃ x, cumulative p x = t := by
  have hbot : Tendsto (cumulative p) atBot (𝓝 0) :=
    tendsto_integral_Iic_zero (f := p) tendsto_id
  have htop : Tendsto (fun x => ∫ u in Ioi x, p u) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (f := p) tendsto_id
  obtain ⟨a, ha⟩ := (hbot.eventually (gt_mem_nhds ht.1)).exists
  obtain ⟨b, hb⟩ := (htop.eventually (gt_mem_nhds (sub_pos.mpr ht.2))).exists
  exact intermediate_value_univ a b (continuous_cumulative hi)
    ⟨ha.le, by linarith only [hb, cumulative_add_tail hi b]⟩

theorem cumulative_interior (hi : Integrable p) (hp : ∀ x, 0 ≤ p x)
    (hc : Convex ℝ {x | 0 < p x}) {x : ℝ}
    (hx : cumulative p x ∈ Ioo 0 (∫ t, p t)) : x ∈ interior {z | 0 < p z} := by
  have hl : 0 < ∫ u in Iio x, p u := by rw [← integral_Iic_eq_integral_Iio]; exact hx.1
  have hr : 0 < ∫ u in Ioi x, p u := by linarith only [cumulative_add_tail hi x, hx.2]
  obtain ⟨a, ha, hpa⟩ := exists_ne_zero_of_setIntegral_ne_zero hl.ne'
  obtain ⟨b, hb, hpb⟩ := exists_ne_zero_of_setIntegral_ne_zero hr.ne'
  rw [mem_interior_iff_mem_nhds]
  have hs := hc.segment_subset ((hp a).lt_of_ne hpa.symm) ((hp b).lt_of_ne hpb.symm)
  rw [segment_eq_uIcc, uIcc_of_le ((show a < x from ha).trans hb).le] at hs
  exact mem_of_superset (Icc_mem_nhds ha hb) hs

theorem cumulative_deriv (hi : Integrable p)
    (hc : ConcaveOn ℝ {x | 0 < p x} (fun x => Real.log (p x)))
    {x : ℝ} (hx : x ∈ interior {z | 0 < p z}) : HasDerivAt (cumulative p) (p x) x := by
  have hcont : ContinuousAt p x := by
    have hlog := hc.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
    apply ContinuousAt.congr hlog.rexp
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact Real.exp_log hy
  rw [cumulative_eq hi]
  exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    hi.aestronglyMeasurable.stronglyMeasurableAtFilter hcont).add_const _

/-- A quantile parametrization on the open unit interval. The positivity and
derivative assertions remain valid for densities with jumps at the endpoints. -/
theorem exists_quantile (hi : Integrable p) (hp : ∀ x, 0 ≤ p x)
    (hc : ConcaveOn ℝ {x | 0 < p x} (fun x => Real.log (p x)))
    (hm : 0 < ∫ x, p x) :
    ∃ q : ℝ → ℝ, StrictMonoOn q (Ioo 0 1) ∧
      ∀ s ∈ Ioo 0 1, 0 < p (q s) ∧ HasDerivAt q ((∫ x, p x) / p (q s)) s := by
  let M := ∫ x, p x
  have hM : 0 < M := hm
  have ht (s : ℝ) (hs : s ∈ Ioo 0 1) : M*s ∈ Ioo 0 M :=
    ⟨mul_pos hM hs.1, mul_lt_of_lt_one_right hM hs.2⟩
  have hsur (s : ℝ) (hs : s ∈ Ioo 0 1) : ∃ x, cumulative p x = M*s :=
    cumulative_surj hi (ht s hs)
  choose! q hq using hsur
  let S := interior {z | 0 < p z}
  have hmem (s : ℝ) (hs : s ∈ Ioo 0 1) : q s ∈ S :=
    cumulative_interior hi hp hc.1 (by rw [hq s hs]; exact ht s hs)
  have hstrict : StrictMonoOn (cumulative p) S := by
    refine strictMonoOn_of_deriv_pos hc.1.interior
      (continuous_cumulative hi).continuousOn (fun x hx => ?_)
    have hx' : x ∈ S := interior_subset hx
    rw [(cumulative_deriv hi hc hx').deriv]
    exact interior_subset hx'
  have hmono : StrictMonoOn q (Ioo 0 1) := by
    intro s hs t ht' hst
    apply (hstrict.lt_iff_lt (hmem s hs) (hmem t ht')).mp
    rw [hq s hs, hq t ht']
    exact mul_lt_mul_of_pos_left hst hM
  refine ⟨q, hmono, fun s hs => ?_⟩
  have hx := hmem s hs
  have hpos : 0 < p (q s) := interior_subset hx
  have hcont : ContinuousAt q s := by
    apply hmono.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hs)
    have htend : Tendsto (cumulative p) (𝓝 (q s)) (𝓝 (M*s)) := by
      rw [← hq s hs]
      exact (continuous_cumulative hi).continuousAt
    filter_upwards [isOpen_interior.mem_nhds hx, htend.eventually
      (isOpen_Ioo.mem_nhds (ht s hs))] with x hx' hx''
    have hu : cumulative p x / M ∈ Ioo 0 1 :=
      ⟨div_pos hx''.1 hM, (div_lt_one hM).mpr hx''.2⟩
    refine ⟨_, hu, hstrict.injOn (hmem _ hu) hx' ?_⟩
    rw [hq _ hu, mul_div_cancel₀ _ hM.ne']
  refine ⟨hpos, HasDerivAt.of_comp_left hcont (cumulative_deriv hi hc hx)
    (hasDerivAt_id' s |>.const_mul M |>.congr_deriv (mul_one M)) hpos.ne' ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
  exact hq u hu

end SharpSlicing.Signal

end
