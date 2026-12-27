-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FluxOuter
public import SharpSlicing.FluxComparison
public import SharpSlicing.PathCost
public import SharpSlicing.ConditionalBracket
public import SharpSlicing.WidthApprox
public import SharpSlicing.SmoothMixed

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Observation

variable {n k : ℕ} {f : Density n}

theorem integrated_balance (hf : Law f) (hk : 3 ≤ k) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hpoint : ∀ a : ℝ, 0 < a →
      zValue (Observation.cond f k t a) (normWidth f k t a) / 100 ≤
        bracket (Observation.cond f k t a) (normWidth f k t a) k) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun s => flow f k s - information f k s / 100) d t := by
  have hk' : 1 ≤ k := by omega
  have hl := half_pos ht.1
  obtain ⟨B,hi,hb⟩ := cost_bound hf hk hl
  have hD := differentiable_integral (Ioo_mem_nhds (half_lt_self ht.1) ht.2)
    (cost_meas hf hk') (cost_integral hf hk' ⟨ht.1.le,ht.2.le⟩).1 hi.integrableOn
    (fun a ha r hr => ⟨(FluxBalance.hasDerivAt_cost_t hf hk ⟨hl.trans hr.1,hr.2⟩ ha).differentiableAt,
      hb r hr a ha⟩)
  obtain ⟨h0,htop⟩ := current_limits hf hk ht
  have hn := flux_integral_nonneg hD.1 h0 htop (fun a ha =>
    FluxBalance.exists_hasDerivAt_current hf hk ht ha (hpoint a ha))
  refine ⟨_,hn,(hD.2.add_const (offset f k)).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact (cost_integral hf hk' ⟨hs.1.le,hs.2.le⟩).2

/-- Section 7 integrated with the pointwise estimate of Section 9. The
approximation of Section 8 is used only at strictly interior times. -/
theorem comparison (hs : Curvature.SmoothMixed) (ha : Published.KippMilmanApprox) :
    GammaComparison := by
  intro n hn f hf k hk
  have hk3 : 3 ≤ k := by omega
  let G := fun t => flow f k t - information f k t / 100
  obtain ⟨hc,hi⟩ := ObservationContinuity.path_continuity hf hk3
  have hc' : ContinuousOn G (Icc 0 1) := hc.sub (hi.div_const _)
  have hd (t : ℝ) (ht : t ∈ interior (Icc (0:ℝ) 1)) :
      DifferentiableAt ℝ G t ∧ 0 ≤ deriv G t := by
    rw [interior_Icc] at ht
    obtain ⟨d,hpos,hder⟩ := integrated_balance hf hk3 ht (fun a h =>
      conditional_bracket hf hk ⟨ht.1,ht.2.le⟩ h
        (WidthApprox.mixedVariance hs ha hn hf hk3 ht h))
    exact ⟨hder.differentiableAt,hder.deriv.symm ▸ hpos⟩
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hc'
    (fun t ht => (hd t ht).1.differentiableWithinAt) (fun t ht => (hd t ht).2)
  have h := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [G,flow_zero hf,information_zero hf,zero_div,sub_zero,
    ObservationEnd.flow_one hf (show 1 ≤ k by omega),sub_nonneg] using h

end Observation

end SharpSlicing

end
