-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FluxOuter
public import SharpSlicing.FluxComparison
public import SharpSlicing.PathCost
public import SharpSlicing.ObservationEnd

@[expose] public section
noncomputable section

namespace SharpSlicing.GeneralPath

open MeasureTheory Filter Set Observation ObservationContinuity
open FluxMoments WidthMoments ScalarFluxBounds
open scoped Topology

/-! Lemma 7.1. Adding the entropy balance with coefficient 1/100 - η
changes the bracket excess without changing the two covariance terms. -/

variable {n k : ℕ} {f : Density n} {t a : ℝ}

private def entropyCost (f : Density n) (k : ℕ) (t a : ℝ) :=
  -(observation f k t a * Real.log (observation f k t a))

private def entropyCurrent (f : Density n) (k : ℕ) (t a : ℝ) :=
  -(observation f k t a * avg (Observation.cond f k t a) (potential f) *
    Real.log (observation f k t a))

private theorem entropy_time (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun s => entropyCost f k s a)
      (-(deriv (fun s => observation f k s a) t * (Real.log (observation f k t a) + 1))) t := by
  have hd := (hasDerivAt_p_t hf hk ht ha).differentiableAt.hasDerivAt
  have hp := (observation_pos hf hk ht ha).ne'
  refine (hd.fun_mul (hd.log hp)).neg.congr_deriv ?_
  rw [mul_div_cancel₀ _ hp, mul_add, mul_one]

/-- The time score cancels the spatial derivative of p M, leaving p M'. -/
private theorem entropy_balance (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : 0 < a) :
    HasDerivAt (entropyCurrent f k t)
      (k * observation f k t a / t * zValue (Observation.cond f k t a) (normWidth f k t a)
        - deriv (fun s => entropyCost f k s a) t) a := by
  have hp := (observation_pos hf hk ht.1 ha).ne'
  have hd := (hasDerivAt_p_a hf hk ht.1 ha).differentiableAt.hasDerivAt
  have hm := hasDerivAt_M_z hf hk ht.1 ht.2.le ha
  have hpm := hd.fun_mul hm
  refine (hpm.fun_mul (hd.log hp)).neg.congr_deriv ?_
  rw [(entropy_time hf hk ht.1 ha).deriv, (hasDerivAt_p_t hf hk ht.1 ha).deriv, hpm.deriv,
    mul_right_comm (observation f k t a) _ (_ / observation f k t a), mul_div_cancel₀ _ hp]
  ring

private def correctedCost (f : Density n) (k : ℕ) (η t a : ℝ) :=
  cost f k t a + (1/100 - η) * entropyCost f k t a

private def correctedCurrent (f : Density n) (k : ℕ) (η t a : ℝ) :=
  current f k t a + (1/100 - η) * entropyCurrent f k t a

private theorem cost_time (hf : Law f) (hk : 3 ≤ k) (η : ℝ) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : 0 < a) :
    HasDerivAt (fun s => correctedCost f k η s a)
      (deriv (fun s => cost f k s a) t + (1/100 - η) *
        deriv (fun s => entropyCost f k s a) t) t :=
  (FluxBalance.hasDerivAt_cost_t hf hk ht ha).differentiableAt.hasDerivAt.add
    ((entropy_time hf hk ht.1 ha).differentiableAt.hasDerivAt.const_mul _)

private theorem current_space (hf : Law f) (hk : 3 ≤ k) (η : ℝ) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : 0 < a) :
    let g := Observation.cond f k t a
    let w := normWidth f k t a
    HasDerivAt (correctedCurrent f k η t)
      (k * observation f k t a / t * (bracket g w k - η * zValue g w)
        - deriv (fun s => correctedCost f k η s a) t) a := by
  refine ((FluxBalance.hasDerivAt_current_a hf hk ht ha).add
    ((entropy_balance hf hk ht ha).const_mul (1/100 - η))).congr_deriv ?_
  rw [(cost_time hf hk η ht ha).deriv]
  ring

private theorem corrected_integral (hf : Law f) (hk : 1 ≤ k) (η : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    IntegrableOn (correctedCost f k η t) (Ioi 0) ∧
    flow f k t - η * information f k t =
      (∫ a in Ioi (0:ℝ), correctedCost f k η t a) +
        (offset f k - (1/100 - η) * entropyR (gammaDensity k)) := by
  obtain ⟨hc,he⟩ := cost_integral hf hk ht
  have hi : IntegrableOn (fun a => (1/100 - η) * entropyCost f k t a) (Ioi 0) :=
    (integrable_terms hf hk ht).1.integrableOn.neg.const_mul _
  refine ⟨hc.add hi, ?_⟩
  unfold correctedCost
  rw [integral_add hc hi, integral_const_mul]
  unfold entropyCost
  rw [integral_neg, ← entropyR_eq hf k ht.1]
  unfold information at he ⊢
  linarith only [he]

/- The correction can have either sign. Estimate its absolute value before
adding the existing cost bound on each strip l < t < 1. -/
private theorem corrected_bound (hf : Law f) (hk : 3 ≤ k) (η : ℝ) {l : ℝ} (hl : 0 < l) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ t ∈ Ioo l 1, ∀ a : ℝ, 0 < a →
      ‖deriv (fun s => correctedCost f k η s a) t‖ ≤ B a := by
  obtain ⟨A,hA,hcost⟩ := cost_bound hf hk hl
  obtain ⟨D,hD,hder⟩ := derivative_bounds hf hk hl
  obtain ⟨L,hL,hlog⟩ := log_bounds hf (show 1 ≤ k by omega)
  obtain ⟨B,hB,hb⟩ := growth_majorant hf (show 0 < k by omega) 1
    (show 0 ≤ D * (L + 1) by positivity)
  refine ⟨fun a => A a + ‖1/100 - η‖ * B a, hA.add (hB.const_mul _), ?_⟩
  intro t ht a ha
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨hl.trans ht.1, ht.2⟩
  have ht'' : t ∈ Icc (0:ℝ) 1 := ⟨ht'.1.le, ht'.2.le⟩
  rw [(cost_time hf hk η ht' ha).deriv]
  refine (norm_add_le _ _).trans (add_le_add (hcost t ht a ha) ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h1 := (hder ht.1.le ht.2.le ha).1
  have h2 : |Real.log (observation f k t a) + 1| ≤ (L + 1) * logScale a := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, add_mul, one_mul]
    exact add_le_add (hlog t ht'' a ha).1 (one_le_scale ha)
  have h3 := hb t ht'' a ha
  rw [pow_one, pow_zero, div_one] at h3
  rw [(entropy_time hf hk ht'.1 ha).deriv, norm_neg, Real.norm_eq_abs, abs_mul]
  apply le_trans _ h3
  exact (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans_eq (by ring)

private theorem entropy_limits (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (entropyCurrent f k t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (entropyCurrent f k t) atTop (𝓝 0) := by
  have hk' : 1 ≤ k := by omega
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨L,hL,hlog⟩ := log_bounds hf hk'
  have hb (a : ℝ) (ha : 0 < a) :
      ‖entropyCurrent f k t a‖ ≤ L / t * ((1+a)^1 * logScale a * observation f k t a) := by
    have hp := observation_pos hf hk ht.1 ha
    have hm := (abs_M_le hf hk ht.1 ha).trans
      (div_le_div_of_nonneg_right (show a ≤ 1+a by linarith) ht.1.le)
    rw [entropyCurrent, norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hm hp.le) (hlog t ht' a ha).1
      (abs_nonneg _) (mul_nonneg hp.le ((abs_nonneg _).trans hm))).trans_eq (by ring)
  have h0 := (weighted_tendsto_zero hf hk' ht' 1).const_mul (L / t)
  have htop := (weighted_tendsto_atTop hf hk' ht' 1).const_mul (L / t)
  rw [mul_zero] at h0 htop
  exact ⟨squeeze_zero_norm' (Eventually.mono self_mem_nhdsWithin (fun a ha => hb a ha)) h0,
    squeeze_zero_norm' ((eventually_gt_atTop 0).mono hb) htop⟩

/-- The corrected flow has nonnegative derivative at each interior time
where the bracket inequality holds for all positive observations. -/
theorem integrated_balance (hf : Law f) (hk : 3 ≤ k) (η : ℝ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hpoint : ∀ a : ℝ, 0 < a →
      η * zValue (Observation.cond f k t a) (normWidth f k t a) ≤
        bracket (Observation.cond f k t a) (normWidth f k t a) k) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun s => flow f k s - η * information f k s) d t := by
  have hk' : 1 ≤ k := by omega
  have hl := half_pos ht.1
  obtain ⟨B,hi,hb⟩ := corrected_bound hf hk η hl
  have hm (r : ℝ) : Measurable (correctedCost f k η r) := by
    have hp := density_meas hf hk' r
    exact (cost_meas hf hk' r).add (measurable_const.mul (hp.mul hp.log).neg)
  have hD := differentiable_integral (Ioo_mem_nhds (half_lt_self ht.1) ht.2)
    hm (corrected_integral hf hk' η ⟨ht.1.le,ht.2.le⟩).1 hi.integrableOn
    (fun a ha r hr => ⟨(cost_time hf hk η ⟨hl.trans hr.1,hr.2⟩ ha).differentiableAt,
      hb r hr a ha⟩)
  obtain ⟨h0,htop⟩ := current_limits hf hk ht
  obtain ⟨he0,hetop⟩ := entropy_limits hf hk ht
  have hj0 := h0.add (he0.const_mul (1/100 - η))
  have hjtop := htop.add (hetop.const_mul (1/100 - η))
  rw [mul_zero, add_zero] at hj0 hjtop
  have hn := flux_integral_nonneg (J := correctedCurrent f k η t) hD.1 hj0 hjtop (by
    intro a ha
    refine ⟨_, current_space hf hk η ht ha, ?_⟩
    rw [← add_sub_assoc, add_sub_cancel_left]
    exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (observation_pos hf hk ht.1 ha).le) ht.1.le) (sub_nonneg.mpr (hpoint a ha)))
  refine ⟨_,hn,(hD.2.add_const
    (offset f k - (1/100 - η) * entropyR (gammaDensity k))).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact (corrected_integral hf hk' η ⟨hs.1.le,hs.2.le⟩).2

/-- Lemma 7.1. Only interior times enter the pointwise bracket hypothesis.
Continuity supplies both endpoints of the comparison. We retain the dimension
and sign hypotheses of the statement, though the balance works without them. -/
theorem comparison (_hn : 1 ≤ n) (hf : Law f) (hk : 3 ≤ k) {η : ℝ} (_hη : 0 ≤ η)
    (hpoint : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a : ℝ, 0 < a →
      η * zValue (Observation.cond f k t a) (normWidth f k t a) ≤
        bracket (Observation.cond f k t a) (normWidth f k t a) k) :
    η * information f k 1 ≤ gap f - expectedGap f k := by
  let G := fun t => flow f k t - η * information f k t
  obtain ⟨hc,hi⟩ := path_continuity hf hk
  have hc' : ContinuousOn G (Icc 0 1) := hc.sub (continuousOn_const.mul hi)
  have hd (t : ℝ) (ht : t ∈ interior (Icc (0:ℝ) 1)) :
      DifferentiableAt ℝ G t ∧ 0 ≤ deriv G t := by
    rw [interior_Icc] at ht
    obtain ⟨d,hpos,hder⟩ := integrated_balance hf hk η ht (hpoint t ht)
    exact ⟨hder.differentiableAt,hder.deriv.symm ▸ hpos⟩
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hc'
    (fun t ht => (hd t ht).1.differentiableWithinAt) (fun t ht => (hd t ht).2)
  have h := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [G, flow_zero hf, information_zero hf, mul_zero, sub_zero,
    ObservationEnd.flow_one hf (show 1 ≤ k by omega), sub_nonneg] using h

end SharpSlicing.GeneralPath

end
