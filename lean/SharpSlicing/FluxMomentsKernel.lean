-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.WidthConditional

@[expose] public section
noncomputable section

namespace SharpSlicing.FluxMoments

open MeasureTheory Filter Set Observation WidthMoments
open scoped Topology Matrix.Norms.Elementwise

variable {n k : ℕ} {f : Density n} {t a : ℝ}

/-! Local differentiation of the unnormalized integrals in Section 7.
The residual is allowed to be zero or negative. In particular no statement
about the measure of a level set of the potential is needed. -/

private def weight (k m : ℕ) (r : ℝ) := r^m * gammaDensity k r

private def lowerWeight (k m : ℕ) (r : ℝ) := r⁻¹ * weight k m r

private def weightD (k m : ℕ) (r : ℝ) :=
  ((k : ℝ) + m) * lowerWeight k m r - weight k m r

private theorem weight_eq (hk : 3 ≤ k) (m : ℕ) (r : ℝ) :
    weight k m r = 1 / Real.Gamma ((k : ℝ) + 1) * max 0 r ^ (k+m) * Real.exp (-r) := by
  rcases le_or_gt 0 r with hr | hr
  · simp only [weight, gammaDensity, ProbabilityTheory.gammaPDFReal, hr, ite_true,
      max_eq_right hr, add_sub_cancel_right, Real.rpow_natCast, Real.one_rpow,
      one_mul, pow_add]
    ring
  · simp [weight, gammaDensity, ProbabilityTheory.gammaPDFReal, not_le.mpr hr,
      max_eq_left hr.le, zero_pow (by omega : k + m ≠ 0)]

private theorem weight_zero (hk : 3 ≤ k) (m : ℕ) {r : ℝ} (hr : r ≤ 0) :
    weight k m r = 0 := by
  simp [weight_eq hk, max_eq_left hr, zero_pow (by omega : k + m ≠ 0)]

private theorem weight_cont (hk : 3 ≤ k) (m : ℕ) : Continuous (weight k m) := by
  rw [funext (weight_eq hk m)]
  fun_prop

private theorem lowerWeight_cont (hk : 3 ≤ k) (m : ℕ) : Continuous (lowerWeight k m) := by
  have he : lowerWeight k m = fun r =>
      1 / Real.Gamma ((k : ℝ) + 1) * max 0 r ^ (k+m-1) * Real.exp (-r) := by
    funext r
    rcases le_or_gt r 0 with hr | hr
    · simp [lowerWeight, weight_zero hk m hr, max_eq_left hr, zero_pow (by omega : k+m-1 ≠ 0)]
    · have hp : r^(k+m) = r^(k+m-1) * r := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k+m)]
      rw [lowerWeight, weight_eq hk, max_eq_right hr.le, hp]
      field_simp
  rw [he]
  fun_prop

private theorem weightD_cont (hk : 3 ≤ k) (m : ℕ) : Continuous (weightD k m) :=
  (continuous_const.mul (lowerWeight_cont hk m)).sub (weight_cont hk m)

private theorem weightD_zero (hk : 3 ≤ k) (m : ℕ) {r : ℝ} (hr : r ≤ 0) :
    weightD k m r = 0 := by simp [weightD, lowerWeight, weight_zero hk m hr]

private theorem hasDerivAt_weight (hk : 3 ≤ k) (m : ℕ) (r : ℝ) :
    HasDerivAt (weight k m) (weightD k m r) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [weightD_zero hk m hr.le]
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hr] with s hs
    exact weight_zero hk m (le_of_lt hs)
  · rw [weightD_zero hk m le_rfl, hasDerivAt_iff_tendsto_slope]
    have h := (lowerWeight_cont hk m).continuousAt (x := 0)
    have ht : Tendsto (lowerWeight k m) (𝓝[≠] 0) (𝓝 0) := by
      simpa [lowerWeight] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    apply ht.congr'
    filter_upwards with s
    simp [slope_def_field, weight_zero hk m (le_refl (0 : ℝ)), lowerWeight, div_eq_inv_mul]
  · let c := 1 / Real.Gamma ((k : ℝ) + 1)
    have hd := (((hasDerivAt_id' r).pow (k+m)).const_mul c).mul
      (hasDerivAt_id' r).neg.exp
    have hp : r^(k+m) = r^(k+m-1) * r := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k+m)]
    have he : weightD k m r =
        c * (↑(k+m) * r^(k+m-1) * 1) * Real.exp (-r) +
        c * r^(k+m) * (Real.exp (-r) * -1) := by
      rw [weightD, lowerWeight, weight_eq hk, max_eq_right hr.le, hp, Nat.cast_add]
      unfold c
      field_simp
      ring
    rw [he]
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [weight_eq hk, max_eq_right (le_of_lt hs)]
    rfl

/-- Test factors continuous in the position and the potential jointly.
The potential itself need only be measurable. -/
def Regular (f : Density n) (b : Vec n → ℝ) : Prop :=
  ∃ B : Vec n × ℝ → ℝ, Continuous B ∧ ∀ x, b x = B (x, potential f x)

variable {b v : Vec n → ℝ}

theorem Regular.const (f : Density n) (c : ℝ) : Regular f (fun _ => c) :=
  ⟨fun _ => c, continuous_const, fun _ => rfl⟩

theorem regular_potential (f : Density n) : Regular f (potential f) :=
  ⟨Prod.snd, continuous_snd, fun _ => rfl⟩

theorem regular_entry (f : Density n) (i j : Fin n) : Regular f (fun x => x i * x j) :=
  ⟨fun p => p.1 i * p.1 j, by fun_prop, fun _ => rfl⟩

theorem Regular.mul (hb : Regular f b) (hv : Regular f v) :
    Regular f (fun x => b x * v x) := by
  obtain ⟨B, hB, eB⟩ := hb
  obtain ⟨V, hV, eV⟩ := hv
  exact ⟨fun p => B p * V p, hB.mul hV, fun x => by simp only [eB, eV]⟩

theorem Regular.neg (hb : Regular f b) : Regular f (fun x => -b x) := by
  obtain ⟨B, hB, eB⟩ := hb
  exact ⟨fun p => -B p, hB.neg, fun x => by simp only [eB]⟩

theorem Regular.measurable (hb : Regular f b) (hf : Law f) : Measurable b := by
  obtain ⟨B, hB, eB⟩ := hb
  rw [funext eB]
  have hV : Measurable (potential f) := measurable_const.sub hf.upper.measurable.log
  exact hB.measurable.comp (measurable_id.prodMk hV)

private def integrand (f : Density n) (b : Vec n → ℝ) (W : ℝ → ℝ) (t a : ℝ) (x : Vec n) :=
  b x * W (residual f t a x) * f x

private theorem meas_integrand (hf : Law f) (hb : Regular f b) {W : ℝ → ℝ}
    (hW : Continuous W) (t a : ℝ) : Measurable (integrand f b W t a) := by
  have hV : Measurable (potential f) := measurable_const.sub hf.upper.measurable.log
  have hR : Measurable (residual f t a) := measurable_const.sub (measurable_const.mul hV)
  exact ((hb.measurable hf).mul (hW.measurable.comp hR)).mul hf.upper.measurable

/-- A single compact set bounds the three arguments of the test throughout a
parameter rectangle bounded away from time zero. -/
private theorem bound_integrand (hf : Law f) (hb : Regular f b) {W : ℝ → ℝ}
    (hW : Continuous W) (hz : ∀ r, r ≤ 0 → W r = 0) (ht : 0 < t) (ha : 0 < a) :
    ∃ C : ℝ, ∀ s d : ℝ, t ≤ s → d ≤ a → ∀ x,
      ‖integrand f b W s d x‖ ≤ C * f x := by
  obtain ⟨B, hB, eB⟩ := hb
  have hcomp := ((hf.sublevel_body (div_pos ha ht)).compact.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := a/t))).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := a))
  have hc : Continuous (fun p : (Vec n × ℝ) × ℝ => B p.1 * W p.2) :=
    (hB.comp continuous_fst).mul (hW.comp continuous_snd)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, fun s d hs hd x => ?_⟩
  unfold integrand
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  rcases le_or_gt (residual f s d x) 0 with hr | hr
  · rw [hz _ hr, mul_zero, zero_mul, norm_zero]
    exact mul_nonneg (le_max_right _ _) hx.le
  have hV := hf.potential_nonneg hx
  have hU : potential f x ≤ a/t := by
    rw [le_div_iff₀ ht, mul_comm]
    exact (mul_le_mul_of_nonneg_right hs hV).trans ((sub_pos.mp hr).le.trans hd)
  have hR : residual f s d x ≤ a :=
    (sub_le_self _ (mul_nonneg (ht.le.trans hs) hV)).trans hd
  rw [norm_mul, Real.norm_of_nonneg hx.le, eB]
  exact mul_le_mul_of_nonneg_right ((hC ((x, potential f x), residual f s d x)
    ⟨⟨⟨hx, hU⟩, hV, hU⟩, hr.le, hR⟩).trans (le_max_left _ _)) hx.le

private theorem int_integrand (hf : Law f) (hb : Regular f b) {W : ℝ → ℝ}
    (hW : Continuous W) (hz : ∀ r, r ≤ 0 → W r = 0) (ht : 0 < t) (ha : 0 < a) :
    Integrable (integrand f b W t a) := by
  obtain ⟨C, hC⟩ := bound_integrand hf hb hW hz ht ha
  exact (hf.int.const_mul C).mono' (meas_integrand hf hb hW t a).aestronglyMeasurable
    (ae_of_all _ (hC t a le_rfl le_rfl))

/-- Unnormalized moment with spatial factor b and residual power m. -/
def raw (f : Density n) (k : ℕ) (b : Vec n → ℝ) (m : ℕ) (t a : ℝ) :=
  ∫ x, b x * (residual f t a x ^ m * gammaDensity k (residual f t a x)) * f x

private def rawD (f : Density n) (k : ℕ) (b : Vec n → ℝ) (m : ℕ) (t a : ℝ) :=
  ∫ x, integrand f b (weightD k m) t a x

private theorem hasDerivAt_raw_path (hf : Law f) (hk : 3 ≤ k)
    (hb : Regular f b) (hv : Regular f v) (m : ℕ)
    {T A : ℝ → ℝ} {u : ℝ} (ht : 0 < T u) (ha : 0 < A u)
    (hT : ContinuousAt T u) (hA : ContinuousAt A u)
    (hd : ∀ s x, HasDerivAt (fun y => residual f (T y) (A y) x) (v x) s) :
    HasDerivAt (fun s => raw f k b m (T s) (A s))
      (rawD f k (fun x => b x * v x) m (T u) (A u)) u := by
  let F (s : ℝ) := integrand f b (weight k m) (T s) (A s)
  let D (s : ℝ) := integrand f (fun x => b x * v x) (weightD k m) (T s) (A s)
  obtain ⟨C, hC⟩ := bound_integrand hf (hb.mul hv) (weightD_cont hk m)
    (fun _ => weightD_zero hk m) (half_pos ht) (show 0 < A u + 1 by positivity)
  have hs : {s | T u / 2 < T s ∧ A s < A u + 1} ∈ 𝓝 u :=
    inter_mem (hT.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self ht)))
      (hA.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) hs
    (Eventually.of_forall fun s =>
      (meas_integrand hf hb (weight_cont hk m) _ _).aestronglyMeasurable)
    (int_integrand hf hb (weight_cont hk m) (fun _ => weight_zero hk m) ht ha)
    (meas_integrand hf (hb.mul hv) (weightD_cont hk m) _ _).aestronglyMeasurable
    (ae_of_all _ fun x s hs => hC _ _ hs.1.le hs.2.le x)
    (hf.int.const_mul C) (ae_of_all _ fun x s _ => ?_)).2
  have d := (((hasDerivAt_weight hk m _).comp s (hd s x)).const_mul (b x)).mul_const (f x)
  simpa only [F, D, integrand, Function.comp_def, mul_comm (v x), mul_assoc] using d

private theorem hasDerivAt_rawD (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (hb : Regular f b) (m : ℕ) :
    HasDerivAt (raw f k b m t) (rawD f k b m t a) a := by
  have h := hasDerivAt_raw_path hf hk hb (Regular.const f 1) m
    (T := fun _ => t) (A := id) (u := a) ht ha continuousAt_const continuousAt_id
    (fun s x => (hasDerivAt_id' s).sub_const (t * potential f x))
  simpa only [mul_one, id] using h

/-- Transport in t gives the negative observation derivative with one extra
potential factor, including for powers of the moving residual. -/
theorem hasDerivAt_raw_t (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (hb : Regular f b) (m : ℕ) :
    HasDerivAt (fun s => raw f k b m s a)
      (-deriv (raw f k (fun x => b x * potential f x) m t) a) t := by
  rw [(hasDerivAt_rawD hf hk ht ha (hb.mul (regular_potential f)) m).deriv]
  have h := hasDerivAt_raw_path hf hk hb (regular_potential f).neg m
    (T := id) (A := fun _ => a) (u := t) ht ha continuousAt_id continuousAt_const
    (fun s x => by
      simpa only [one_mul, Observation.residual, id] using
        ((hasDerivAt_id' s).mul_const (potential f x)).const_sub a)
  simpa only [id, rawD, integrand, mul_neg, neg_mul, integral_neg] using h

theorem raw_eq (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (b : Vec n → ℝ) (m : ℕ) :
    raw f k b m t a = observation f k t a *
      avg (Observation.cond f k t a) (fun x => b x * residual f t a x ^ m) := by
  simp only [raw, avg, Observation.cond, Observation.residual, ← mul_div_assoc, mul_assoc,
    integral_div]
  exact (mul_div_cancel_left₀ _ (observation_pos hf hk ht ha).ne').symm

private theorem int_lower (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (hb : Regular f b) (m : ℕ) :
    Integrable (integrand f b (lowerWeight k m) t a) :=
  int_integrand hf hb (lowerWeight_cont hk m)
    (fun r hr => by simp [lowerWeight, weight_zero hk m hr]) ht ha

theorem integrable_test (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (hb : Regular f b) (m : ℕ) :
    Integrable (fun x => b x * residual f t a x ^ m * Observation.cond f k t a x) := by
  simpa only [integrand, weight, Observation.residual, Observation.cond, mul_assoc, mul_div_assoc] using
    (int_integrand hf hb (weight_cont hk m) (fun _ => weight_zero hk m) ht ha).div_const
      (observation f k t a)

theorem integrable_test_inv (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (hb : Regular f b) :
    Integrable (fun x => b x * (residual f t a x)⁻¹ * Observation.cond f k t a x) := by
  simpa only [integrand, lowerWeight, weight, pow_zero, one_mul, Observation.residual, Observation.cond,
    mul_assoc, mul_div_assoc] using (int_lower hf hk ht ha hb 0).div_const (observation f k t a)

/-- The observation score before dividing by the observation density. -/
theorem hasDerivAt_raw_a (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (hb : Regular f b) (m : ℕ) :
    HasDerivAt (raw f k b m t)
      (((k : ℝ) + m) * (observation f k t a *
        avg (Observation.cond f k t a)
          (fun x => b x * ((residual f t a x)⁻¹ * residual f t a x ^ m))) -
        raw f k b m t a) a := by
  have he : (∫ x, integrand f b (lowerWeight k m) t a x) =
      observation f k t a * avg (Observation.cond f k t a)
        (fun x => b x * ((residual f t a x)⁻¹ * residual f t a x ^ m)) := by
    simp only [integrand, lowerWeight, weight, avg, Observation.cond, Observation.residual,
      ← mul_div_assoc, mul_assoc, integral_div]
    exact (mul_div_cancel_left₀ _ (observation_pos hf hk ht ha).ne').symm
  rw [← he, ← integral_const_mul]
  change HasDerivAt _ (_ - ∫ x, integrand f b (weight k m) t a x) a
  rw [← integral_sub ((int_lower hf hk ht ha hb m).const_mul _)
    (int_integrand hf hb (weight_cont hk m) (fun _ => weight_zero hk m) ht ha)]
  convert hasDerivAt_rawD hf hk ht ha hb m using 1
  unfold rawD
  apply integral_congr_ae
  filter_upwards with x
  unfold integrand weightD
  ring

end SharpSlicing.FluxMoments

end
