-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationContinuity
public import SharpSlicing.SignalEntropy

@[expose] public section
noncomputable section

open MeasureTheory InformationTheory

namespace SharpSlicing.Mutual

open Signal (weighted prob_weighted integral_weighted integrable_weighted gamma_meas
  gamma_nonneg gamma_le_one HasMean)

/-! Section 6. The input is X with potential V, or U = V(X) with the
identity function. The common proof uses only that the image of the
input law under the signal function is the law of U. In particular,
it requires no density for U. -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {v : α → ℝ}
  {n k : ℕ} {f : Density n} {t : ℝ}

def noise (k : ℕ) : Measure ℝ := weighted volume (gammaDensity k)

instance prob_noise (k : ℕ) : IsProbabilityMeasure (noise k) :=
  prob_weighted (gamma_meas _) (gamma_nonneg _) (gamma_mass _)

def observe (v : α → ℝ) (t : ℝ) (z : α × ℝ) : α × ℝ := (z.1, z.2 + t * v z.1)

/-- Law of the input and the observation R + t v(input). -/
def joint (μ : Measure α) (v : α → ℝ) (k : ℕ) (t : ℝ) : Measure (α × ℝ) :=
  (μ.prod (noise k)).map (observe v t)

def jointX (f : Density n) (k : ℕ) (t : ℝ) :=
  joint (densityMeasure f) (potential f) k t

def jointU (f : Density n) (k : ℕ) (t : ℝ) :=
  joint (Signal.input f) id k t

/-- At the endpoint used in Section 10 this is the existing signal model. -/
theorem jointU_eleven_one (f : Density n) : jointU f 11 1 = Signal.joint (Signal.input f) := by
  have he : observe (id : ℝ → ℝ) 1 = Signal.observe := by
    funext z
    simp [observe, Signal.observe, add_comm]
  unfold jointU joint
  rw [he]
  rfl

/-- The conditional density of the observation given the first coordinate. -/
def kernel (v : α → ℝ) (k : ℕ) (t : ℝ) (z : α × ℝ) : ℝ :=
  gammaDensity k (z.2 - t * v z.1)

theorem observe_meas (hv : Measurable v) (t : ℝ) : Measurable (observe v t) :=
  measurable_fst.prodMk (measurable_snd.add (measurable_const.mul (hv.comp measurable_fst)))

/-- Both joint laws use the same observation. Passing from X to U changes
only the first coordinate. -/
theorem map_jointX (hf : Law f) (k : ℕ) (t : ℝ) :
    (jointX f k t).map (Prod.map (potential f) id) = jointU f k t := by
  have hv := ObservationEnd.potential_meas hf
  have hm : Measurable (Prod.map (potential f) (id : ℝ → ℝ)) :=
    (hv.comp measurable_fst).prodMk measurable_snd
  have he := Measure.map_prod_map (densityMeasure f) (noise k) hv measurable_id
  rw [Measure.map_id] at he
  unfold jointX jointU joint Signal.input
  rw [he, Measure.map_map hm (observe_meas hv t),
    Measure.map_map (observe_meas measurable_id t) hm]
  rfl

theorem kernel_meas (hv : Measurable v) (k : ℕ) (t : ℝ) : Measurable (kernel v k t) :=
  (gamma_meas _).comp (measurable_snd.sub (measurable_const.mul (hv.comp measurable_fst)))

theorem fst_joint (μ : Measure α) (hv : Measurable v) (k : ℕ) (t : ℝ) :
    (joint μ v k t).map Prod.fst = μ := by
  rw [joint, Measure.map_map measurable_fst (observe_meas hv t)]
  change (μ.prod (noise k)).map Prod.fst = μ
  simp

/-- Translation preserves the reference measure on each observation fibre. -/
theorem joint_density (μ : Measure α) [SFinite μ] (hv : Measurable v)
    (k : ℕ) (t : ℝ) :
    joint μ v k t = weighted (μ.prod volume) (kernel v k t) := by
  have hs : MeasurePreserving (observe v t) (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (g := fun x r => r + t * v x)
      (measurable_snd.add (measurable_const.mul (hv.comp measurable_fst)))
      (ae_of_all _ fun x => (measurePreserving_add_right volume (t * v x)).map_eq)
  have hm := (kernel_meas hv k t).ennreal_ofReal
  unfold joint noise weighted
  rw [prod_withDensity_right (gamma_meas k).ennreal_ofReal]
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ hs.measurable, lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun z : α × ℝ => ENNReal.ofReal (gammaDensity k z.2)) from
      (gamma_meas k).ennreal_ofReal.comp measurable_snd)
    (show Measurable (fun z => φ (observe v t z)) from hφ.comp hs.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hm hφ]
  conv_rhs => rw [← hs.map_eq, lintegral_map (hm.mul hφ) hs.measurable]
  simp only [Pi.mul_apply, observe, kernel, add_sub_cancel_right]

/-- The same mixture formula applies to any realization of the law of U. -/
theorem integral_kernel (hf : Law f) (hv : Measurable v) (hlaw : μ.map v = Signal.input f)
    (k : ℕ) (t a : ℝ) :
    (∫ x, kernel v k t (x,a) ∂μ) = observation f k t a := by
  have hm : Measurable (fun u : ℝ => gammaDensity k (a - t * u)) :=
    (gamma_meas k).comp (measurable_const.sub (measurable_const.mul measurable_id))
  have h := Signal.integral_input hf hm
  rw [← hlaw, integral_map hv.aemeasurable hm.aestronglyMeasurable] at h
  exact h

instance prob_joint (μ : Measure α) [IsProbabilityMeasure μ] (v : α → ℝ) (k : ℕ) (t : ℝ) :
    IsProbabilityMeasure (joint μ v k t) := by
  unfold joint
  infer_instance

section SignalLaw

variable [IsProbabilityMeasure μ]

theorem snd_joint (hf : Law f) (hv : Measurable v) (hlaw : μ.map v = Signal.input f)
    (hk : 1 ≤ k) (t : ℝ) :
    (joint μ v k t).map Prod.snd = weighted volume (observation f k t) := by
  have hm := kernel_meas hv k t
  have hd := ObservationContinuity.density_meas hf hk t
  rw [joint_density μ hv]
  unfold weighted
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hs : Measurable (fun z : α × ℝ => φ z.2) := hφ.comp measurable_snd
  rw [lintegral_map hφ measurable_snd,
    lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hs,
    lintegral_withDensity_eq_lintegral_mul _ hd.ennreal_ofReal hφ,
    lintegral_prod_symm' _ (hm.ennreal_ofReal.mul hs)]
  refine lintegral_congr fun a => ?_
  have ha : Measurable (fun x => kernel v k t (x,a)) :=
    hm.comp (measurable_id.prodMk measurable_const)
  have hi : Integrable (fun x => kernel v k t (x,a)) μ := by
    refine (integrable_const (μ := μ) (1:ℝ)).mono' ha.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ kernel v k t (x,a) from gamma_nonneg _ _)]
      exact gamma_le_one _ _
  simp only [Pi.mul_apply]
  rw [← integral_kernel hf hv hlaw k t a, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => gamma_nonneg _ _), lintegral_mul_const _ ha.ennreal_ofReal]

/-- A logarithm integrated against its own law has mean minus the entropy. -/
private theorem log_mean {p : ℝ → ℝ} (hm : Measurable p) (hp : ∀ r, 0 ≤ p r)
    (hi : Integrable (fun r => p r * Real.log (p r))) :
    HasMean (weighted volume p) (fun r => Real.log (p r)) (-entropyR p) := by
  constructor
  · rw [integrable_weighted hm hp]
    simpa only [mul_comm] using hi
  · rw [integral_weighted hm hp, entropyR, neg_neg]
    simp only [mul_comm]

theorem log_kernel_joint (μ : Measure α) [IsProbabilityMeasure μ] (hv : Measurable v)
    (k : ℕ) (t : ℝ) :
    HasMean (joint μ v k t) (fun z => Real.log (kernel v k t z))
      (-entropyR (gammaDensity k)) := by
  have h : HasMean (noise k) (fun r => Real.log (gammaDensity k r))
      (-entropyR (gammaDensity k)) :=
    log_mean (gamma_meas k) (gamma_nonneg k) (ObservationEnd.gamma_entropy_int k)
  apply Signal.HasMean.map (observe_meas hv t) (kernel_meas hv k t).log
  simpa only [observe, kernel, add_sub_cancel_right] using h.snd μ

private theorem obs_nonneg (hf : Law f) (k : ℕ) (t a : ℝ) : 0 ≤ observation f k t a :=
  integral_nonneg fun x => mul_nonneg (gamma_nonneg _ _) (hf.nonneg x)

theorem log_observation_joint (hf : Law f) (hv : Measurable v)
    (hlaw : μ.map v = Signal.input f) (hk : 1 ≤ k) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasMean (joint μ v k t) (fun z => Real.log (observation f k t z.2))
      (-entropyR (observation f k t)) := by
  have hd := ObservationContinuity.density_meas hf hk t
  have h : HasMean ((joint μ v k t).map Prod.snd)
      (fun a => Real.log (observation f k t a)) (-entropyR (observation f k t)) := by
    rw [snd_joint hf hv hlaw hk]
    exact log_mean hd (obs_nonneg hf k t)
      (ObservationContinuity.integrable_terms hf hk ht).1
  have hm := hd.log.aestronglyMeasurable (μ := (joint μ v k t).map Prod.snd)
  exact ⟨(integrable_map_measure hm measurable_snd.aemeasurable).mp h.int,
    (integral_map measurable_snd.aemeasurable hm).symm.trans h.eq⟩

/-- Positivity of the observation density is needed only almost surely
under its own marginal, even when the potential has atoms. -/
theorem joint_llr (hf : Law f) (hv : Measurable v) (hlaw : μ.map v = Signal.input f)
    (hk : 1 ≤ k) (t : ℝ) :
    let P := joint μ v k t
    let Q := (P.map Prod.fst).prod (P.map Prod.snd)
    P ≪ Q ∧ llr P Q =ᵐ[P]
      fun z => Real.log (kernel v k t z) - Real.log (observation f k t z.2) := by
  have hd := ObservationContinuity.density_meas hf hk t
  have hq : ∀ᵐ a ∂(joint μ v k t).map Prod.snd, 0 < observation f k t a := by
    rw [snd_joint hf hv hlaw hk]
    exact Signal.pos_weighted _ hd
  have hp := ae_of_ae_map measurable_snd.aemeasurable hq
  have he : ((joint μ v k t).map Prod.fst).prod ((joint μ v k t).map Prod.snd) =
      weighted (μ.prod volume) (fun z => observation f k t z.2) := by
    rw [fst_joint μ hv, snd_joint hf hv hlaw hk, weighted,
      prod_withDensity_right hd.ennreal_ofReal]
    rfl
  have : IsProbabilityMeasure (weighted (μ.prod volume) (fun z => observation f k t z.2)) := by
    rw [← he]
    infer_instance
  dsimp only
  rw [he]
  rw [joint_density μ hv] at hp ⊢
  exact Signal.weighted_llr (kernel_meas hv k t) (hd.comp measurable_snd)
    (fun _ => obs_nonneg hf k t _) hp

/-- The expectation of the log-likelihood ratio is h(A_t) − h(R).
Both logarithms in this subtraction are absolutely integrable. -/
theorem llr_mean (hf : Law f) (hv : Measurable v) (hlaw : μ.map v = Signal.input f)
    (hk : 1 ≤ k) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let P := joint μ v k t
    HasMean P (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) (information f k t) := by
  have he := (joint_llr hf hv hlaw hk t).2
  have hp := log_kernel_joint μ hv k t
  have hq := log_observation_joint hf hv hlaw hk ht
  refine ⟨(hp.int.sub hq.int).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub hp.int hq.int, hp.eq, hq.eq, information]
  ring

theorem information_eq_klDiv_of_map (hf : Law f) (hv : Measurable v)
    (hlaw : μ.map v = Signal.input f) (hk : 1 ≤ k) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let P := joint μ v k t
    let Q := (P.map Prod.fst).prod (P.map Prod.snd)
    information f k t = (klDiv P Q).toReal ∧ klDiv P Q ≠ ⊤ := by
  have hac := (joint_llr hf hv hlaw hk t).1
  have h := llr_mean hf hv hlaw hk ht
  refine ⟨?_, klDiv_ne_top hac h.int⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  exact h.eq.symm

end SignalLaw

/-- Section 6, I(X; A_t) = h(A_t) − h(R), with finite relative entropy. -/
theorem information_eq_klDiv_X (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let P := jointX f k t
    let Q := (P.map Prod.fst).prod (P.map Prod.snd)
    information f k t = (klDiv P Q).toReal ∧ klDiv P Q ≠ ⊤ := by
  have : IsProbabilityMeasure (densityMeasure f) :=
    prob_weighted hf.upper.measurable hf.nonneg hf.mass
  exact information_eq_klDiv_of_map (μ := densityMeasure f) hf
    (ObservationEnd.potential_meas hf) rfl hk ht

/-- Section 6, I(U; A_t) = h(A_t) − h(R), with finite relative entropy. -/
theorem information_eq_klDiv_U (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let P := jointU f k t
    let Q := (P.map Prod.fst).prod (P.map Prod.snd)
    information f k t = (klDiv P Q).toReal ∧ klDiv P Q ≠ ⊤ := by
  have := Signal.prob_input hf
  exact information_eq_klDiv_of_map (μ := Signal.input f) hf measurable_id
    Measure.map_id hk ht

/-- The rewrite form of `Signal.information_eq_klDiv` for the whole path. -/
theorem information_eq_klDiv (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let P := jointU f k t
    information f k t = (klDiv P ((P.map Prod.fst).prod (P.map Prod.snd))).toReal :=
  (information_eq_klDiv_U hf hk ht).1

theorem information_nonneg (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ information f k t := by
  rw [information_eq_klDiv hf hk ht]
  exact ENNReal.toReal_nonneg

/-- Both mutual informations in Section 6 agree in the extended nonnegative
reals, where an infinite relative entropy could not be lost by conversion. -/
theorem klDiv_joint_marginals (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let P := jointX f k t
    let S := jointU f k t
    klDiv P ((P.map Prod.fst).prod (P.map Prod.snd)) = ENNReal.ofReal (information f k t) ∧
    klDiv S ((S.map Prod.fst).prod (S.map Prod.snd)) = ENNReal.ofReal (information f k t) := by
  obtain ⟨hx, hxf⟩ := information_eq_klDiv_X hf hk ht
  obtain ⟨hu, huf⟩ := information_eq_klDiv_U hf hk ht
  constructor
  · rw [hx, ENNReal.ofReal_toReal hxf]
  · rw [hu, ENNReal.ofReal_toReal huf]

end SharpSlicing.Mutual

end
