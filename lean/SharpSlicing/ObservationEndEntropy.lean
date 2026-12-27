-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationEndGamma

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open SharpSlicing.Observation

namespace SharpSlicing.ObservationEnd

variable {n k : ℕ} {f : Density n} {a : ℝ}

theorem box_meas (k : ℕ) (r : ℝ) : MeasurableSet (box k r) := by
  have h : box k r = ⋂ i : Fin k, {y : Vec k | |y i| ≤ r} := by
    ext y
    simp [box]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

theorem box_volume (k : ℕ) (r : ℝ) : volume.real (box k r) = (2 * max r 0)^k := by
  have h := box_mass k r 1
  rw [integral_indicator_const _ (box_meas _ _), smul_eq_mul, mul_one, mul_one] at h
  exact h

theorem box_entropy (k : ℕ) {r : ℝ} (hr : 0 < r) :
    entropy (uniform (box k r)) = k * Real.log (2*r) := by
  have hv := box_volume k r
  rw [max_eq_left hr.le] at hv
  rw [Affine.entropy_uniform (box_meas _ _) (by rw [hv]; positivity), hv, Real.log_pow]

theorem section_support (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) {x : Vec n}
    (hx : cond f k 1 a x ≠ 0) : 0 < f x ∧ 0 < residual f 1 a x := by
  rw [cond_eq_section hf hk ha, sectionMass, sectionHeight] at hx
  constructor
  · by_contra h
    simp [h] at hx
  · by_contra h
    rw [max_eq_right (le_of_not_gt h), mul_zero, zero_pow (by omega : k ≠ 0), zero_mul] at hx
    exact hx rfl

theorem cond_formula (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) {x : Vec n}
    (hx : cond f k 1 a x ≠ 0) :
    cond f k 1 a x = (2 * residual f 1 a x)^k * (volume.real (fiber f k a))⁻¹ := by
  obtain ⟨hfx,hr⟩ := section_support hf hk ha hx
  rw [cond_eq_section hf hk ha, sectionMass, sectionHeight, ite_eq_left hfx, max_eq_left hr.le]

/-- Actual density of the vertical coordinates given x, on the support
of the horizontal marginal. -/
theorem vertical_conditional (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) {x : Vec n}
    (hx : cond f k 1 a x ≠ 0) :
    (fun y => uniform (fiber f k a) ((splitBlocks n k).symm (x,y)) / cond f k 1 a x) =
      uniform (box k (residual f 1 a x)) := by
  obtain ⟨hfx,hr⟩ := section_support hf hk ha hx
  have hv := (fiber_body hf hk ha).vol_pos
  funext y
  rw [section_eq, cond_formula hf hk ha hx, sectionHeight, ite_eq_left hfx, uniform,
    box_volume, max_eq_left hr.le]
  by_cases hy : y ∈ box k (residual f 1 a x)
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    field_simp
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_div]

theorem entropy_given_x (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) {x : Vec n}
    (hx : cond f k 1 a x ≠ 0) :
    entropy (fun y => uniform (fiber f k a) ((splitBlocks n k).symm (x,y)) / cond f k 1 a x) =
      k * Real.log (2 * residual f 1 a x) := by
  rw [vertical_conditional hf hk ha hx, box_entropy k (section_support hf hk ha hx).2]

/-- The entropy of a uniform fiber splits into the marginal entropy and
the average of the cube entropies, including the factor of two. -/
theorem fiber_entropy (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    entropy (uniform (fiber f k a)) = entropy (cond f k 1 a) +
      k * (Real.log 2 + avg (cond f k 1 a) (fun x => Real.log (residual f 1 a x))) := by
  let p := cond f k 1 a
  let c := k * Real.log 2 - Real.log (volume.real (fiber f k a))
  have hp : (∫ x, p x) = 1 := cond_mass hf hk ha
  have hi := Integrable.of_integral_ne_zero (hp.trans_ne one_ne_zero)
  have h (x : Vec n) : p x * Real.log (p x) =
      c * p x + k * (Real.log (residual f 1 a x) * p x) := by
    by_cases hx : p x = 0
    · simp [hx]
    have hr := (section_support hf hk ha hx).2
    have he : Real.log (p x) = (k:ℝ) * (Real.log 2 + Real.log (residual f 1 a x)) -
        Real.log (volume.real (fiber f k a)) := by
      rw [show p x = _ from cond_formula hf hk ha hx,
        Real.log_mul (by positivity) (inv_ne_zero (fiber_body hf hk ha).vol_pos.ne'),
        Real.log_pow, Real.log_mul (by norm_num) hr.ne', Real.log_inv, sub_eq_add_neg]
    rw [he]
    unfold c
    ring
  rw [(fiber_body hf hk ha).entropy_uniform]
  change _ = -(∫ x, p x * Real.log (p x)) + _
  simp_rw [h]
  rw [integral_add (hi.const_mul _) ((cond_log_residual_int hf hk a).const_mul _),
    integral_const_mul, hp, integral_const_mul]
  unfold c avg
  ring

theorem entropy_cond (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    entropy (cond f k 1 a) = Real.log (observation f k 1 a) -
      (avg (cond f k 1 a) (fun x => Real.log (f x)) +
       avg (cond f k 1 a) (fun x => Real.log (gammaDensity k (residual f 1 a x)))) := by
  let p := cond f k 1 a
  have hp : (∫ x, p x) = 1 := cond_mass hf hk ha
  have hi := Integrable.of_integral_ne_zero (hp.trans_ne one_ne_zero)
  have he (x : Vec n) : p x * Real.log (p x) =
      Real.log (f x) * p x + Real.log (gammaDensity k (residual f 1 a x)) * p x -
      Real.log (observation f k 1 a) * p x := by
    by_cases hx : p x = 0
    · simp [hx]
    have hj : gammaDensity k (residual f 1 a x) * f x ≠ 0 :=
      fun h => hx (by change gammaDensity k (residual f 1 a x) * f x / _ = 0
                      rw [h, zero_div])
    have hlog : Real.log (p x) = Real.log (gammaDensity k (residual f 1 a x)) +
        Real.log (f x) - Real.log (observation f k 1 a) := by
      change Real.log (gammaDensity k (residual f 1 a x) * f x / _) = _
      rw [Real.log_div hj (density_one_pos hf hk ha).ne',
        Real.log_mul (left_ne_zero_of_mul hj) (right_ne_zero_of_mul hj)]
    rw [hlog]
    ring
  have hif : Integrable (fun x => Real.log (f x) * f x) := by
    simpa only [mul_comm] using hf.integrable_entropy
  change -(∫ x, p x * Real.log (p x)) = _
  simp_rw [he]
  have his : Integrable (fun x => Real.log (f x) * p x +
      Real.log (gammaDensity k (residual f 1 a x)) * p x) :=
    (cond_int_horizontal hf k a hif).add (cond_log_gamma_int hf k a)
  rw [integral_sub his (hi.const_mul _), integral_add (cond_int_horizontal hf k a hif)
        (cond_log_gamma_int hf k a), integral_const_mul, hp]
  unfold avg
  ring

/-- Entropy chain rule for the noisy potential at time one. -/
theorem entropy_chain (hf : Law f) (hk : 1 ≤ k) :
    IntegrableOn (fun a => entropy (cond f k 1 a) * observation f k 1 a) (Ioi 0) ∧
    (∫ a in Ioi (0:ℝ), entropy (cond f k 1 a) * observation f k 1 a) =
      entropy f - information f k 1 := by
  let F := fun a => avg (cond f k 1 a) (fun x => Real.log (f x)) * observation f k 1 a
  let G := fun a => avg (cond f k 1 a) (fun x =>
    Real.log (gammaDensity k (residual f 1 a x))) * observation f k 1 a
  let D := fun a => observation f k 1 a * Real.log (observation f k 1 a)
  have hd : IntegrableOn D (Ioi 0) := density_entropy_int hf hk
  have hfi : Integrable (fun x => Real.log (f x) * f x) := by
    simpa only [mul_comm] using hf.integrable_entropy
  have hgi : Integrable (fun r => Real.log (gammaDensity k r) * gammaDensity k r) := by
    simpa only [mul_comm] using gamma_entropy_int k
  have hF : IntegrableOn F (Ioi 0) ∧ (∫ a in Ioi (0:ℝ), F a) = -entropy f := by
    simpa only [F, entropy, avg, neg_neg, mul_comm] using
      transfer_horizontal hf hk hf.upper.measurable.log hfi
  have hG : IntegrableOn G (Ioi 0) ∧ (∫ a in Ioi (0:ℝ), G a) = -entropyR (gammaDensity k) := by
    simpa only [G, entropyR, neg_neg, mul_comm] using
      transfer_residual hf hk (gamma_meas k).log hgi
  have hD : (∫ a in Ioi (0:ℝ), D a) = -entropyR (observation f k 1) := by
    rw [← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero,
      entropyR, neg_neg]
    intro a ha
    simp only [D, density_zero_neg hf k (lt_of_not_ge ha), zero_mul]
  have he : EqOn (fun a => entropy (cond f k 1 a) * observation f k 1 a)
      (fun a => D a - (F a + G a)) (Ioi 0) := by
    intro a ha
    dsimp only [F, G, D]
    rw [entropy_cond hf hk ha]
    ring
  have hs : IntegrableOn (fun a => F a + G a) (Ioi 0) := hF.1.add hG.1
  refine ⟨(hd.sub hs).congr_fun he.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_sub hd hs,
    integral_add hF.1 hG.1, hF.2, hG.2, hD, information]
  ring

theorem expected_fiber_entropy (hf : Law f) (hk : 1 ≤ k) :
    IntegrableOn (fun a => entropy (uniform (fiber f k a)) * observation f k 1 a) (Ioi 0) ∧
    (∫ a in Ioi (0:ℝ), entropy (uniform (fiber f k a)) * observation f k 1 a) =
      entropy f - information f k 1 +
        k * (Real.log 2 + ∫ r, Real.log r * gammaDensity k r) := by
  obtain ⟨hc,hce⟩ := entropy_chain hf hk
  obtain ⟨hr,hre⟩ := transfer_residual hf hk Real.measurable_log (gamma_log_int hk)
  have hd : IntegrableOn (observation f k 1) (Ioi 0) := (density_int hf k).integrableOn
  let S := fun a => Real.log 2 * observation f k 1 a +
    avg (cond f k 1 a) (fun x => Real.log (residual f 1 a x)) * observation f k 1 a
  have hs : IntegrableOn S (Ioi 0) := (hd.const_mul _).add hr
  have he : EqOn (fun a => entropy (uniform (fiber f k a)) * observation f k 1 a)
      (fun a => entropy (cond f k 1 a) * observation f k 1 a + k * S a) (Ioi 0) := by
    intro a ha
    dsimp only [S]
    rw [fiber_entropy hf hk ha]
    ring
  refine ⟨(hc.add (hs.const_mul _)).congr_fun he.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_add hc (hs.const_mul _), hce,
    integral_const_mul, show (∫ a in Ioi (0:ℝ), S a) = _ from
      integral_add (hd.const_mul (Real.log 2)) hr, integral_const_mul, hre,
    observation_mass hf k zero_le_one, mul_one]

end SharpSlicing.ObservationEnd

end
