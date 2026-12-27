-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FluxMomentsKernel

@[expose] public section
noncomputable section

namespace SharpSlicing.FluxMoments

open MeasureTheory Filter Set Observation WidthMoments
open scoped Topology Matrix.Norms.Elementwise

variable {n k : ℕ} {f : Density n} {t a : ℝ}

/-! The pointwise scores of Section 7. The scalar centered moment uses the
same convention as each entry of Observation.moment. -/

variable {b v : Vec n → ℝ}

/-- Scalar analogue of an entry of the centered moment matrix. -/
def scalarMoment (g : Density n) (b v : Vec n → ℝ) :=
  avg g (fun x => b x * (v x - avg g v))

theorem scalarMoment_eq {g : Density n}
    (hb : Integrable (fun x => b x * g x)) (hbv : Integrable (fun x => b x * v x * g x)) :
    scalarMoment g b v = avg g (fun x => b x * v x) - avg g b * avg g v := by
  unfold scalarMoment avg
  simp only [mul_sub, sub_mul]
  simp_rw [mul_right_comm (b _) (∫ x, v x * g x) (g _)]
  rw [integral_sub hbv (hb.mul_const _), integral_mul_const]

theorem integrable_regular (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (hb : Regular f b) :
    Integrable (fun x => b x * Observation.cond f k t a x) := by
  simpa only [pow_zero, mul_one] using integrable_test hf hk ht ha hb 0

theorem hasDerivAt_matrix {A : ℝ → Mat n} {D : Mat n}
    (h : ∀ i j, HasDerivAt (fun u => A u i j) (D i j) a) :
    HasDerivAt A D a :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)

theorem hasDerivAt_entry {A : ℝ → Mat n} {D : Mat n}
    (h : HasDerivAt A D a) (i j : Fin n) :
    HasDerivAt (fun u => A u i j) (D i j) a := by
  change HasDerivAt (fun u : ℝ => (A u : Fin n → Fin n → ℝ)) (D : Fin n → Fin n → ℝ) a at h
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j

/-- Recover a derivative of a normalized scalar moment by the quotient rule. -/
theorem hasDerivAt_of_mul {p H : ℝ → ℝ} {p' J' : ℝ}
    (hp : HasDerivAt p p' a) (hJ : HasDerivAt (fun s => p s * H s) J' a) (h : p a ≠ 0) :
    HasDerivAt H ((J' - p' * H a) / p a) a := by
  have he : (J' - p' * H a) / p a = (J' * p a - p a * H a * p') / p a ^ 2 := by
    field_simp
  rw [he]
  apply (hJ.div hp h).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually_ne h] with s hs
  exact (mul_div_cancel_left₀ _ hs).symm

theorem hasDerivAt_weighted_a (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (hb : Regular f b) (m : ℕ) :
    HasDerivAt (fun s => observation f k t s *
      avg (Observation.cond f k t s) (fun x => b x * residual f t s x ^ m))
      (((k : ℝ) + m) * (observation f k t a *
        avg (Observation.cond f k t a)
          (fun x => b x * ((residual f t a x)⁻¹ * residual f t a x ^ m))) -
        observation f k t a * avg (Observation.cond f k t a)
          (fun x => b x * residual f t a x ^ m)) a := by
  have h := hasDerivAt_raw_a hf hk ht ha hb m
  rw [raw_eq hf hk ht ha] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with s hs
  exact (raw_eq hf hk ht hs b m).symm

theorem hasDerivAt_weighted_t (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (hb : Regular f b) (m : ℕ) :
    HasDerivAt (fun s => observation f k s a *
      avg (Observation.cond f k s a) (fun x => b x * residual f s a x ^ m))
      (-deriv (fun d => observation f k t d * avg (Observation.cond f k t d)
        (fun x => b x * potential f x * residual f t d x ^ m)) a) t := by
  have he : (fun d => observation f k t d * avg (Observation.cond f k t d)
      (fun x => b x * potential f x * residual f t d x ^ m)) =ᶠ[𝓝 a]
      raw f k (fun x => b x * potential f x) m t := by
    filter_upwards [Ioi_mem_nhds ha] with d hd
    exact (raw_eq hf hk ht hd _ m).symm
  rw [he.deriv_eq]
  apply (hasDerivAt_raw_t hf hk ht ha hb m).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (raw_eq hf hk hs ha b m).symm

theorem hasDerivAt_p_a (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (observation f k t) (observation f k t a *
      (k * avg (Observation.cond f k t a) (fun x => (residual f t a x)⁻¹) - 1)) a := by
  have h := hasDerivAt_raw_a hf hk ht ha (Regular.const f 1) 0
  have he : raw f k (fun _ => 1) 0 t = observation f k t := by
    funext d
    simp only [raw, pow_zero, one_mul, observation, avg, Observation.residual]
  rw [he] at h
  simp only [Nat.cast_zero, add_zero, pow_zero, mul_one, one_mul] at h
  convert h using 1
  ring

theorem hasDerivAt_log_p_a (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun s => Real.log (observation f k t s))
      (k * avg (Observation.cond f k t a) (fun x => (residual f t a x)⁻¹) - 1) a := by
  have hp := (observation_pos hf hk ht ha).ne'
  simpa only [mul_div_cancel_left₀ _ hp] using (hasDerivAt_p_a hf hk ht ha).log hp

theorem hasDerivAt_pM_a (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun s => observation f k t s * avg (Observation.cond f k t s) (potential f))
      (k * (observation f k t a * avg (Observation.cond f k t a)
        (fun x => potential f x * (residual f t a x)⁻¹)) -
        observation f k t a * avg (Observation.cond f k t a) (potential f)) a := by
  simpa only [Nat.cast_zero, add_zero, pow_zero, mul_one] using
    hasDerivAt_weighted_a hf hk ht ha (regular_potential f) 0

/-- First flux identity. -/
theorem hasDerivAt_p_t (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun s => observation f k s a)
      (-deriv (fun d => observation f k t d * avg (Observation.cond f k t d) (potential f)) a) t := by
  have he : (fun d => observation f k t d * avg (Observation.cond f k t d) (potential f))
      =ᶠ[𝓝 a] raw f k (potential f) 0 t := by
    filter_upwards [Ioi_mem_nhds ha] with d hd
    simpa only [pow_zero, mul_one] using (raw_eq hf hk ht hd (potential f) 0).symm
  rw [he.deriv_eq]
  have h := hasDerivAt_raw_t hf hk ht ha (Regular.const f 1) 0
  simp only [one_mul] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with s
  simp only [raw, pow_zero, one_mul, observation, avg, Observation.residual]

theorem hasDerivAt_avg_a (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (hb : Regular f b) :
    HasDerivAt (fun d => avg (Observation.cond f k t d) b)
      (k * scalarMoment (Observation.cond f k t a) b (fun x => (residual f t a x)⁻¹)) a := by
  have h := hasDerivAt_weighted_a hf hk ht ha hb 0
  simp only [Nat.cast_zero, add_zero, pow_zero, mul_one] at h
  have hp := (observation_pos hf hk ht ha).ne'
  rw [scalarMoment_eq (integrable_regular hf hk ht ha hb) (integrable_test_inv hf hk ht ha hb)]
  convert hasDerivAt_of_mul (hasDerivAt_p_a hf hk ht ha) h hp using 1
  field_simp
  ring

theorem hasDerivAt_M_a (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun d => avg (Observation.cond f k t d) (potential f))
      (k * scalarMoment (Observation.cond f k t a) (potential f)
        (fun x => (residual f t a x)⁻¹)) a :=
  hasDerivAt_avg_a hf hk ht ha (regular_potential f)

theorem hasDerivAt_C_a (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun d => cov (Observation.cond f k t d))
      ((k : ℝ) • moment (Observation.cond f k t a) (fun x => (residual f t a x)⁻¹)) a :=
  hasDerivAt_matrix fun i j => hasDerivAt_avg_a hf hk ht ha (regular_entry f i j)

private theorem inv_mul_sq (r : ℝ) : r⁻¹ * r^2 = r := by
  by_cases hr : r = 0
  · simp [hr]
  · field_simp

theorem hasDerivAt_pP_a (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (fun d => observation f k t d * widthSecond f k t d)
      (((k : ℝ) + 2) * (observation f k t a * widthMean f k t a) -
        observation f k t a * widthSecond f k t a) a := by
  simpa only [Nat.cast_ofNat, one_mul, inv_mul_sq, widthMean, widthSecond] using
    hasDerivAt_weighted_a hf hk ht ha (Regular.const f 1) 2

theorem hasDerivAt_P_a_explicit (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (widthSecond f k t)
      (((k : ℝ) + 2) * widthMean f k t a - k * widthSecond f k t a *
        avg (Observation.cond f k t a) (fun x => (residual f t a x)⁻¹)) a := by
  have hp := (observation_pos hf hk ht ha).ne'
  convert hasDerivAt_of_mul (hasDerivAt_p_a hf hk ht ha) (hasDerivAt_pP_a hf hk ht ha) hp using 1
  field_simp
  ring

theorem hasDerivAt_P_a (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (widthSecond f k t)
      (2 * widthMean f k t a + k * scalarMoment (Observation.cond f k t a)
        (fun x => residual f t a x ^ 2) (fun x => (residual f t a x)⁻¹)) a := by
  have hs (r : ℝ) : r^2 * r⁻¹ = r := by rw [mul_comm, inv_mul_sq]
  have h2 := integrable_test hf hk ht ha (Regular.const f 1) 2
  have h1 := integrable_test hf hk ht ha (Regular.const f 1) 1
  simp only [one_mul, pow_one] at h2 h1
  rw [scalarMoment_eq h2 (by simpa only [hs] using h1)]
  simp only [hs]
  convert hasDerivAt_P_a_explicit hf hk ht ha using 1
  unfold widthMean widthSecond
  ring

end SharpSlicing.FluxMoments

end
