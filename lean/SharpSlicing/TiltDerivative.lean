-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ} {f : Density n}

private lemma rpow_le_rpow_half_add_rpow_two {a t : ℝ} (ha : 0 ≤ a)
    (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 2) :
    a ^ t ≤ a ^ (1 / 2 : ℝ) + a ^ (2 : ℝ) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have ht0 : t ≠ 0 := by linarith
    have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
    have htwo : (2 : ℝ) ≠ 0 := by norm_num
    rw [Real.zero_rpow ht0, Real.zero_rpow hhalf, Real.zero_rpow htwo]
    norm_num
  · rcases le_total a 1 with ha1 | ha1
    · have h1 : a ^ t ≤ a ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge ha_pos ha1 ht1
      have h2 : 0 ≤ a ^ (2 : ℝ) := Real.rpow_nonneg ha_pos.le 2
      linarith
    · have h1 : a ^ t ≤ a ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ha1 ht2
      have h2 : 0 ≤ a ^ (1 / 2 : ℝ) := Real.rpow_nonneg ha_pos.le (1 / 2)
      linarith

private lemma hasDerivAt_const_rpow_of_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => a ^ u) (Real.log a * a ^ t) t := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hzero : (fun u : ℝ => (0 : ℝ) ^ u) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact Real.zero_rpow (ne_of_gt hu)
    have hd : HasDerivAt (fun u : ℝ => (0 : ℝ) ^ u) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero
    rw [Real.log_zero, zero_mul]
    exact hd
  · have h1 : HasDerivAt (fun u : ℝ => Real.log a * u) (Real.log a * 1) t :=
      (hasDerivAt_id t).const_mul (Real.log a)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (Real.log a * u))
        (Real.exp (Real.log a * t) * (Real.log a * 1)) t :=
      (Real.hasDerivAt_exp (Real.log a * t)).comp t h1
    have h3 : (fun u : ℝ => a ^ u) = fun u : ℝ => Real.exp (Real.log a * u) :=
      funext fun u => Real.rpow_def_of_pos ha_pos u
    have h4 : Real.exp (Real.log a * t) * (Real.log a * 1) = Real.log a * a ^ t := by
      rw [mul_one, mul_comm, ← Real.rpow_def_of_pos ha_pos t]
    rw [h3, ← h4]
    exact h2

theorem tilt_derivative (hf : Law f) (Y : Vec n → ℝ) (hY : Measurable Y)
    (h0 : Integrable (fun x => Y x * f x))
    (h1 : Integrable (fun x => |Y x| * |Real.log (f x)| *
      (f x ^ (1/2 : ℝ) + f x ^ (2:ℝ)))) :
    HasDerivAt (fun t : ℝ => ∫ x, Y x * f x ^ t)
      (∫ x, Y x * Real.log (f x) * f x) 1 := by
  have hf_meas : Measurable f := hf.upper.measurable
  let F : ℝ → Vec n → ℝ := fun t x => Y x * f x ^ t
  let F' : ℝ → Vec n → ℝ := fun t x => Y x * Real.log (f x) * f x ^ t
  let s : Set ℝ := Ioo (1 / 2 : ℝ) 2
  let bound : Vec n → ℝ := fun x =>
    |Y x| * |Real.log (f x)| * (f x ^ (1 / 2 : ℝ) + f x ^ (2 : ℝ))
  have hs : s ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hF_meas : ∀ᶠ t in 𝓝 (1 : ℝ), AEStronglyMeasurable (F t) volume := by
    filter_upwards [hs] with t ht
    rcases ht with ⟨ht1, _⟩
    have ht0 : 0 ≤ t := by linarith
    exact (hY.mul ((Real.continuous_rpow_const ht0).measurable.comp hf_meas)).aestronglyMeasurable
  have hF_int : Integrable (F 1) volume := by
    simpa [F, Real.rpow_one] using h0
  have hF'_meas : AEStronglyMeasurable (F' 1) volume := by
    have h : Measurable (fun x => Y x * Real.log (f x) * f x) :=
      (hY.mul (Real.measurable_log.comp hf_meas)).mul hf_meas
    simpa only [F', Real.rpow_one] using h.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, ∀ t ∈ s, ‖F' t x‖ ≤ bound x := by
    refine Eventually.of_forall fun x t ht => ?_
    rcases ht with ⟨ht1, ht2⟩
    simp only [F', bound, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (hf.nonneg x) t)]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_half_add_rpow_two (hf.nonneg x) ht1.le ht2.le)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h_diff : ∀ᵐ x ∂volume, ∀ t ∈ s, HasDerivAt (F · x) (F' t x) t := by
    refine Eventually.of_forall fun x t ht => ?_
    rcases ht with ⟨ht1, _⟩
    have ht_pos : 0 < t := by linarith
    have hd := (hasDerivAt_const_rpow_of_nonneg (hf.nonneg x) ht_pos).const_mul (Y x)
    simpa only [F, F', mul_assoc] using hd
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    hs hF_meas hF_int hF'_meas h_bound h1 h_diff).2
  simpa only [F, F', Real.rpow_one] using hmain

end SharpSlicing

end
