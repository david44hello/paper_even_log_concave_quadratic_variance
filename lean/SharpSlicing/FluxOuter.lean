-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FluxBalance
public import SharpSlicing.FluxEstimate
public import SharpSlicing.ScalarFluxBounds

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Observation

open ObservationContinuity ScalarFluxBounds WidthMoments
open scoped Matrix.Norms.Elementwise

variable {n k : ℕ} {f : Density n} {t a : ℝ}

theorem cost_bound (hf : Law f) (hk : 3 ≤ k) {l : ℝ} (hl : 0 < l) :
    ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ t ∈ Ioo l 1, ∀ a : ℝ, 0 < a → ‖deriv (fun s => cost f k s a) t‖ ≤ B a := by
  obtain ⟨L,hL,hlogs⟩ := log_bounds hf (show 1 ≤ k by omega)
  obtain ⟨D,hD,hbound⟩ := derivative_bounds hf hk hl
  let E := (1+k:ℝ) * scaleC n k l + D * n
  have hE : 0 ≤ E := by have := scaleC_nonneg n k hl; unfold E; positivity
  let C := fluxConstant k (L+1) D E
  have hC : 0 ≤ C := by
    unfold C fluxConstant
    have : (0:ℝ) < 2 - 1/100 := by norm_num
    positivity
  obtain ⟨B,hi,hb⟩ := growth_majorant hf (show 0 < k by omega) 1 hC
  refine ⟨B,hi,?_⟩
  intro t ht a ha
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨hl.trans ht.1,ht.2⟩
  have ht'' : t ∈ Icc (0:ℝ) 1 := ⟨ht'.1.le,ht'.2.le⟩
  have hp := observation_pos hf hk ht'.1 ha
  obtain ⟨hd,hP⟩ := hbound ht.1.le ht.2.le ha
  have htr := trace_time_bound hf hk ⟨ht'.1,ht'.2.le⟩ ha hl ht.1.le hd
  obtain ⟨h1,h2,h3⟩ := hlogs t ht'' a ha
  have hs := one_le_scale ha
  have hb' := hb t ht'' a ha
  rw [pow_zero,div_one,pow_one] at hb'
  rw [(FluxBalance.hasDerivAt_cost_t hf hk ht' ha).deriv,Real.norm_eq_abs]
  apply le_trans _ hb'
  let p := observation f k t a
  have he : C * (1+a) * logScale a * p = C * (((1+a)*p)*logScale a) := by ring
  rw [he]
  apply flux_abs k hs (mul_nonneg (by positivity) hp.le) hD.le hE
  · rwa [← mul_assoc]
  · exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [h1,hs])
  · linarith only [h2,hs]
  · linarith only [h3,hs]
  · exact htr
  · rw [abs_mul,abs_of_pos hp,mul_comm p,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hP hp.le

theorem current_bound (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, ∀ a : ℝ, 0 < a →
    ‖current f k t a‖ ≤ C * ((1+a)^1 * logScale a * observation f k t a) := by
  obtain ⟨L,hL,hlogs⟩ := log_bounds hf (show 1 ≤ k by omega)
  let D := 1/t
  let E := scaleC n k t + D*n
  have hD : 0 ≤ D := div_nonneg zero_le_one ht.1.le
  have hE : 0 ≤ E := add_nonneg (scaleC_nonneg n k ht.1) (by positivity)
  refine ⟨fluxConstant k L D E,?_⟩
  intro a ha
  have hp := observation_pos hf hk ht.1 ha
  have hs := one_le_scale ha
  have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
  obtain ⟨h1,h2,h3⟩ := hlogs t ⟨ht.1.le,ht.2.le⟩ a ha
  have hM := abs_M_le hf hk ht.1 ha
  have hB := abs_B_div_P_le hf hk ht.1 ha
  have hsmall : a/t ≤ D * (1+a) := by
    unfold D
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (by linarith) ht.1.le
  have htr := (trace_constants hf hk ht' ha ht.1 le_rfl).1
  let g := Observation.cond f k t a
  have htrace : |((cov g)⁻¹ * moment g (potential f)).trace| ≤ E*(1+a) := by
    rw [trace_B hf hk ht' ha]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact (add_le_add htr (mul_le_mul_of_nonneg_right (hM.trans hsmall)
      (Nat.cast_nonneg (α := ℝ) n))).trans_eq (by unfold E; ring)
  dsimp only [current]
  rw [Real.norm_eq_abs,pow_one,mul_right_comm (1+a) (logScale a)]
  apply flux_abs k hs (mul_nonneg (by positivity) hp.le) hD hE _ h1 h2 h3
  · rw [Matrix.mul_smul, Matrix.trace_smul,smul_eq_mul,abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left htrace hp.le).trans_eq (by ring)
  · rw [mul_div_assoc,abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (hB.trans hsmall) hp.le).trans_eq (by ring)
  · rw [abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (hM.trans hsmall) hp.le).trans_eq (by ring)

theorem current_limits (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (current f k t) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (current f k t) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := current_bound hf hk ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hk' : 1 ≤ k := by omega
  have h0 := (weighted_tendsto_zero hf hk' ht' 1).const_mul C
  have htop := (weighted_tendsto_atTop hf hk' ht' 1).const_mul C
  rw [mul_zero] at h0 htop
  exact ⟨squeeze_zero_norm' (Eventually.mono self_mem_nhdsWithin (fun a ha => h a ha)) h0,
    squeeze_zero_norm' ((eventually_gt_atTop 0).mono h) htop⟩

end Observation

end SharpSlicing

end
