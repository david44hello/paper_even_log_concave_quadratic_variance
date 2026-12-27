-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Zero

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ}

/-- Choose an observation at least as good as the average. No compactness or maximizer
of the gain is required. -/
theorem choose_observation (p g : ℝ → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hm : (∫ x in Ioi (0:ℝ), p x) = 1)
    (hg : IntegrableOn (fun x => g x * p x) (Ioi (0:ℝ))) :
    ∃ a : ℝ, 0 < a ∧ g a ≤ ∫ x in Ioi (0:ℝ), g x * p x := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let c := ∫ x, g x * p x ∂μ
  have hi : Integrable p μ := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  by_contra! hall
  have hle : (fun x => c * p x) ≤ᵐ[μ] (fun x => g x * p x) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    exact mul_le_mul_of_nonneg_right (hall x hx).le (hp x)
  have he : (∫ x, c * p x ∂μ) = ∫ x, g x * p x ∂μ := by
    rw [integral_const_mul, show (∫ x, p x ∂μ) = 1 from hm, mul_one]
  have heq := (integral_eq_iff_of_ae_le (hi.const_mul c) hg hle).mp he
  have hz : p =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [heq, ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))]
      with x hx hx0
    exact (mul_eq_mul_right_iff.mp hx).resolve_left (hall x hx0).ne
  have hzero := integral_congr_ae hz
  rw [integral_zero] at hzero
  exact one_ne_zero (hm.symm.trans hzero)

/-- For high variance the information term alone controls the normalized mean. -/
theorem high_variance {m v N : ℝ} (hN : 1 ≤ N) (hm : 0 ≤ m) (hmn : m ≤ N)
    (hv : m/64 ≤ v) : m/N ≤ 65 * Real.log (1+v) := by
  have hv0 : 0 ≤ v := by linarith
  have hn : 0 < N := by linarith
  have hh : 0 < 1+v := by positivity
  have hlog : v/(1+v) ≤ Real.log (1+v) := by
    convert Real.one_sub_inv_le_log_of_pos hh using 1
    field_simp
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 65))
  rw [← mul_div_assoc, div_le_div_iff₀ hn hh]
  nlinarith [mul_le_mul_of_nonneg_right hmn hv0]

def gainConstant (a : ℝ) := min (a / 6600) (1/8)

/-- The dimension budget and the two gains needed at the end of Theorem 6.1. -/
theorem choose_gain {m v N a : ℝ} (hN : 1 ≤ N) (hm : 0 ≤ m) (hmn : m ≤ N)
    (hv : 0 ≤ v) (ha : 0 < a) (S : Set ℝ)
    (hinf : ∃ x ∈ S, a * Real.log (1+v) / 100 ≤ x)
    (hlow : v ≤ m/64 → ∃ y ∈ S, m/(N+3) ≤ y) :
    ∃ x ∈ S, gainConstant a * (m/N + Real.log (1+v)) ≤ x := by
  obtain ⟨x,hx,hix⟩ := hinf
  have hl : 0 ≤ Real.log (1+v) := Real.log_nonneg (by linarith)
  have hc : 0 < gainConstant a := lt_min (by positivity) (by norm_num)
  have hca : gainConstant a ≤ a/6600 := min_le_left _ _
  rcases le_total (m/64) v with hlarge | hsmall
  · refine ⟨x,hx,le_trans ?_ hix⟩
    have h := high_variance hN hm hmn hlarge
    nlinarith [mul_le_mul_of_nonneg_left h hc.le, mul_le_mul_of_nonneg_right hca hl]
  · obtain ⟨y,hy,hiy⟩ := hlow hsmall
    have hpos : 0 < N := by linarith
    have hmean : m/N ≤ 4 * (m/(N+3)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hpos (by positivity)]
      nlinarith
    have hc8 : gainConstant a ≤ 1/8 := min_le_right _ _
    have hm0 : 0 ≤ m/N := by positivity
    have hm2 : gainConstant a * (m/N) ≤ y/2 := by
      linarith [mul_le_mul_of_nonneg_right hc8 hm0]
    have hl2 : gainConstant a * Real.log (1+v) ≤ x/2 := by
      nlinarith [mul_le_mul_of_nonneg_right hca hl]
    rcases le_total x y with h | h
    · exact ⟨y,hy,by linarith⟩
    · exact ⟨x,hx,by linarith⟩

theorem positive_gain {n : ℕ} (hn : 1 ≤ n) {f : Density n} (hf : Law f)
    (hnu : ¬ UniformLaw f) :
    0 < meanV f / n + Real.log (1 + varV f) := by
  exact add_pos_of_pos_of_nonneg
    (div_pos (hf.mean_pos hnu) (Nat.cast_pos.mpr hn))
    (Real.log_nonneg (by linarith [hf.var_nonneg]))

end SharpSlicing

end
