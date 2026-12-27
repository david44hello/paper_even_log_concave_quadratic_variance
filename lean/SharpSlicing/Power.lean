-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ} {f : Density n}

theorem law_power (hf : Law f) {t : ℝ} (ht : 0 < t) :
    0 < (∫ x, f x ^ t) ∧ Law (powerLaw f t) := by
  have hconv : Convex ℝ {x | 0 < f x} := hf.concave.1
  have hlog := hf.concave.2
  have hf_int : Integrable f :=
    Integrable.of_integral_ne_zero (by rw [hf.mass]; exact one_ne_zero)
  have h_exists_pos : ∃ x, 0 < f x := by
    by_contra h
    have h0 : ∀ x, f x = 0 := fun x =>
      le_antisymm (not_lt.mp fun hx => h ⟨x, hx⟩) (hf.nonneg x)
    have hm := hf.mass
    simp [h0] at hm
  have hmid : ∀ x : Vec n, (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := fun x => by
    rw [smul_neg, add_neg_cancel]
  have hf0_pos : 0 < f 0 := by
    rcases h_exists_pos with ⟨x₀, hx₀⟩
    have hneg₀ : 0 < f (-x₀) := by rw [hf.even]; exact hx₀
    have h := hconv hx₀ hneg₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid x₀] at h
    exact h
  have hf_le_zero : ∀ x, f x ≤ f 0 := by
    intro x
    rcases (hf.nonneg x).eq_or_lt with hfx0 | hfx
    · rw [← hfx0]
      exact hf0_pos.le
    · have hneg : 0 < f (-x) := by rw [hf.even]; exact hfx
      have hlog_le : Real.log (f x) ≤ Real.log (f 0) := by
        have h := hlog hfx hneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        dsimp only at h
        rw [hmid x, hf.even x] at h
        simp only [smul_eq_mul] at h
        linarith
      rw [← Real.exp_log hfx, ← Real.exp_log hf0_pos]
      exact Real.exp_le_exp.mpr hlog_le
  have hcont : Continuous (fun y : ℝ => y ^ t) :=
    continuous_id.rpow_const fun _ => Or.inr ht.le
  have hft_meas : AEStronglyMeasurable (fun x => f x ^ t) :=
    hcont.comp_aestronglyMeasurable hf_int.aestronglyMeasurable
  have hft_int : Integrable (fun x => f x ^ t) := by
    rcases le_total t 1 with ht1 | ht1
    · have hdom_int : Integrable (fun x => f 0 ^ (t - 1) * f (t • x)) :=
        (hf_int.comp_smul ht.ne').const_mul (f 0 ^ (t - 1))
      refine hdom_int.mono' hft_meas (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf.nonneg x) t)]
      rcases (hf.nonneg x).eq_or_lt with hfx0 | hfx
      · rw [← hfx0, Real.zero_rpow ht.ne']
        exact mul_nonneg (Real.rpow_nonneg hf0_pos.le _) (hf.nonneg _)
      · have hpt : t • x + (1 - t) • (0 : Vec n) = t • x := by
          rw [smul_zero, add_zero]
        have hfx_t : 0 < f (t • x) := by
          have h := hconv hfx hf0_pos ht.le (sub_nonneg.mpr ht1) (by ring)
          rw [hpt] at h
          exact h
        have hlog_t : Real.log (f x) * t ≤ Real.log (f 0) * (t - 1) + Real.log (f (t • x)) := by
          have h := hlog hfx hf0_pos ht.le (sub_nonneg.mpr ht1) (by ring)
          rw [hpt] at h
          simp only [smul_eq_mul] at h
          linarith
        rw [Real.rpow_def_of_pos hfx t, Real.rpow_def_of_pos hf0_pos (t - 1),
          ← Real.exp_log hfx_t, ← Real.exp_add]
        exact Real.exp_le_exp.mpr hlog_t
    · have hdom_int : Integrable (fun x => f 0 ^ (t - 1) * f x) :=
        hf_int.const_mul (f 0 ^ (t - 1))
      refine hdom_int.mono' hft_meas (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf.nonneg x) t)]
      rcases (hf.nonneg x).eq_or_lt with hfx0 | hfx
      · rw [← hfx0, Real.zero_rpow ht.ne', mul_zero]
      · calc f x ^ t = f x ^ ((t - 1) + 1) := by rw [sub_add_cancel]
          _ = f x ^ (t - 1) * f x ^ (1 : ℝ) := Real.rpow_add hfx (t - 1) 1
          _ = f x ^ (t - 1) * f x := by rw [Real.rpow_one]
          _ ≤ f 0 ^ (t - 1) * f x :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hf.nonneg x) (hf_le_zero x) (sub_nonneg.mpr ht1))
              (hf.nonneg x)
  have hsupp : Function.support (fun x => f x ^ t) = Function.support f := by
    ext x
    simp only [Function.mem_support]
    constructor
    · intro h hfx
      exact h (by rw [hfx, Real.zero_rpow ht.ne'])
    · intro h
      exact (Real.rpow_pos_of_pos ((hf.nonneg x).lt_of_ne' h) t).ne'
  have hZ_pos : 0 < ∫ x, f x ^ t := by
    rw [integral_pos_iff_support_of_nonneg (fun x => Real.rpow_nonneg (hf.nonneg x) t) hft_int,
      hsupp, ← integral_pos_iff_support_of_nonneg hf.nonneg hf_int, hf.mass]
    exact zero_lt_one
  refine ⟨hZ_pos, ?_⟩
  refine
    { nonneg := fun x => div_nonneg (Real.rpow_nonneg (hf.nonneg x) t) hZ_pos.le
      upper := ?_
      even := fun x => by simp only [powerLaw, hf.even]
      concave := ?_
      mass := by
        dsimp only [powerLaw]
        rw [integral_div, div_self hZ_pos.ne'] }
  · intro x y hy
    dsimp only [powerLaw] at hy ⊢
    have hft : f x ^ t < y * ∫ u, f u ^ t := (div_lt_iff₀ hZ_pos).mp hy
    have hc : 0 < y * ∫ u, f u ^ t :=
      lt_of_le_of_lt (Real.rpow_nonneg (hf.nonneg x) t) hft
    have hfx : f x < (y * ∫ u, f u ^ t) ^ t⁻¹ := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (hf.nonneg x) t) hft (inv_pos.mpr ht)
      rwa [← Real.rpow_mul (hf.nonneg x), mul_inv_cancel₀ ht.ne', Real.rpow_one] at h1
    filter_upwards [hf.upper x ((y * ∫ u, f u ^ t) ^ t⁻¹) hfx] with z hz
    refine (div_lt_iff₀ hZ_pos).mpr ?_
    have h2 := Real.rpow_lt_rpow (hf.nonneg z) hz ht
    rwa [← Real.rpow_mul hc.le, inv_mul_cancel₀ ht.ne', Real.rpow_one] at h2
  · have hpos_set : {x | 0 < powerLaw f t x} = {x | 0 < f x} := by
      ext x
      simp only [mem_ofPred_eq, powerLaw, lt_div_iff₀ hZ_pos, zero_mul]
      constructor
      · intro h
        by_contra hfx
        have h0 : f x = 0 := le_antisymm (not_lt.mp hfx) (hf.nonneg x)
        rw [h0, Real.zero_rpow ht.ne'] at h
        exact lt_irrefl 0 h
      · intro h
        exact Real.rpow_pos_of_pos h t
    rw [hpos_set]
    refine ⟨hconv, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy : 0 < f (a • x + b • y) := hconv hx hy ha hb hab
    have hlog_pow : ∀ u, 0 < f u →
        Real.log (powerLaw f t u) = t * Real.log (f u) - Real.log (∫ v, f v ^ t) := fun u hu => by
      dsimp only [powerLaw]
      rw [Real.log_div (Real.rpow_pos_of_pos hu t).ne' hZ_pos.ne', Real.log_rpow hu]
    dsimp only
    rw [hlog_pow x hx, hlog_pow y hy, hlog_pow (a • x + b • y) hxy]
    have hlog_ineq := hlog hx hy ha hb hab
    simp only [smul_eq_mul] at hlog_ineq ⊢
    have hmul := mul_le_mul_of_nonneg_left hlog_ineq ht.le
    have hlin : a * (t * Real.log (f x) - Real.log (∫ v, f v ^ t)) +
        b * (t * Real.log (f y) - Real.log (∫ v, f v ^ t)) =
        t * (a * Real.log (f x) + b * Real.log (f y)) -
        (a + b) * Real.log (∫ v, f v ^ t) := by
      ring
    rw [hlin, hab, one_mul]
    exact sub_le_sub_right hmul _

end SharpSlicing

end
