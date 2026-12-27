-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

private lemma pointwise_hellinger_bound (p q g t : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (2 * t) * ((p - q) * g) ≤
      2 * ((p + q) * g ^ 2) + t ^ 2 * (Real.sqrt p - Real.sqrt q) ^ 2 := by
  have hp_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  have hq_sq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  have h_sum_sq (a b : ℝ) : 2 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 = (a - b) ^ 2 := by
    ring
  have h_diff_nonneg : 0 ≤ 2 * (p + q) - (Real.sqrt p + Real.sqrt q) ^ 2 := by
    have h_eq := h_sum_sq (Real.sqrt p) (Real.sqrt q)
    rw [hp_sq, hq_sq] at h_eq
    rw [h_eq]
    exact sq_nonneg (Real.sqrt p - Real.sqrt q)
  have h_poly (a b : ℝ) :
      2 * ((a ^ 2 + b ^ 2) * g ^ 2) + t ^ 2 * (a - b) ^ 2 -
          (2 * t) * ((a ^ 2 - b ^ 2) * g) =
        (g * (a + b) - t * (a - b)) ^ 2 +
          g ^ 2 * (2 * (a ^ 2 + b ^ 2) - (a + b) ^ 2) := by
    ring
  have h_id := h_poly (Real.sqrt p) (Real.sqrt q)
  rw [hp_sq, hq_sq] at h_id
  have h_sq1 : 0 ≤ (g * (Real.sqrt p + Real.sqrt q) - t * (Real.sqrt p - Real.sqrt q)) ^ 2 :=
    sq_nonneg _
  have h_sq2 : 0 ≤ g ^ 2 * (2 * (p + q) - (Real.sqrt p + Real.sqrt q) ^ 2) :=
    mul_nonneg (sq_nonneg g) h_diff_nonneg
  rw [← sub_nonneg, h_id]
  exact add_nonneg h_sq1 h_sq2

private lemma integral_hellinger_linear_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q g : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (h1 : Integrable (fun x => (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) μ)
    (h2 : Integrable (fun x => (p x + q x) * g x ^ 2) μ)
    (h3 : Integrable (fun x => (p x - q x) * g x) μ)
    (t : ℝ) :
    (2 * t) * (∫ x, (p x - q x) * g x ∂μ) ≤
      (2 * ∫ x, (p x + q x) * g x ^ 2 ∂μ) +
        t ^ 2 * (∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ) := by
  have h_lhs_int : Integrable (fun x => (2 * t) * ((p x - q x) * g x)) μ :=
    h3.const_mul (2 * t)
  have h_rhs1_int : Integrable (fun x => 2 * ((p x + q x) * g x ^ 2)) μ :=
    h2.const_mul 2
  have h_rhs2_int : Integrable (fun x => t ^ 2 * (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) μ :=
    h1.const_mul (t ^ 2)
  have h_rhs_int :
      Integrable
        (fun x =>
          2 * ((p x + q x) * g x ^ 2) +
            t ^ 2 * (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) μ :=
    h_rhs1_int.add h_rhs2_int
  calc (2 * t) * (∫ x, (p x - q x) * g x ∂μ)
      = ∫ x, (2 * t) * ((p x - q x) * g x) ∂μ := by
        rw [integral_const_mul]
    _ ≤ ∫ x, 2 * ((p x + q x) * g x ^ 2) +
          t ^ 2 * (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ :=
        integral_mono h_lhs_int h_rhs_int
          (fun x => pointwise_hellinger_bound (p x) (q x) (g x) t (hp x) (hq x))
    _ = (∫ x, 2 * ((p x + q x) * g x ^ 2) ∂μ) +
          (∫ x, t ^ 2 * (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ) :=
        integral_add h_rhs1_int h_rhs2_int
    _ = (2 * ∫ x, (p x + q x) * g x ^ 2 ∂μ) +
          t ^ 2 * (∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ) := by
        rw [integral_const_mul, integral_const_mul]

private lemma quadratic_hellinger_bound (M B H : ℝ) (hH : 0 ≤ H)
    (hquad : ∀ t : ℝ, (2 * t) * M ≤ B + t ^ 2 * H) :
    M ^ 2 ≤ B * H := by
  by_cases hH0 : H = 0
  · have hM0 : M = 0 := by
      by_contra hM
      have h2M : 2 * M ≠ 0 := mul_ne_zero two_ne_zero hM
      have ht := hquad ((B + 1) / (2 * M))
      have h_lhs : (2 * ((B + 1) / (2 * M))) * M = B + 1 := by
        calc (2 * ((B + 1) / (2 * M))) * M
            = (B + 1) / (2 * M) * (2 * M) := by ring
          _ = B + 1 := div_mul_cancel₀ (B + 1) h2M
      have h_rhs : B + ((B + 1) / (2 * M)) ^ 2 * H = B := by
        rw [hH0, mul_zero, add_zero]
      rw [h_lhs, h_rhs] at ht
      linarith
    have h_zero : M ^ 2 = B * H := by
      rw [hM0, hH0]
      ring
    exact le_of_eq h_zero
  · have ht := mul_le_mul_of_nonneg_right (hquad (M / H)) hH
    have h_lhs : ((2 * (M / H)) * M) * H = 2 * M ^ 2 := by
      calc ((2 * (M / H)) * M) * H
          = 2 * M * (M / H * H) := by ring
        _ = 2 * M * M := by rw [div_mul_cancel₀ M hH0]
        _ = 2 * M ^ 2 := by ring
    have h_rhs : (B + (M / H) ^ 2 * H) * H = B * H + M ^ 2 := by
      calc (B + (M / H) ^ 2 * H) * H
          = B * H + (M / H * H) ^ 2 := by ring
        _ = B * H + M ^ 2 := by rw [div_mul_cancel₀ M hH0]
    rw [h_lhs, h_rhs] at ht
    linarith

theorem hellinger_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q g : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (h1 : Integrable (fun x => (Real.sqrt (p x) - Real.sqrt (q x))^2) μ)
    (h2 : Integrable (fun x => (p x + q x)*g x^2) μ)
    (h3 : Integrable (fun x => (p x - q x)*g x) μ) :
    (∫ x, (p x - q x)*g x ∂μ)^2 ≤
    (2 * ∫ x, (p x + q x)*g x^2 ∂μ) *
      (∫ x, (Real.sqrt (p x) - Real.sqrt (q x))^2 ∂μ) := by
  have hH : 0 ≤ ∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg (Real.sqrt (p x) - Real.sqrt (q x)))
  exact quadratic_hellinger_bound
    (∫ x, (p x - q x) * g x ∂μ)
    (2 * ∫ x, (p x + q x) * g x ^ 2 ∂μ)
    (∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ)
    hH
    (integral_hellinger_linear_bound μ p q g hp hq h1 h2 h3)

end SharpSlicing

end
