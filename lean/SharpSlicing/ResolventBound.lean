-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

private lemma param_bounds_and_u {u x : ℝ}
    (hu : 0 ≤ u) (hupper : u ≤ 8 / 11)
    (hx : x = 2 * (1 + Real.sqrt (1 - 11 * u / 8)) / 21) :
    2 / 21 ≤ x ∧ x ≤ 4 / 21 ∧ u = (168 * x - 882 * x ^ 2) / 11 := by
  have hs0 : 0 ≤ Real.sqrt (1 - 11 * u / 8) := Real.sqrt_nonneg (1 - 11 * u / 8)
  have hs1 : Real.sqrt (1 - 11 * u / 8) ≤ 1 := by
    have h := Real.sqrt_le_sqrt (by linarith : 1 - 11 * u / 8 ≤ 1)
    rwa [Real.sqrt_one] at h
  have hsq : Real.sqrt (1 - 11 * u / 8) ^ 2 = 1 - 11 * u / 8 :=
    Real.sq_sqrt (by linarith)
  have hsx : Real.sqrt (1 - 11 * u / 8) = 21 * x / 2 - 1 := by linarith
  rw [hsx] at hsq
  have hexp : (21 * x / 2 - 1) ^ 2 = 441 * x ^ 2 / 4 - 21 * x + 1 := by ring
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma linear_comb_bound {u p q c v K : ℝ}
    (hp1 : p ≤ 1) (hc : 1 - p ≤ c)
    (hK : K ≤ 1 - p - q + u / 6 + 3 * v / 2)
    (hv : 5 * v / 2 ≤ (K - c ^ 2) / 4 + v + q - 4 * q ^ 2) :
    3 / 4 * (K - c ^ 2) ≤ p - p ^ 2 + u / 6 - 4 * q ^ 2 := by
  have hsq : (1 - p) ^ 2 ≤ c ^ 2 := by
    have h1 : 0 ≤ c - (1 - p) := by linarith
    have h2 : 0 ≤ c + (1 - p) := by linarith
    have hmul : 0 ≤ (c - (1 - p)) * (c + (1 - p)) := mul_nonneg h1 h2
    have hid : (c - (1 - p)) * (c + (1 - p)) = c ^ 2 - (1 - p) ^ 2 := by ring
    linarith
  have hexp : (1 - p) ^ 2 = 1 - 2 * p + p ^ 2 := by ring
  linarith

private lemma linear_q_lower {p q x : ℝ}
    (hxpos : 0 < x) (hpqx : p ^ 2 ≤ 3 * q * x) :
    x ≤ 3 * q + 2 * (x - p) := by
  by_contra h
  have hlt : 3 * q + 2 * (x - p) < x := not_le.mp h
  have hpos : 0 < x * (x - (3 * q + 2 * (x - p))) := mul_pos hxpos (by linarith)
  have hsq : 0 ≤ (x - p) ^ 2 := sq_nonneg (x - p)
  have hid : x * (x - (3 * q + 2 * (x - p))) = -(x - p) ^ 2 - (3 * q * x - p ^ 2) := by ring
  linarith

private lemma quad_q_bound {p q x : ℝ}
    (hq : 0 ≤ q) (hpx : p ≤ x) (hxpos : 0 < x)
    (hlin : x ≤ 3 * q + 2 * (x - p)) :
    x ^ 2 - 9 * q ^ 2 ≤ 4 * x * (x - p) := by
  by_cases h3q : x < 3 * q
  · have h1 : 0 ≤ (3 * q - x) * (x + 3 * q) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ 4 * x * (x - p) := mul_nonneg (by linarith) (by linarith)
    have hid : (3 * q - x) * (x + 3 * q) = 9 * q ^ 2 - x ^ 2 := by ring
    linarith
  · have hle : 3 * q ≤ x := not_lt.mp h3q
    have h1 : 0 ≤ (x + 3 * q) * (2 * (x - p) - (x - 3 * q)) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ 2 * (x - p) * (2 * x - (x + 3 * q)) :=
      mul_nonneg (by linarith) (by linarith)
    have hid : 4 * x * (x - p) - (x ^ 2 - 9 * q ^ 2) =
        (x + 3 * q) * (2 * (x - p) - (x - 3 * q)) +
        2 * (x - p) * (2 * x - (x + 3 * q)) := by ring
    linarith

private lemma mono_bound {p q x : ℝ}
    (hpx : p ≤ x) (hx_hi : x ≤ 4 / 21)
    (hq2 : x ^ 2 - 9 * q ^ 2 ≤ 4 * x * (x - p)) :
    p - p ^ 2 - 4 * q ^ 2 ≤ x - 13 * x ^ 2 / 9 := by
  have h1 : 0 ≤ (x - p) * (9 - 25 * x - 9 * p) := mul_nonneg (by linarith) (by linarith)
  have hid : (x - 13 * x ^ 2 / 9) - (p - p ^ 2 - 4 * q ^ 2) =
      4 / 9 * (4 * x * (x - p) - (x ^ 2 - 9 * q ^ 2)) +
      (x - p) * (9 - 25 * x - 9 * p) / 9 := by ring
  linarith

private lemma quad_in_x_eq {u x : ℝ}
    (hu_eq : u = (168 * x - 882 * x ^ 2) / 11) :
    x - 13 * x ^ 2 / 9 + u / 6 = (351 * x * (1 - x) - 1115 * x ^ 2) / 99 := by
  rw [hu_eq]
  ring

private lemma complete_square_bound (x : ℝ) :
    (351 * x * (1 - x) - 1115 * x ^ 2) / 99 ≤ 447 / 1600 * (1 - x) ^ 2 := by
  have h1 : 0 ≤ (351 * (1 - x) - 2230 * x) ^ 2 := sq_nonneg (351 * (1 - x) - 2230 * x)
  have h2 : 0 ≤ (1 - x) ^ 2 := sq_nonneg (1 - x)
  have hid : 447 / 1600 * (1 - x) ^ 2 - (351 * x * (1 - x) - 1115 * x ^ 2) / 99 =
      1371 / 3924800 * (1 - x) ^ 2 + (351 * (1 - x) - 2230 * x) ^ 2 / 441540 := by ring
  linarith

/-- Normalized scalar end of the Gaussian resolvent estimate. -/
theorem resolvent_bound {u z p q c v K : ℝ}
    (hu : 0 ≤ u) (hupper : u ≤ 8/11) (_hp : 0 ≤ p) (hq : 0 ≤ q)
    (hz : (7/2)*z ≤ 1 + Real.sqrt (1-11*u/8))
    (hpz : 3*p ≤ z) (hpq : p^2 ≤ q*z) (hc : 1-p ≤ c)
    (hK : K ≤ 1-p-q+u/6+3*v/2)
    (hv : 5*v/2 ≤ (K-c^2)/4+v+q-4*q^2) :
    K ≤ 549/400*c^2 := by
  let x : ℝ := 2 * (1 + Real.sqrt (1 - 11 * u / 8)) / 21
  have hx_def : x = 2 * (1 + Real.sqrt (1 - 11 * u / 8)) / 21 := rfl
  obtain ⟨hx_lo, hx_hi, hu_eq⟩ := param_bounds_and_u hu hupper hx_def
  have hxpos : 0 < x := by linarith
  have hzx : z ≤ 3 * x := by linarith
  have hpx : p ≤ x := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hcomb : 3 / 4 * (K - c ^ 2) ≤ p - p ^ 2 + u / 6 - 4 * q ^ 2 :=
    linear_comb_bound hp1 hc hK hv
  have hpqx : p ^ 2 ≤ 3 * q * x := by
    have hmul : 0 ≤ q * (3 * x - z) := mul_nonneg hq (by linarith)
    have hid : q * (3 * x - z) = 3 * q * x - q * z := by ring
    linarith
  have hlin : x ≤ 3 * q + 2 * (x - p) := linear_q_lower hxpos hpqx
  have hq2 : x ^ 2 - 9 * q ^ 2 ≤ 4 * x * (x - p) := quad_q_bound hq hpx hxpos hlin
  have hmono : p - p ^ 2 - 4 * q ^ 2 ≤ x - 13 * x ^ 2 / 9 := mono_bound hpx hx_hi hq2
  have hquad : x - 13 * x ^ 2 / 9 + u / 6 = (351 * x * (1 - x) - 1115 * x ^ 2) / 99 :=
    quad_in_x_eq hu_eq
  have hsq_bd : (351 * x * (1 - x) - 1115 * x ^ 2) / 99 ≤ 447 / 1600 * (1 - x) ^ 2 :=
    complete_square_bound x
  have hxc : (1 - x) ^ 2 ≤ c ^ 2 := by
    have h1 : 0 ≤ c - (1 - x) := by linarith
    have h2 : 0 ≤ c + (1 - x) := by linarith
    have hmul : 0 ≤ (c - (1 - x)) * (c + (1 - x)) := mul_nonneg h1 h2
    have hid : (c - (1 - x)) * (c + (1 - x)) = c ^ 2 - (1 - x) ^ 2 := by ring
    linarith
  linarith

end SharpSlicing

end
