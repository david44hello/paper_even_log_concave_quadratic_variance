-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

private lemma bound_A_term {A : ℝ} (ha : A ≤ 9 / 22) :
    (549 / 100 : ℝ) * (1 + A / 4) ≤ 606 / 100 := by
  linarith

private lemma case_small_x {x S p : ℝ} (hx : 9 / 8 ≤ x) (hx' : x ≤ 549 / 400)
    (hs : 1 ≤ S) (hs' : S ≤ 13 / 12) (hp : 0 ≤ p) :
    (407 / 100 : ℝ) ≤
      2 * x * (1 + x) / S ^ 2 + p * (1 + x) ^ 2 / S * (549 / 400 - x) := by
  have hx0 : 0 ≤ x := by linarith
  have hSpos : 0 < S := by linarith
  have hp_term : 0 ≤ p * (1 + x) ^ 2 / S * (549 / 400 - x) :=
    mul_nonneg (div_nonneg (mul_nonneg hp (sq_nonneg (1 + x))) (by linarith)) (by linarith)
  have hmain : (407 / 100 : ℝ) ≤ 2 * x * (1 + x) / S ^ 2 := by
    calc (407 / 100 : ℝ)
        ≤ 2 * (9 / 8) * (17 / 8) * (12 / 13) ^ 2 := by norm_num
      _ = 2 * (9 / 8) * (1 + 9 / 8) / (13 / 12) ^ 2 := by norm_num
      _ ≤ 2 * x * (1 + x) / (13 / 12) ^ 2 := by gcongr
      _ ≤ 2 * x * (1 + x) / S ^ 2 := by gcongr
  linarith

private lemma bound_quad_x {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ≤ 11 / 13 * x + 549 / (400 * x) := by
  have hden : (0 : ℝ) < 400 * x := by positivity
  have h1 : (2 : ℝ) * (400 * x) ≤ (11 / 13 * x + 549 / (400 * x)) * (400 * x) := by
    rw [add_mul, div_mul_cancel₀ _ hden.ne']
    have hsq : (0 : ℝ) ≤ (11 * x - 13) ^ 2 := sq_nonneg _
    have hid : 11 / 13 * x * (400 * x) + 549 - 2 * (400 * x) =
        400 / 143 * (11 * x - 13) ^ 2 + 839 / 11 := by
      ring
    linarith
  exact le_of_mul_le_mul_right h1 hden

private lemma algebra_large_x {x S : ℝ} (hx : 0 < x) (hs : 0 < S) :
    2 * x * (1 + x) / S ^ 2 + 1 / x * (1 + x) ^ 2 / S * (549 / 400 - x) =
      (1 + x) / S * ((2 / S - 1) * x + 549 / 400 - 1 + 549 / (400 * x)) := by
  field_simp
  ring

private lemma case_large_x {x S p : ℝ} (hx' : 549 / 400 ≤ x)
    (hs : 1 ≤ S) (hs' : S ≤ 13 / 12) (hp' : p * x ≤ 1) :
    (407 / 100 : ℝ) ≤
      2 * x * (1 + x) / S ^ 2 + p * (1 + x) ^ 2 / S * (549 / 400 - x) := by
  have hxpos : 0 < x := by linarith
  have hSpos : 0 < S := by linarith
  have hp_le : p ≤ 1 / x := (le_div_iff₀ hxpos).2 hp'
  have hp_step : 1 / x * (1 + x) ^ 2 / S * (549 / 400 - x) ≤
      p * (1 + x) ^ 2 / S * (549 / 400 - x) := by
    have hnonneg : 0 ≤ (1 / x - p) * ((1 + x) ^ 2 / S) * (x - 549 / 400) :=
      mul_nonneg (mul_nonneg (by linarith) (div_nonneg (sq_nonneg (1 + x)) (by linarith)))
        (by linarith)
    have hid : p * (1 + x) ^ 2 / S * (549 / 400 - x) -
        1 / x * (1 + x) ^ 2 / S * (549 / 400 - x) =
        (1 / x - p) * ((1 + x) ^ 2 / S) * (x - 549 / 400) := by
      ring
    linarith
  have hfactor1 : (1 + 549 / 400 : ℝ) * (12 / 13) ≤ (1 + x) / S := by
    calc (1 + 549 / 400 : ℝ) * (12 / 13)
        = (1 + 549 / 400) / (13 / 12) := by norm_num
      _ ≤ (1 + x) / (13 / 12) := by gcongr
      _ ≤ (1 + x) / S := by gcongr
  have hSinv : (11 / 13 : ℝ) ≤ 2 / S - 1 := by
    calc (11 / 13 : ℝ)
        = 2 / (13 / 12) - 1 := by norm_num
      _ ≤ 2 / S - 1 := by gcongr
  have hquad : (2 : ℝ) ≤ 11 / 13 * x + 549 / (400 * x) := bound_quad_x hxpos
  have hfactor2 : (2 + 549 / 400 - 1 : ℝ) ≤
      (2 / S - 1) * x + 549 / 400 - 1 + 549 / (400 * x) := by
    have hxmul : (11 / 13 : ℝ) * x ≤ (2 / S - 1) * x :=
      mul_le_mul_of_nonneg_right hSinv hxpos.le
    linarith
  calc (407 / 100 : ℝ)
      ≤ (1 + 549 / 400) * (12 / 13) * (2 + 549 / 400 - 1) := by norm_num
    _ ≤ (1 + x) / S * ((2 / S - 1) * x + 549 / 400 - 1 + 549 / (400 * x)) :=
        mul_le_mul hfactor1 hfactor2 (by norm_num) (by positivity)
    _ = 2 * x * (1 + x) / S ^ 2 + 1 / x * (1 + x) ^ 2 / S * (549 / 400 - x) :=
        (algebra_large_x hxpos hSpos).symm
    _ ≤ 2 * x * (1 + x) / S ^ 2 + p * (1 + x) ^ 2 / S * (549 / 400 - x) := by
        linarith

theorem point_large {x A S p b : ℝ} (hx : 9/8 ≤ x) (ha : A ≤ 9/22)
    (hs : 1 ≤ S) (hs' : S ≤ 13/12) (hp : 0 ≤ p) (hp' : p*x ≤ 1)
    (hb : 2-549/100*(1+A/4) + 2*x*(1+x)/S^2 +
      p*(1+x)^2/S*(549/400-x) ≤ b) : 1/100 ≤ b := by
  have hA : (549 / 100 : ℝ) * (1 + A / 4) ≤ 606 / 100 := bound_A_term ha
  have hsum : (407 / 100 : ℝ) ≤
      2 * x * (1 + x) / S ^ 2 + p * (1 + x) ^ 2 / S * (549 / 400 - x) := by
    rcases le_total x (549 / 400) with hx' | hx'
    · exact case_small_x hx hx' hs hs' hp
    · exact case_large_x hx' hs hs' hp'
  calc (1 / 100 : ℝ)
      = 2 - 606 / 100 + 407 / 100 := by norm_num
    _ ≤ 2 - 549 / 100 * (1 + A / 4) + 2 * x * (1 + x) / S ^ 2 +
        p * (1 + x) ^ 2 / S * (549 / 400 - x) := by linarith
    _ ≤ b := hb

end SharpSlicing

end
