-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

private lemma coeff_A_nonneg {l : ℝ} (hl1 : 1 / 38 ≤ l) (hl2 : l ≤ 1 / 6) :
    0 ≤ 11 * l * (1 - l) - 1 / 4 := by
  have h1 : 0 ≤ (l - 1 / 38) * (1 / 6 - l) :=
    mul_nonneg (by linarith) (by linarith)
  have hid :
      11 * l * (1 - l) - 1 / 4 =
        11 * ((l - 1 / 38) * (1 / 6 - l)) + 506 / 57 * (l - 1 / 38) + 23 / 722 := by
    ring
  rw [hid]
  linarith

private lemma l_bounds {x : ℝ} (hx : 1 / 2 < x) (hx9 : x ≤ 9 / 10) :
    1 / 38 ≤ (1 - x) / (2 * (1 + x)) ∧ (1 - x) / (2 * (1 + x)) ≤ 1 / 6 := by
  have hden : (0 : ℝ) < 2 * (1 + x) := by linarith
  constructor
  · rw [le_div_iff₀ hden]
    linarith
  · rw [div_le_iff₀ hden]
    linarith

private lemma inner_lower_bound {x A l : ℝ} (hx : 1 / 2 < x) (hx9 : x ≤ 9 / 10)
    (ha : (1 - x) ^ 2 ≤ A * x) (hl : l = (1 - x) / (2 * (1 + x))) :
    10 / 4 * (1 - x) ^ 2 ≤ x * (11 * l * (2 * (1 - x) + A - l * (4 + A)) - A / 4) := by
  have ⟨hl1, hl2⟩ : 1 / 38 ≤ l ∧ l ≤ 1 / 6 := by
    rw [hl]
    exact l_bounds hx hx9
  have hcoeff : 0 ≤ 11 * l * (1 - l) - 1 / 4 := coeff_A_nonneg hl1 hl2
  have hstep1 :
      (11 * l * (1 - l) - 1 / 4) * (1 - x) ^ 2 + x * (11 * l * (2 * (1 - x) - 4 * l)) ≤
        x * (11 * l * (2 * (1 - x) + A - l * (4 + A)) - A / 4) := by
    have hmul :
        (11 * l * (1 - l) - 1 / 4) * (1 - x) ^ 2 ≤ (11 * l * (1 - l) - 1 / 4) * (A * x) :=
      mul_le_mul_of_nonneg_left ha hcoeff
    have hid :
        x * (11 * l * (2 * (1 - x) + A - l * (4 + A)) - A / 4) =
          (11 * l * (1 - l) - 1 / 4) * (A * x) + x * (11 * l * (2 * (1 - x) - 4 * l)) := by
      ring
    rw [hid]
    linarith
  have hstep2 :
      (11 * l * (1 - l) - 1 / 4) * (1 - x) ^ 2 + x * (11 * l * (2 * (1 - x) - 4 * l)) =
        10 / 4 * (1 - x) ^ 2 := by
    have hden : (2 * (1 + x) : ℝ) ≠ 0 := by linarith
    have hl_mul : 2 * (1 + x) * l = 1 - x := by
      rw [hl, mul_comm (2 * (1 + x))]
      exact div_mul_cancel₀ (1 - x) hden
    have hden2 : (2 * (1 + x)) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    apply mul_left_cancel₀ hden2
    calc
      (2 * (1 + x)) ^ 2 *
          ((11 * l * (1 - l) - 1 / 4) * (1 - x) ^ 2 + x * (11 * l * (2 * (1 - x) - 4 * l)))
        = (11 * (2 * (1 + x) * l) * (2 * (1 + x) - 2 * (1 + x) * l) - (2 * (1 + x)) ^ 2 / 4) *
            (1 - x) ^ 2 +
          x * (11 * (2 * (1 + x) * l) * (2 * (1 - x) * (2 * (1 + x)) - 4 * (2 * (1 + x) * l))) := by
            ring
      _ = (11 * (1 - x) * (2 * (1 + x) - (1 - x)) - (2 * (1 + x)) ^ 2 / 4) * (1 - x) ^ 2 +
          x * (11 * (1 - x) * (2 * (1 - x) * (2 * (1 + x)) - 4 * (1 - x))) := by
            rw [hl_mul]
      _ = (2 * (1 + x)) ^ 2 * (10 / 4 * (1 - x) ^ 2) := by
            ring
  linarith

private lemma cubic_nonneg {q : ℝ} (hq : q ≤ 1 / 2) :
    0 ≤ 1 / 2 - 13 / 2 * q + 869 / 40 * q ^ 2 - 2 * q ^ 3 := by
  rcases le_total q (1 / 4) with hq4 | hq4
  · have h1 : 0 ≤ (1 / 4 - q) * q ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg q)
    have h2 : 0 ≤ (q - 130 / 849) ^ 2 := sq_nonneg (q - 130 / 849)
    have hid :
        1 / 2 - 13 / 2 * q + 869 / 40 * q ^ 2 - 2 * q ^ 3 =
          2 * ((1 / 4 - q) * q ^ 2) + 849 / 40 * (q - 130 / 849) ^ 2 + 2 / 849 := by
      ring
    rw [hid]
    linarith
  · have h1 : 0 ≤ (1 / 2 - q) * q ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg q)
    have h2 : 0 ≤ (q - 1 / 4) ^ 2 := sq_nonneg (q - 1 / 4)
    have hid :
        1 / 2 - 13 / 2 * q + 869 / 40 * q ^ 2 - 2 * q ^ 3 =
          2 * ((1 / 2 - q) * q ^ 2) + 829 / 40 * (q - 1 / 4) ^ 2 +
            309 / 80 * (q - 1 / 4) + 109 / 640 := by
      ring
    rw [hid]
    linarith

private lemma point_small_le {x A b : ℝ} (hx : 1 / 2 < x) (hx9 : x ≤ 9 / 10)
    (ha : (1 - x) ^ 2 ≤ A * x)
    (hb : ∀ l : ℝ, 0 ≤ l → l ≤ 1 / 6 →
      2 - 549 / 100 + 2 * x * (1 + x) + 549 / 100 *
        (11 * l * (2 * (1 - x) + A - l * (4 + A)) - A / 4) ≤ b) : 1 / 100 ≤ b := by
  let l : ℝ := (1 - x) / (2 * (1 + x))
  have ⟨hl1, hl2⟩ : 1 / 38 ≤ l ∧ l ≤ 1 / 6 := l_bounds hx hx9
  have hb_l := hb l (by linarith) hl2
  have hinner :
      10 / 4 * (1 - x) ^ 2 ≤ x * (11 * l * (2 * (1 - x) + A - l * (4 + A)) - A / 4) :=
    inner_lower_bound hx hx9 ha rfl
  have hx0 : (0 : ℝ) < x := by linarith
  have hxb :
      x * (2 - 549 / 100 + 2 * x * (1 + x) + 549 / 100 *
        (11 * l * (2 * (1 - x) + A - l * (4 + A)) - A / 4)) ≤ x * b :=
    mul_le_mul_of_nonneg_left hb_l (le_of_lt hx0)
  have hxb_nonneg : 0 ≤ x * (b - 1 / 100) := by
    calc
      (0 : ℝ) ≤ 1 / 2 - 13 / 2 * (1 - x) + 869 / 40 * (1 - x) ^ 2 - 2 * (1 - x) ^ 3 :=
        cubic_nonneg (by linarith)
      _ = x * (2 - 549 / 100 - 1 / 100 + 2 * x * (1 + x)) +
          549 / 100 * (10 / 4 * (1 - x) ^ 2) := by
        ring
      _ ≤ x * (2 - 549 / 100 - 1 / 100 + 2 * x * (1 + x)) +
          549 / 100 * (x * (11 * l * (2 * (1 - x) + A - l * (4 + A)) - A / 4)) := by
        linarith [hinner]
      _ = x * (2 - 549 / 100 + 2 * x * (1 + x) + 549 / 100 *
            (11 * l * (2 * (1 - x) + A - l * (4 + A)) - A / 4)) - x * (1 / 100) := by
        ring
      _ ≤ x * b - x * (1 / 100) := by
        linarith [hxb]
      _ = x * (b - 1 / 100) := by
        ring
  nlinarith

private lemma point_small_ge {x A b : ℝ} (hx9 : 9 / 10 ≤ x)
    (ha : (1 - x) ^ 2 ≤ A * x)
    (hb : ∀ l : ℝ, 0 ≤ l → l ≤ 1 / 6 →
      2 - 549 / 100 + 2 * x * (1 + x) + 549 / 100 *
        (11 * l * (2 * (1 - x) + A - l * (4 + A)) - A / 4) ≤ b) : 1 / 100 ≤ b := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hsq : (0 : ℝ) ≤ (1 - x) ^ 2 := sq_nonneg (1 - x)
  have hA : 0 ≤ A := by nlinarith
  have hb_l := hb (1 / 40) (by norm_num) (by norm_num)
  have hid :
      2 - 549 / 100 + 2 * x * (1 + x) + 549 / 100 *
        (11 * (1 / 40) * (2 * (1 - x) + A - (1 / 40) * (4 + A)) - A / 4) =
      15921 / 160000 * A + 2 * (x - 9 / 10) ^ 2 +
        5161 / 2000 * (x - 9 / 10) + 3239 / 40000 := by
    ring
  rw [hid] at hb_l
  have hsq2 : (0 : ℝ) ≤ (x - 9 / 10) ^ 2 := sq_nonneg (x - 9 / 10)
  linarith

theorem point_small {x A b : ℝ} (hx : 1/2 < x) (_hu : x ≤ 9/8)
    (ha : (1-x)^2 ≤ A*x)
    (hb : ∀ l : ℝ, 0 ≤ l → l ≤ 1/6 →
      2-549/100+2*x*(1+x) + 549/100 *
        (11*l*(2*(1-x)+A-l*(4+A))-A/4) ≤ b) : 1/100 ≤ b := by
  rcases le_total x (9 / 10) with hx9 | hx9
  · exact point_small_le hx hx9 ha hb
  · exact point_small_ge hx9 ha hb

end SharpSlicing

end
