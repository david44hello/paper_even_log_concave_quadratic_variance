-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Pointwise
public import SharpSlicing.Flow

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Observation

variable {n : ℕ} {f : Density n} {k : ℕ}

/-- Deduction of the comparison from the path calculation, including both endpoints.
All outer expectations are with respect to the actual density of A_t. -/
theorem path_comparison (hf : Law f) (η : ℝ)
    (hc : ContinuousOn (flow f k) (Icc 0 1))
    (hi : ContinuousOn (information f k) (Icc 0 1))
    (he : flow f k 1 = gap f - expectedGap f k)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1,
      IntegrableOn (observable f k t zValue) (Ioi 0) ∧
      IntegrableOn (observable f k t (fun g w => bracket g w k)) (Ioi 0) ∧
      HasDerivAt (information f k)
        (k * (∫ a in Ioi (0:ℝ), observable f k t zValue a) / t) t ∧
      HasDerivAt (flow f k)
        (k * (∫ a in Ioi (0:ℝ), observable f k t (fun g w => bracket g w k) a) / t) t)
    (hpoint : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a : ℝ, 0 < a →
      η * zValue (cond f k t a) (normWidth f k t a) ≤
        bracket (cond f k t a) (normWidth f k t a) k) :
    η * information f k 1 ≤ gap f - expectedGap f k := by
  rw [← he]
  apply compare_paths hc hi (flow_zero hf k) (information_zero hf k)
  intro t ht
  obtain ⟨hz,hb,hdi,hdg⟩ := hd t ht
  refine ⟨_,_,hdg,hdi,?_⟩
  rw [mul_div_cancel₀ _ ht.1.ne',mul_div_cancel₀ _ ht.1.ne',mul_left_comm]
  exact mul_le_mul_of_nonneg_left (average_bracket hf k t η hz hb (hpoint t ht))
    (Nat.cast_nonneg _)

/-- The zero-width-variance case uses no division by z. -/
theorem bracket_zero (g : Density n) (w : Vec n → ℝ) (k : ℕ)
    (hz : zValue g w = 0) (hp : pairValue g w = 0) (hc : cross g w = 0) :
    bracket g w k = 0 := by
  simp [bracket, hz, hp, hc]

/-- A form of the pointwise comparison in which all scalar quantities are computed
from the same law and width. The moment estimates and the dual test remain premises. -/
theorem bracket_bound (g : Density n) (w : Vec n → ℝ) (hk : 11 ≤ k)
    (hz : 0 < zValue g w)
    (hd : 0 ≤ dValue g w)
    (hkz : k * zValue g w ≤ 1)
    (hkd : ((k:ℝ)+1)*dValue g w ≤ 1)
    (hcs : (dValue g w-zValue g w)^2 ≤
      var g (fun x => (w x-1) - (1-(w x)⁻¹)) * dValue g w)
    (hvar : k * var g (fun x => (w x-1) - (1-(w x)⁻¹)) ≤
      4*zValue g w + var g (fun x => (w x-1) - (1-(w x)⁻¹)) + zValue g w ^ 2)
    (hc : dValue g w * (1 + dValue g w / zValue g w) ≤ cross g w)
    (htest : ∀ l : ℝ, 0 ≤ l → l ≤ 1/6 →
      let z := zValue g w
      let d := dValue g w
      let A := var g (fun x => (w x-1) - (1-(w x)⁻¹)) / z
      pairValue g w / z ≤ 549/100 * (1 + A/4 -
        Bracket.Jtest k z (d/z) A (1+d) d l)) :
    zValue g w / 100 ≤ bracket g w k := by
  let z := zValue g w
  let d := dValue g w
  let V := var g (fun x => (w x-1) - (1-(w x)⁻¹))
  have hp : 0 < z := hz
  have hS : 0 < 1+d := add_pos_of_pos_of_nonneg zero_lt_one hd
  apply Bracket.positive_width (x := d/z) (A := V/z) (s := cross g w / z / (1+d)^2)
    (pair := pairValue g w) (by exact_mod_cast hk : (11:ℝ) ≤ k) hz
    (mul_div_cancel₀ d hp.ne').symm hd hkz hkd
  · rw [div_mul_cancel₀ _ hp.ne']
    exact hcs
  · rw [mul_assoc, div_mul_cancel₀ _ hp.ne']
    exact hvar
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hc hz.le
  · change (2*z - pairValue g w + (2-k*((1+d)*(1+z)-1)) * cross g w / (1+d)^2)/z =
      2 - pairValue g w/z + (2-k*z*(1+d+d/z)) * (cross g w/z/(1+d)^2)
    field_simp
    ring
  · exact htest

end Observation

end SharpSlicing

end
