-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ} {f : Density n}

theorem centered_cauchy (hf : Law f) (Q : Vec n → ℝ)
    (hQ : Integrable (fun x => (Q x - avg f Q)^2 * f x))
    (hW : Integrable (fun x => centered f x ^ 2 * f x))
    (hQW : Integrable (fun x => Q x * centered f x * f x))
    (hw : Integrable (fun x => centered f x * f x))
    (hm : avg f (centered f) = 0) :
    (avg f (fun x => Q x * centered f x))^2 ≤
       var f Q * avg f (fun x => centered f x^2) := by
  let A : ℝ := var f Q
  let B : ℝ := avg f (fun x => centered f x ^ 2)
  let M : ℝ := avg f (fun x => Q x * centered f x)
  change M ^ 2 ≤ A * B
  have hA : (∫ x, (Q x - avg f Q) ^ 2 * f x) = A := rfl
  have hB : (∫ x, centered f x ^ 2 * f x) = B := rfl
  have hM : (∫ x, Q x * centered f x * f x) = M := rfl
  have h0 : (∫ x, centered f x * f x) = 0 := hm
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * M + t ^ 2 * B := by
    intro t
    have hnn : 0 ≤ ∫ x, ((Q x - avg f Q) - t * centered f x) ^ 2 * f x :=
      integral_nonneg fun x =>
        mul_nonneg (sq_nonneg ((Q x - avg f Q) - t * centered f x)) (hf.nonneg x)
    have heq : (fun x => ((Q x - avg f Q) - t * centered f x) ^ 2 * f x) =
        (fun x => (((Q x - avg f Q) ^ 2 * f x - (2 * t) * (Q x * centered f x * f x)) +
          (2 * t * avg f Q) * (centered f x * f x)) + t ^ 2 * (centered f x ^ 2 * f x)) := by
      ext x
      ring
    have h12 : Integrable (fun x =>
        (Q x - avg f Q) ^ 2 * f x - (2 * t) * (Q x * centered f x * f x)) :=
      hQ.sub (hQW.const_mul (2 * t))
    have h123 : Integrable (fun x =>
        ((Q x - avg f Q) ^ 2 * f x - (2 * t) * (Q x * centered f x * f x)) +
          (2 * t * avg f Q) * (centered f x * f x)) :=
      h12.add (hw.const_mul (2 * t * avg f Q))
    rw [heq, integral_add h123 (hW.const_mul (t ^ 2)),
        integral_add h12 (hw.const_mul (2 * t * avg f Q)),
        integral_sub hQ (hQW.const_mul (2 * t))] at hnn
    simp only [integral_const_mul] at hnn
    rw [hA, hB, hM, h0, mul_zero, add_zero] at hnn
    exact hnn
  have hB_nonneg : 0 ≤ B := by
    change 0 ≤ ∫ x, centered f x ^ 2 * f x
    exact integral_nonneg fun x => mul_nonneg (sq_nonneg (centered f x)) (hf.nonneg x)
  rcases hB_nonneg.eq_or_lt with hB0 | hBpos
  · have hM0 : M = 0 := by
      by_contra hne
      have h2M : 2 * M ≠ 0 := mul_ne_zero (by norm_num) hne
      have ht := hquad ((A + 1) / (2 * M))
      rw [← hB0, mul_zero, add_zero] at ht
      have hsimp : 2 * ((A + 1) / (2 * M)) * M = A + 1 := by
        calc 2 * ((A + 1) / (2 * M)) * M
            = (A + 1) / (2 * M) * (2 * M) := by ring
          _ = A + 1 := div_mul_cancel₀ (A + 1) h2M
      linarith
    rw [hM0, ← hB0, mul_zero]
    norm_num
  · have ht := hquad (M / B)
    have hmul : 0 ≤ (A - 2 * (M / B) * M + (M / B) ^ 2 * B) * B :=
      mul_nonneg ht hBpos.le
    have hdiv : M / B * B = M := div_mul_cancel₀ M (ne_of_gt hBpos)
    have hident : (A - 2 * (M / B) * M + (M / B) ^ 2 * B) * B = A * B - M ^ 2 := by
      calc (A - 2 * (M / B) * M + (M / B) ^ 2 * B) * B
          = A * B - 2 * (M / B * B) * M + (M / B * B) ^ 2 := by ring
        _ = A * B - 2 * M * M + M ^ 2 := by rw [hdiv]
        _ = A * B - M ^ 2 := by ring
    linarith

end SharpSlicing

end
