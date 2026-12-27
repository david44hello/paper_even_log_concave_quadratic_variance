-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.TensorSum

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Tests

/-- Extract the normalized inequalities without dilating the transport or
choosing diagonalizing coordinates measurably. -/
theorem normalize {a u e z : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hP : 2*u ≤ e)
    (h : ∀ t : ℝ, 0 ≤ t → 19/16*e + 7*t*z ≤ a+u+t^2*a+2*t*a) :
    0 ≤ u/a ∧ u/a ≤ 8/11 ∧ 7/2*(z/a) ≤ 1 + Real.sqrt (1-11*(u/a)/8) := by
  have hub : u/a ≤ 8/11 := by
    rw [div_le_iff₀ ha]
    linarith only [h 0 le_rfl,hP]
  refine ⟨div_nonneg hu ha.le,hub,?_⟩
  let t := 7/2*(z/a)-1
  suffices ht : t ≤ Real.sqrt (1-11*(u/a)/8) by unfold t at ht; linarith
  rcases le_total t 0 with hneg | hpos
  · exact hneg.trans (Real.sqrt_nonneg _)
  have he : 7*z = 2*a*(t+1) := by
    unfold t
    field_simp
    ring
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_left _ ha
  have hdiv : a * (u/a) = u := mul_div_cancel₀ _ ha.ne'
  linarith only [h t hpos,hP,congrArg (fun w => t*w) he,hdiv]

variable {n : ℕ}

/-- The four matrix expressions are calculated in the original coordinates.
One pointwise estimate is integrated for each fixed nonnegative t. -/
theorem integrate (μ : Measure (Vec n)) (J P : Vec n → Mat n)
    (A : Mat n) (H : Vec n → Tensor n)
    (hloc : ∀ x, LocalBound (J x) (J x)⁻¹ (P x) A (H x))
    (hi₀ : Integrable (fun x => constant (J x)⁻¹ (P x) A (H x)) μ)
    (hi₄ : Integrable (fun x => quartic (J x) (J x)⁻¹ (P x) (H x)) μ)
    (hiM : Integrable (fun x => mixed (J x) (J x)⁻¹ (P x) A (H x)) μ)
    (hiE : Integrable (fun x => energy (J x) (H x)) μ)
    (hiZ : Integrable (fun x => z A (H x)) μ)
    {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u)
    (h₀ : (∫ x, constant (J x)⁻¹ (P x) A (H x) ∂μ) = a)
    (h₄ : (∫ x, quartic (J x) (J x)⁻¹ (P x) (H x) ∂μ) = a+u)
    (hM : (∫ x, mixed (J x) (J x)⁻¹ (P x) A (H x) ∂μ) = a)
    (hP : 2*u ≤ ∫ x, energy (J x) (H x) ∂μ) :
    0 ≤ u/a ∧ u/a ≤ 8/11 ∧ 7/2*((∫ x, z A (H x) ∂μ)/a) ≤
      1 + Real.sqrt (1-11*(u/a)/8) := by
  apply normalize ha hu hP
  intro t ht
  have hleft := (hiE.const_mul (19/16 : ℝ)).add (hiZ.const_mul (7*t))
  have hright := (hi₄.add (hi₀.const_mul (t^2))).add (hiM.const_mul (2*t))
  have hpt := integral_mono hleft hright (fun x => hloc x t ht)
  rw [integral_add' (hiE.const_mul _) (hiZ.const_mul _),
    integral_add' (hi₄.add (hi₀.const_mul _)) (hiM.const_mul _),
    integral_add' hi₄ (hi₀.const_mul _)] at hpt
  simpa only [integral_const_mul,h₀,h₄,hM] using hpt

end Tests

end SharpSlicing

end
