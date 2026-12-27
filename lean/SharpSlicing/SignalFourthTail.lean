-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Signal

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

open Set

/-- Cross-multiplied decreasing ratio of translates, including zeros of the density. -/
theorem LogShape.cross {p : ℝ → ℝ} (hc : LogShape p) (hp : ∀ x, 0 ≤ p x)
    {s t d : ℝ} (hst : s ≤ t) (hd : 0 ≤ d) :
    p s * p (t+d) ≤ p (s+d) * p t := by
  rcases hst.eq_or_lt with h | h
  · rw [h, mul_comm]
  rcases (hp s).eq_or_lt with hs | hs
  · rw [← hs, zero_mul]
    exact mul_nonneg (hp _) (hp _)
  rcases (hp (t+d)).eq_or_lt with ht | ht
  · rw [← ht, mul_zero]
    exact mul_nonneg (hp _) (hp _)
  have hden : 0 < t+d-s := by linarith
  let a := (t-s)/(t+d-s)
  let b := d/(t+d-s)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hst) hden.le
  have hb : 0 ≤ b := div_nonneg hd hden.le
  have hab : a+b = 1 := by unfold a b; field_simp; ring
  have h₁ := hc.mix hs ht ha hb hab
  have h₂ := hc.mix hs ht hb ha ((add_comm b a).trans hab)
  rw [show a • s + b • (t+d) = s+d by
    simp only [smul_eq_mul, a, b]; field_simp; ring] at h₁
  rw [show b • s + a • (t+d) = t by
    simp only [smul_eq_mul, a, b]; field_simp; ring] at h₂
  apply (Real.log_le_log_iff (mul_pos hs ht) (mul_pos h₁.1 h₂.1)).mp
  rw [Real.log_mul hs.ne' ht.ne', Real.log_mul h₁.1.ne' h₂.1.ne']
  have hmul (x : ℝ) : a*x + b*x = x := by rw [← add_mul, hab, one_mul]
  linarith only [h₁.2, h₂.2, hmul (Real.log (p s)), hmul (Real.log (p (t+d)))]

/-- Decay by a factor of 32 over one step propagates to every later point. -/
theorem LogShape.step {p : ℝ → ℝ} (hc : LogShape p) (hp : ∀ x, 0 ≤ p x)
    {s t d : ℝ} (hst : s ≤ t) (hd : 0 ≤ d)
    (hs : 1/2 ≤ p s) (he : p (s+d) ≤ 1/64) :
    32 * p (t+d) ≤ p t := by
  have h := hc.cross hp hst hd
  linarith only [h, mul_le_mul_of_nonneg_right hs (hp (t+d)),
    mul_le_mul_of_nonneg_right he (hp t)]

def survival (p : ℝ → ℝ) (s : ℝ) := ∫ x in Ioi s, p x

theorem survival_shift (p : ℝ → ℝ) (s : ℝ) :
    survival p s = ∫ x in Ioi (0:ℝ), p (s+x) := by
  rw [survival, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  rw [← integral_add_left_eq_self ((Ioi s).indicator p) s]
  simp only [indicator_apply, mem_Ioi, lt_add_iff_pos_right]

theorem LogShape.survival_shape {p : ℝ → ℝ} (hc : LogShape p) (hp : ∀ x, 0 ≤ p x)
    (hi : Integrable p) : LogShape (survival p) := by
  let g := fun z : ℝ × ℝ => (Ioi (0:ℝ)).indicator (fun x => p (z.1+x)) z.2
  have hg : LogShape g := by
    rw [logShape_iff]
    intro z w hz hw a b ha hb hab
    have hm (y : ℝ × ℝ) (hy : 0 < g y) : 0 < y.2 := by
      by_contra h
      simp only [g, indicator_of_notMem (show y.2 ∉ Ioi (0:ℝ) from h), lt_self_iff_false] at hy
    have hz' : z.2 ∈ Ioi (0:ℝ) := hm z hz
    have hw' : w.2 ∈ Ioi (0:ℝ) := hm w hw
    have hx : (a • z + b • w).2 ∈ Ioi (0:ℝ) := convex_Ioi _ hz' hw' ha hb hab
    unfold g at hz hw ⊢
    rw [indicator_of_mem hz'] at hz
    rw [indicator_of_mem hw'] at hw
    rw [indicator_of_mem hx, indicator_of_mem hz', indicator_of_mem hw']
    rw [show (a • z + b • w).1 + (a • z + b • w).2 =
      a • (z.1 + z.2) + b • (w.1 + w.2) by simp [smul_eq_mul]; ring]
    exact hc.mix hz hw ha hb hab
  have hgi (s : ℝ) : Integrable (fun x => g (s,x)) :=
    ((measurePreserving_add_left (volume : Measure ℝ) s).integrable_comp_of_integrable
      hi).indicator measurableSet_Ioi
  have he : survival p = fun s => ∫ x, g (s,x) := by
    funext s
    rw [survival_shift, ← integral_indicator measurableSet_Ioi]
  rw [he]
  exact logShape_integral_real (fun _ => indicator_nonneg (fun _ _ => hp _) _) hgi hg

/-- Increasing hazard in a division-free form. -/
theorem hazard_cross {p : ℝ → ℝ} (hc : LogShape p) (hp : ∀ x, 0 ≤ p x)
    (hi : Integrable p) {s t : ℝ} (hst : s ≤ t) :
    p s * survival p t ≤ p t * survival p s := by
  have hm (a : ℝ) : IntegrableOn (fun x => p (a+x)) (Ioi (0:ℝ)) :=
    ((measurePreserving_add_left (volume : Measure ℝ) a).integrable_comp_of_integrable
      hi).integrableOn
  rw [survival_shift, survival_shift, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ((hm t).const_mul _) ((hm s).const_mul _) measurableSet_Ioi
    (fun x hx => ?_)
  rw [mul_comm (p t)]
  exact hc.cross hp hst (le_of_lt hx)

/-- When S(s) = P(U > s) + p(s), increasing hazard transfers the decay of S
to the strict upper tail of U. The zero-survival case uses no division. -/
theorem upper_step_of_hazard {p : ℝ → ℝ} (hc : LogShape p) (hp : ∀ x, 0 ≤ p x)
    (hi : Integrable p) {μ : Measure ℝ}
    (hid : ∀ s, survival p s = μ.real (Ioi s) + p s)
    {s d : ℝ} (hd : 0 ≤ d) (hstep : 32 * survival p (s+d) ≤ survival p s) :
    32 * μ.real (Ioi (s+d)) ≤ μ.real (Ioi s) := by
  have h₁ := hazard_cross hc hp hi (le_add_of_nonneg_right hd : s ≤ s+d)
  have h₂ : μ.real (Ioi (s+d)) * survival p s ≤ μ.real (Ioi s) * survival p (s+d) := by
    rw [hid, hid] at h₁ ⊢
    linarith only [h₁]
  rcases (show 0 ≤ survival p s by rw [hid]; exact add_nonneg measureReal_nonneg (hp s)).eq_or_lt
    with hz | hz
  · rw [← hz, hid] at hstep
    linarith only [hstep, hp (s+d), show 0 ≤ μ.real (Ioi s) from measureReal_nonneg]
  apply le_of_mul_le_mul_right _ hz
  linarith only [h₂, mul_le_mul_of_nonneg_left hstep
    (show 0 ≤ μ.real (Ioi s) from measureReal_nonneg)]

end SharpSlicing.Signal

end
