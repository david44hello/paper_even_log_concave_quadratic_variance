-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SignalFourthExp

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

open Set

variable {n : ℕ} {f : Density n}

/-- A profile of the residual t - V(x) multiplies the density of X. The
relevant concavity after cancelling the potential is that of log k(r) + r. -/
def residualJoint (f : Density n) (k : ℝ → ℝ) (z : ℝ × Vec n) :=
  k (z.1 - potential f z.2) * f z.2

theorem residual_box (hf : Law f) {k : ℝ → ℝ}
    (hk : ∀ r, 0 ≤ k r) (hu : ∀ r, k r ≤ 1) (hs : ∀ r, 0 < k r → 0 ≤ r)
    (t : ℝ) : BoxBound (fun x => residualJoint f k (t,x)) := by
  obtain ⟨R,hR⟩ := (hf.sublevel_body (show 0 < max t 1 from
    lt_max_of_lt_right zero_lt_one)).compact.isBounded.exists_norm_le
  refine ⟨R, f 0, hf.nonneg _, fun x => ⟨?_, ?_⟩⟩
  · exact (mul_le_of_le_one_left (hf.nonneg x) (hu _)).trans (hf.le_mode x)
  · intro hx i
    have hfx := pos_of_mul_pos_right hx (hk _)
    have ht := hs _ (pos_of_mul_pos_left hx (hf.nonneg x))
    exact (norm_le_pi_norm x i).trans
      (hR x ⟨hfx, (sub_nonneg.mp ht).trans (le_max_left t 1)⟩)

theorem residual_shape (hf : Law f) {k : ℝ → ℝ} (hk : ∀ r, 0 ≤ k r)
    (hc : ∀ r s t a b : ℝ, 0 < k r → 0 < k s → 0 ≤ a → 0 ≤ b → a+b = 1 →
      a*r + b*s ≤ t → 0 < k t ∧
        a * (Real.log (k r) + r) + b * (Real.log (k s) + s) ≤ Real.log (k t) + t) :
    LogShape (residualJoint f k) := by
  rw [logShape_iff]
  intro x y hx hy a b ha hb hab
  let z := a • x + b • y
  have hfx := pos_of_mul_pos_right hx (hk _)
  have hfy := pos_of_mul_pos_right hy (hk _)
  have hrx := pos_of_mul_pos_left hx (hf.nonneg _)
  have hry := pos_of_mul_pos_left hy (hf.nonneg _)
  have hz : 0 < f z.2 := hf.concave.1 hfx hfy ha hb hab
  have hlog := hf.concave.2 hfx hfy ha hb hab
  change a * Real.log (f x.2) + b * Real.log (f y.2) ≤ Real.log (f z.2) at hlog
  have hz₁ : z.1 = a * x.1 + b * y.1 := rfl
  have hconst : a * Real.log (f 0) + b * Real.log (f 0) = Real.log (f 0) := by
    rw [← add_mul, hab, one_mul]
  have hle : a * (x.1 - potential f x.2) + b * (y.1 - potential f y.2) ≤
      z.1 - potential f z.2 := by
    unfold potential
    linarith only [hlog, hz₁, hconst]
  obtain ⟨hrz, h⟩ := hc _ _ _ a b hrx hry ha hb hab hle
  refine ⟨mul_pos hrz hz, ?_⟩
  change _ ≤ Real.log (residualJoint f k z)
  unfold residualJoint
  rw [Real.log_mul hrx.ne' hfx.ne', Real.log_mul hry.ne' hfy.ne', Real.log_mul hrz.ne' hz.ne']
  unfold potential at h ⊢
  linarith only [h, hz₁, hconst]

theorem residual_marginal (hf : Law f) {k : ℝ → ℝ} (hm : Measurable k)
    (hk : ∀ r, 0 ≤ k r) (hu : ∀ r, k r ≤ 1) (hs : ∀ r, 0 < k r → 0 ≤ r)
    (hc : LogShape (residualJoint f k)) :
    LogShape (fun s => ∫ u, k (s-u) ∂input f) := by
  have hp (z : ℝ × Vec n) : 0 ≤ residualJoint f k z := mul_nonneg (hk _) (hf.nonneg _)
  have hV : Measurable (potential f) := measurable_const.sub hf.upper.measurable.log
  have hmeas (t : ℝ) : Measurable (fun x => residualJoint f k (t,x)) :=
    (hm.comp (measurable_const.sub hV)).mul hf.upper.measurable
  have he : (fun s => ∫ u, k (s-u) ∂input f) =
      fun s => ∫ x, residualJoint f k (s,x) := by
    funext s
    exact integral_input hf (g := fun u => k (s-u)) (hm.comp (measurable_const.sub measurable_id'))
  rw [he]
  exact logShape_integral_vec _ hp hmeas (residual_box hf hk hu hs) hc

/-- The density of T = U + Exp(1), including the value at a possible atom of U. -/
theorem expDensity_shape (hf : Law f) : LogShape (expDensity (input f)) := by
  have hs (r : ℝ) (hr : 0 < gammaDensity 0 r) : 0 ≤ r := by
    by_contra h
    simp [gamma_zero, h] at hr
  apply residual_marginal hf (gamma_meas 0) (gamma_nonneg _) (gamma_le_one _) hs
  apply residual_shape hf (gamma_nonneg _)
  intro r s t a b hr hs' ha hb _ ht
  have h₁ := hs r hr
  have h₂ := hs s hs'
  have h₃ := (add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)).trans ht
  simp [gamma_zero, h₁, h₂, h₃, Real.exp_pos]

/-- Strict distribution function of U. The open constraint handles the
strict superlevel sets in the layer cake formula without continuity assumptions. -/
theorem input_lower_shape (hf : Law f) : LogShape (fun s => (input f).real (Iio s)) := by
  let k : ℝ → ℝ := (Ioi (0:ℝ)).indicator (fun _ => 1)
  have hk (r : ℝ) : 0 ≤ k r := indicator_nonneg (fun _ _ => zero_le_one) _
  have hu (r : ℝ) : k r ≤ 1 := by simp [k, indicator_apply]; split_ifs <;> norm_num
  have hs (r : ℝ) (hr : 0 < k r) : 0 < r := by
    by_contra h
    simp [k, h] at hr
  have he : (fun s => (input f).real (Iio s)) =
      fun s => ∫ u, k (s-u) ∂input f := by
    funext s
    rw [← integral_indicator_one measurableSet_Iio]
    simp only [k, indicator_apply, mem_Iio, mem_Ioi, sub_pos, Pi.one_apply]
  rw [he]
  apply residual_marginal hf (measurable_const.indicator measurableSet_Ioi) hk hu
    (fun r hr => (hs r hr).le)
  apply residual_shape hf hk
  intro r s t a b hr hs' ha hb hab ht
  have h₁ := hs r hr
  have h₂ := hs s hs'
  have h₃ := (show 0 < a*r + b*s from convex_Ioi (0:ℝ) h₁ h₂ ha hb hab).trans_le ht
  simpa [k, h₁, h₂, h₃] using ht

end SharpSlicing.Signal

end
