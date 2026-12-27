-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SignalQuantile

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

open Set

variable {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]

/-- Log-concavity is stated on the positive set, as in Law. -/
def LogShape (p : X → ℝ) :=
  ConcaveOn ℝ {x | 0 < p x} (fun x => Real.log (p x))

theorem LogShape.mix {p : X → ℝ} (h : LogShape p) {x y : X} (hx : 0 < p x)
    (hy : 0 < p y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    0 < p (a • x + b • y) ∧
      a * Real.log (p x) + b * Real.log (p y) ≤ Real.log (p (a • x + b • y)) :=
  ⟨h.1 hx hy ha hb hab, h.2 hx hy ha hb hab⟩

theorem logShape_iff {p : X → ℝ} :
    LogShape p ↔ ∀ x y, 0 < p x → 0 < p y → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      0 < p (a • x + b • y) ∧
      a * Real.log (p x) + b * Real.log (p y) ≤ Real.log (p (a • x + b • y)) := by
  refine ⟨fun h _ _ hx hy _ _ ha hb hab => h.mix hx hy ha hb hab, fun h => ⟨?_, ?_⟩⟩
  · intro x hx y hy a b ha hb hab
    exact (h x y hx hy a b ha hb hab).1
  · intro x hx y hy a b ha hb hab
    exact (h x y hx hy a b ha hb hab).2

theorem LogShape.comp {p : X → ℝ} (h : LogShape p) (T : Y → X)
    (hT : ∀ x y : Y, ∀ a b : ℝ, a+b = 1 → T (a • x + b • y) = a • T x + b • T y) :
    LogShape (fun x => p (T x)) := by
  rw [logShape_iff]
  intro x y hx hy a b ha hb hab
  rw [hT _ _ _ _ hab]
  exact h.mix hx hy ha hb hab

/-- The Jacobian of the interpolating quantiles cancels the pointwise density loss. -/
theorem quantile_jacobian {a b p q r m n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 1) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hm : 0 < m) (hn : 0 < n)
    (h : a * Real.log p + b * Real.log q ≤ Real.log r) :
    Real.exp (a * Real.log m + b * Real.log n) ≤ (a * (m/p) + b * (n/q)) * r := by
  have h₁ := div_pos hm hp
  have h₂ := div_pos hn hq
  have hs : 0 < a * (m/p) + b * (n/q) :=
    convex_Ioi (0:ℝ) h₁ h₂ ha hb hab
  have hl := strictConcaveOn_log_Ioi.concaveOn.2
    (show m/p ∈ Ioi (0:ℝ) from h₁) (show n/q ∈ Ioi (0:ℝ) from h₂) ha hb hab
  simp only [smul_eq_mul, Real.log_div hm.ne' hp.ne', Real.log_div hn.ne' hq.ne'] at hl
  rw [← Real.le_log_iff_exp_le (mul_pos hs hr), Real.log_mul hs.ne' hr.ne']
  linarith only [hl, h]

/-- Lower bound an integral using an increasing differentiable path. -/
theorem integral_lower_path {H z d : ℝ → ℝ} (hi : Integrable H) (hp : ∀ x, 0 ≤ H x)
    (hz : MonotoneOn z (Ioo 0 1))
    (hd : ∀ s ∈ Ioo 0 1, HasDerivAt z (d s) s)
    {C : ℝ} (hl : ∀ s ∈ Ioo 0 1, C ≤ d s * H (z s)) : C ≤ ∫ x, H x := by
  have hw (s : ℝ) (hs : s ∈ Ioo 0 1) : HasDerivWithinAt z (d s) (Ioo 0 1) s :=
    (hd s hs).hasDerivWithinAt
  have hint := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioo hw hz H).mp hi.integrableOn
  calc
    C = ∫ _ in Ioo (0:ℝ) 1, C := by rw [setIntegral_const, Real.volume_real_Ioo]; norm_num
    _ ≤ ∫ s in Ioo (0:ℝ) 1, d s • H (z s) :=
      setIntegral_mono_on (integrableOn_const (by simp)) hint measurableSet_Ioo hl
    _ = ∫ x in z '' Ioo (0:ℝ) 1, H x :=
      (integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hw hz H).symm
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ hp)

/-- One-dimensional Prékopa--Leindler for log-concave input slices. -/
theorem integral_log_mix {p q r : ℝ → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hr : ∀ x, 0 ≤ r x) (hi : Integrable r)
    (hpc : LogShape p) (hqc : LogShape q)
    (hm : 0 < ∫ x, p x) (hn : 0 < ∫ x, q x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hmix : ∀ x y, 0 < p x → 0 < q y → 0 < r (a*x+b*y) ∧
      a * Real.log (p x) + b * Real.log (q y) ≤ Real.log (r (a*x+b*y))) :
    0 < (∫ x, r x) ∧
      a * Real.log (∫ x, p x) + b * Real.log (∫ x, q x) ≤ Real.log (∫ x, r x) := by
  obtain ⟨u, hu, hdu⟩ := exists_quantile (Integrable.of_integral_ne_zero hm.ne') hp hpc hm
  obtain ⟨v, hv, hdv⟩ := exists_quantile (Integrable.of_integral_ne_zero hn.ne') hq hqc hn
  let z (s : ℝ) := a * u s + b * v s
  let d (s : ℝ) := a * ((∫ x, p x) / p (u s)) + b * ((∫ x, q x) / q (v s))
  have hz : MonotoneOn z (Ioo 0 1) := fun _ hs _ ht h =>
    add_le_add (mul_le_mul_of_nonneg_left (hu.monotoneOn hs ht h) ha)
      (mul_le_mul_of_nonneg_left (hv.monotoneOn hs ht h) hb)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 1) : HasDerivAt z (d s) s :=
    ((hdu s hs).2.const_mul a).add ((hdv s hs).2.const_mul b)
  have h : Real.exp (a * Real.log (∫ x, p x) + b * Real.log (∫ x, q x)) ≤ ∫ x, r x := by
    apply integral_lower_path hi hr hz hd
    intro s hs
    obtain ⟨hpos, hlog⟩ := hmix (u s) (v s) (hdu s hs).1 (hdv s hs).1
    exact quantile_jacobian ha hb hab (hdu s hs).1 (hdv s hs).1 hpos hm hn hlog
  have hpos := (Real.exp_pos _).trans_le h
  exact ⟨hpos, (Real.le_log_iff_exp_le hpos).mpr h⟩

/-- Marginalize a single real coordinate with the remaining parameters fixed. -/
theorem logShape_integral_real {g : X × ℝ → ℝ} (hp : ∀ z, 0 ≤ g z)
    (hi : ∀ x, Integrable (fun r => g (x,r))) (hc : LogShape g) :
    LogShape (fun x => ∫ r, g (x,r)) := by
  have hs (x : X) : LogShape (fun r => g (x,r)) := by
    apply hc.comp (fun r => (x,r))
    intro r s a b hab
    exact Prod.ext (Convex.combo_self hab x).symm rfl
  rw [logShape_iff]
  intro x y hx hy a b ha hb hab
  apply integral_log_mix (fun _ => hp _) (fun _ => hp _) (fun _ => hp _) (hi _)
    (hs x) (hs y) hx hy ha hb hab
  intro u v hu hv
  exact hc.mix (x := (x,u)) (y := (y,v)) hu hv ha hb hab

end SharpSlicing.Signal

end
