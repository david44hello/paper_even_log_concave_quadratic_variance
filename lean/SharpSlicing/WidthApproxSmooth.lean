-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.WidthApproxScalar
public import SharpSlicing.RankOne

@[expose] public section
noncomputable section

namespace SharpSlicing.WidthApprox

open MeasureTheory Filter Set
open scoped Topology ContDiff

variable {n k : ℕ} {U p q : Density n} {α β δ t a L b C r A : ℝ}

/- Contract the coordinate Hessian with a vector, keeping the derivative of
the outer function separate from the derivative of the potential. -/

private theorem sum_partial (U : Density n) (x v : Vec n) :
    ∑ i, partialD U i x * v i = fderiv ℝ U x v := by
  have he : (∑ i, v i • (Pi.single i 1 : Vec n)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = fderiv ℝ U x (∑ i, v i • (Pi.single i 1 : Vec n)) := by
      simp only [map_sum, map_smul, smul_eq_mul, partialD, mul_comm]
    _ = _ := by rw [he]

private theorem hessian_comp (hU : ContDiff ℝ ∞ U) {g g' g'' : ℝ → ℝ}
    (h₁ : ∀ u, HasDerivAt g (g' u) u) (h₂ : ∀ u, HasDerivAt g' (g'' u) u)
    (x v : Vec n) :
    quad (hessian (g ∘ U) x) v = g' (U x) * quad (hessian U x) v +
      g'' (U x) * (fderiv ℝ U x v) ^ 2 := by
  have hD := hU.differentiable (by simp)
  have hs : ContDiff ℝ ∞ (fderiv ℝ U) := hU.fderiv_right (by simp)
  have he (i : Fin n) : partialD (g ∘ U) i = (g' ∘ U) * partialD U i := by
    funext y
    unfold partialD
    rw [((h₁ (U y)).comp_hasFDerivAt y (hD y).hasFDerivAt).fderiv]
    rfl
  have hh (i j : Fin n) : hessian (g ∘ U) x i j =
      g' (U x) * hessian U x i j + partialD U i x * (g'' (U x) * partialD U j x) := by
    have hd : ContDiff ℝ ∞ (partialD U i) := hs.clm_apply contDiff_const
    have hm := ((h₂ (U x)).comp_hasFDerivAt x (hD x).hasFDerivAt).mul
      (hd.differentiable (by simp) x).hasFDerivAt
    change partialD (partialD (g ∘ U) i) j x = _
    rw [he, partialD, hm.fderiv]
    rfl
  rw [← sum_partial U x v, sq]
  simp only [quad, hh, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem norm_sq_le (v : Vec n) : ‖v‖ ^ 2 ≤ normSq v := by
  have hn : 0 ≤ normSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) hn]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.le_sqrt (norm_nonneg _) hn, Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem grad_bound (hU : ContDiff ℝ ∞ U) (ht : 0 < t) (hb : 0 < b)
    (hl : ∀ x, b * ‖x‖ - C ≤ U x + L) (a : ℝ) :
    ∃ M : ℝ, ∀ x v : Vec n, 0 ≤ R t a L (U x) →
      (fderiv ℝ U x v) ^ 2 ≤ M ^ 2 * normSq v := by
  have hs : ContDiff ℝ ∞ (fderiv ℝ U) := hU.fderiv_right (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec n) ((a / t + C) / b)).exists_bound_of_continuousOn
    hs.continuous.continuousOn
  refine ⟨M, fun x v hx => ?_⟩
  have hm : ‖fderiv ℝ U x‖ ≤ M := by
    apply hM
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hb]
    have hu : U x + L ≤ a / t := by
      rw [le_div_iff₀ ht]
      unfold R at hx
      linarith
    linarith [hl x]
  calc
    _ = ‖fderiv ℝ U x v‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    _ ≤ (M * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (((fderiv ℝ U x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) _
    _ ≤ M ^ 2 * normSq v := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (norm_sq_le v) (sq_nonneg _)

/-- On the support of the second derivative of the scalar profile,
the input potential lies in a bounded sublevel. -/
theorem profile_hessianBounds (hreg : Regular p U α β) (k : ℕ) (hd : 0 < δ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hb : 0 < b) (hl : ∀ x, b * ‖x‖ - C ≤ U x + L)
    (a z : ℝ) :
    ∃ α' β', 0 < α' ∧ α' ≤ β' ∧ hessianBounds (profile k δ t a L z ∘ U) α' β' := by
  obtain ⟨_, _, hs, hα, hβ, hB⟩ := hreg
  obtain ⟨M,hM⟩ := grad_bound hs ht.1 hb hl a
  have ht' := sub_pos.mpr ht.2
  have hβ' := hα.trans_le hβ
  let B := (1 - t) + (k : ℝ) * t * δ⁻¹
  let D := (k : ℝ) * t ^ 2 / δ ^ 2
  have ht0 := ht.1
  have hBt : 1 - t ≤ B := le_add_of_nonneg_right (by positivity)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨(1 - t) * α, B * β + D * M ^ 2, mul_pos ht' hα,
    (mul_le_mul hBt hβ hα.le (ht'.le.trans hBt)).trans
      (le_add_of_nonneg_right (by positivity)), fun x v => ?_⟩
  rw [hessian_comp hs (profile_deriv k hd t a L z) (first_deriv k hd t a L)]
  have hN : 0 ≤ normSq v := (sq_nonneg _).trans (norm_sq_le v)
  have hf := first_bounds k hd ht.1 a L (U x)
  have h2 := second_bounds k hd t a L (U x)
  have hq := hB x v
  have hq0 := (mul_nonneg hα.le hN).trans hq.1
  constructor
  · rw [mul_assoc]
    exact (mul_le_mul hf.1 hq.1 (by positivity) (ht'.le.trans hf.1)).trans
      (le_add_of_nonneg_right (mul_nonneg h2.1 (sq_nonneg _)))
  · rw [add_mul, mul_assoc, mul_assoc D]
    refine add_le_add (mul_le_mul hf.2 hq.2 hq0 (ht'.le.trans hBt)) ?_
    by_cases h : 0 ≤ R t a L (U x)
    · exact mul_le_mul h2.2 (hM x v h) (sq_nonneg _) hD
    · rw [second, slope_zero hd ((not_le.mp h).le.trans hd.le), mul_zero, zero_div, zero_mul]
      positivity

/-- One factor of the slope controls its square because the slope is in [0,1]. -/
theorem profile_rankOne (hreg : Regular p U α β) (k : ℕ) (hd : 0 < δ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (a L z : ℝ) (hr : 0 < r) :
    Curvature.RankOne (profile k δ t a L z ∘ U) (fun x => H δ t a L (U x) / r) k := by
  obtain ⟨_, _, hs, hα, _, hB⟩ := hreg
  intro x v
  have hdw := ((H_deriv δ t a L (U x)).div_const r).comp_hasFDerivAt x
    (hs.differentiable (by simp) x).hasFDerivAt
  change (k : ℝ) * (fderiv ℝ ((fun u => H δ t a L u / r) ∘ U) x v) ^ 2 ≤ _
  rw [hdw.fderiv]
  change (k : ℝ) * (slope δ (R t a L (U x)) * (-t) / r * fderiv ℝ U x v) ^ 2 ≤
    (H δ t a L (U x) / r) ^ 2 * _
  rw [hessian_comp hs (profile_deriv k hd t a L z) (first_deriv k hd t a L)]
  have hn : 0 ≤ normSq v := (sq_nonneg _).trans (norm_sq_le v)
  have hq := (mul_nonneg hα.le hn).trans (hB x v).1
  have hf := (sub_nonneg.mpr ht.2.le).trans (first_bounds k hd ht.1 a L (U x)).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (mul_nonneg hf hq)) (sq_nonneg _))
  have hσ := slope_bounds δ (R t a L (U x))
  have hh := H_pos hd t a L (U x)
  calc
    _ = ((k : ℝ) * (t / r * fderiv ℝ U x v) ^ 2) * slope δ (R t a L (U x)) ^ 2 := by ring
    _ ≤ ((k : ℝ) * (t / r * fderiv ℝ U x v) ^ 2) * slope δ (R t a L (U x)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hσ.1, hσ.2]) (by positivity)
    _ = _ := by
      unfold second
      field_simp

def normalize (q : Density n) : Density n := fun x => q x / (∫ y, q y)

private theorem integral_pos (hi : Integrable q) (hq : ∀ x, 0 < q x) :
    0 < ∫ x, q x := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hq x).le) hi,
    show Function.support q = univ from Set.eq_univ_of_forall fun x => (hq x).ne']
  exact isOpen_univ.measure_pos volume univ_nonempty

private theorem law_of_profile (hreg : Regular p U α β)
    (hi : Integrable q) (hq : ∀ x, 0 < q x)
    {G : ℝ → ℝ} (hc : ConvexOn ℝ univ G) (hm : Monotone G) (hs : Continuous G)
    (he : ∀ x, normalize q x = Real.exp (-G (U x))) : Law (normalize q) := by
  obtain ⟨hp, hu, hU, _⟩ := hreg
  have hlog (x : Vec n) : Real.log (p x) = -U x := by rw [hu, Real.log_exp]
  have hp' (x : Vec n) : 0 < p x := by rw [hu]; exact Real.exp_pos _
  have hconv : ConvexOn ℝ univ U := by
    have hh := hp.concave
    rw [show {x | 0 < p x} = univ from Set.eq_univ_of_forall hp'] at hh
    refine hh.neg.congr fun x _ => ?_
    simp only [Pi.neg_apply, hlog, neg_neg]
  have hpos (x : Vec n) : 0 < normalize q x := by rw [he]; exact Real.exp_pos _
  refine ⟨fun x => (hpos x).le, ?_, ?_, ?_, ?_⟩
  · rw [show normalize q = (fun x => Real.exp (-G (U x))) from funext he]
    exact (hs.comp hU.continuous).neg.rexp.upperSemicontinuous
  · intro x
    have hu' : U (-x) = U x := neg_injective (by rw [← hlog, ← hlog, hp.even])
    rw [he, he, hu']
  · rw [show {x | 0 < normalize q x} = univ from Set.eq_univ_of_forall hpos]
    have hgc : ConvexOn ℝ univ (G ∘ U) := by
      refine ⟨convex_univ, fun x hx y hy s u hs' hu' hsu => ?_⟩
      exact (hm (hconv.2 hx hy hs' hu' hsu)).trans
        (hc.2 (mem_univ _) (mem_univ _) hs' hu' hsu)
    refine hgc.neg.congr fun x _ => ?_
    rw [he, Real.log_exp]
    rfl
  · unfold normalize
    rw [integral_div, div_self (integral_pos hi hq).ne']

/-- At each positive scale, normalization adds a constant to the potential.
The one-sided exponential bound and t < 1 give the required regularity. -/
theorem smooth_mixed (hsm : Curvature.SmoothMixed) (hn : 1 ≤ n) (hk : 3 ≤ k)
    (hreg : Regular p U α β) (hd : 0 < δ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hb : 0 < b) (hl : ∀ x, b * ‖x‖ - C ≤ U x + L)
    (hr : 0 < r) (hA : 0 < A) (he : ∀ x, q x = A * raw k δ t a L (U x))
    (hi : Integrable q) :
    Law (normalize q) ∧
      WidthDual.MixedVariance (normalize q) (fun x => H δ t a L (U x) / r) k := by
  have hq (x : Vec n) : 0 < q x := by rw [he, raw]; positivity
  have hz := integral_pos hi hq
  let z := Real.log (∫ x, q x) - Real.log A
  let G := profile k δ t a L z
  have he' (x : Vec n) : normalize q x = Real.exp (-G (U x)) := by
    rw [normalize, he, raw]
    have hn' : -G (U x) = (Real.log A + -profile k δ t a L 0 (U x)) - Real.log (∫ y, q y) := by
      unfold G profile z
      ring
    rw [hn', Real.exp_sub, Real.exp_add, Real.exp_log hA, Real.exp_log hz]
  have hs := profile_smooth k hd t a L z
  have hLaw := law_of_profile hreg hi hq (profile_convex k hd t a L z)
    (profile_mono k hd ht a L z) hs.continuous he'
  obtain ⟨α', β', hα, hβ, hB⟩ := profile_hessianBounds hreg k hd ht hb hl a z
  have hU := hreg.2.2.1
  refine ⟨hLaw, hsm hn _ (G ∘ U) _ α' β' k hk
    ⟨hLaw, he', hs.comp hU, hα, hβ, hB⟩ ?_ ?_ (profile_rankOne hreg k hd ht a L z hr)⟩
  · exact ((H_smooth δ t a L).comp hU).div_const r
  · refine ⟨δ / r, max (2 * δ) (a + t * C) / r, div_pos hd hr, fun x =>
      ⟨div_le_div_of_nonneg_right (cap_lower hd _) hr.le,
        div_le_div_of_nonneg_right ((cap_upper hd _).trans ?_) hr.le⟩⟩
    apply max_le_max le_rfl
    have hu := hl x
    have hx : -C ≤ U x + L := by linarith [mul_nonneg hb.le (norm_nonneg x)]
    unfold R
    linarith [mul_le_mul_of_nonneg_left hx ht.1.le]

end SharpSlicing.WidthApprox

end
