-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

namespace SharpSlicing.WidthApprox

open MeasureTheory Filter Set
open scoped Topology ContDiff

/- A smooth replacement for the width and its logarithm. The logarithm
has derivative exactly the reciprocal of the replacement width. -/

def slope (δ s : ℝ) := Real.smoothTransition ((s - δ) / δ)

def cap (δ s : ℝ) := 2 * δ + ∫ x in 2 * δ..s, slope δ x

def logCap (δ s : ℝ) := Real.log (2 * δ) + ∫ x in 2 * δ..s, (cap δ x)⁻¹

variable {δ s : ℝ}

theorem slope_smooth (δ : ℝ) : ContDiff ℝ ∞ (slope δ) := by
  unfold slope
  exact Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞
    (fun x : ℝ => (x - δ) / δ))

theorem slope_zero (hd : 0 < δ) (hs : s ≤ δ) : slope δ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hs) hd.le)

theorem slope_bounds (δ s : ℝ) : 0 ≤ slope δ s ∧ slope δ s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem primitive {g : ℝ → ℝ} (hg : Continuous g) (c b s : ℝ) :
    HasDerivAt (fun z => c + ∫ x in b..z, g x) (g s) s :=
  (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add c

private theorem smooth_of_deriv {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ f := by
  rw [contDiff_infty_iff_deriv, show deriv f = g from funext fun x => (h x).deriv]
  exact ⟨fun x => (h x).differentiableAt, hg⟩

theorem cap_deriv (δ s : ℝ) : HasDerivAt (cap δ) (slope δ s) s :=
  primitive (slope_smooth δ).continuous _ _ _

theorem cap_smooth (δ : ℝ) : ContDiff ℝ ∞ (cap δ) :=
  smooth_of_deriv (cap_deriv δ) (slope_smooth δ)

theorem cap_mono (δ : ℝ) : Monotone (cap δ) := by
  apply monotone_of_deriv_nonneg ((cap_smooth δ).differentiable (by simp))
  intro x
  rw [(cap_deriv δ x).deriv]
  exact (slope_bounds δ x).1

theorem cap_eq (hd : 0 < δ) (hs : 2 * δ ≤ s) : cap δ s = s := by
  have h : ∫ x in 2 * δ..s, slope δ x = id s - id (2 * δ) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
      ((slope_smooth δ).continuous.intervalIntegrable _ _)
    intro x hx
    rw [uIcc_of_le hs] at hx
    rw [slope, Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr
      (by linarith [hx.1]))]
    exact hasDerivAt_id _
  rw [cap, h, id_eq, id_eq]
  ring

theorem cap_lower (hd : 0 < δ) (s : ℝ) : δ ≤ cap δ s := by
  have h : Antitone (fun x => cap δ x - x) := by
    have d (x : ℝ) : HasDerivAt (fun z => cap δ z - z) (slope δ x - 1) x :=
      (cap_deriv δ x).sub (hasDerivAt_id' x)
    apply antitone_of_deriv_nonpos (fun x => (d x).differentiableAt)
    intro x
    rw [(d x).deriv]
    exact sub_nonpos.mpr (slope_bounds δ x).2
  have hδ : δ ≤ cap δ δ := by
    have he := h (show δ ≤ 2 * δ by linarith)
    dsimp only at he
    rw [cap_eq hd le_rfl] at he
    linarith
  rcases le_total δ s with hs | hs
  · exact hδ.trans (cap_mono δ hs)
  have he : ∫ x in s..δ, slope δ x = cap δ δ - cap δ s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => cap_deriv δ x)
      ((slope_smooth δ).continuous.intervalIntegrable _ _)
  have hz : ∫ x in s..δ, slope δ x = (fun _ : ℝ => (0 : ℝ)) δ - 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun _ => (0 : ℝ)) _
      ((slope_smooth δ).continuous.intervalIntegrable _ _)
    intro x hx
    rw [uIcc_of_le hs] at hx
    rw [slope_zero hd hx.2]
    exact hasDerivAt_const _ _
  rw [he] at hz
  linarith

theorem cap_pos (hd : 0 < δ) (s : ℝ) : 0 < cap δ s := hd.trans_le (cap_lower hd s)

theorem cap_upper (hd : 0 < δ) (s : ℝ) : cap δ s ≤ max (2 * δ) s := by
  rw [← cap_eq hd (le_max_left _ s)]
  exact cap_mono δ (le_max_right _ _)

theorem logCap_deriv (hd : 0 < δ) (s : ℝ) :
    HasDerivAt (logCap δ) (cap δ s)⁻¹ s :=
  primitive ((cap_smooth δ).continuous.inv₀ fun x => (cap_pos hd x).ne') _ _ _

theorem logCap_smooth (hd : 0 < δ) : ContDiff ℝ ∞ (logCap δ) :=
  smooth_of_deriv (logCap_deriv hd) ((cap_smooth δ).inv fun x => (cap_pos hd x).ne')

theorem logCap_eq (hd : 0 < δ) (hs : 2 * δ ≤ s) : logCap δ s = Real.log s := by
  have h : ∫ x in 2 * δ..s, (cap δ x)⁻¹ = Real.log s - Real.log (2 * δ) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
      (((cap_smooth δ).continuous.inv₀ fun x => (cap_pos hd x).ne').intervalIntegrable _ _)
    intro x hx
    rw [uIcc_of_le hs] at hx
    rw [Pi.inv_apply, cap_eq hd hx.1]
    exact Real.hasDerivAt_log (by linarith [hx.1] : x ≠ 0)
  rw [logCap, h]
  ring

/-- The weight can absorb two inverse powers of the smoothed width.
The comparison follows from monotonicity of the difference of the logarithms. -/
theorem exp_logCap_le (hd : 0 < δ) (s : ℝ) : Real.exp (logCap δ s) ≤ cap δ s := by
  rw [← Real.le_log_iff_exp_le (cap_pos hd _)]
  have d (x : ℝ) := (logCap_deriv hd x).sub ((cap_deriv δ x).log (cap_pos hd x).ne')
  have h : Monotone (fun x => logCap δ x - Real.log (cap δ x)) := by
    apply monotone_of_deriv_nonneg (fun x => (d x).differentiableAt)
    intro x
    rw [(d x).deriv, ← one_div, sub_nonneg]
    exact div_le_div_of_nonneg_right (slope_bounds δ x).2 (cap_pos hd x).le
  have he := h (le_max_left s (2 * δ))
  dsimp only at he
  rw [logCap_eq hd (le_max_right _ _), cap_eq hd (le_max_right _ _)] at he
  linarith

/- The scalar input u is the original regular potential. L shifts it to
the normalization of the target potential, z normalizes the output law. -/

def R (t a L u : ℝ) := a - t * (u + L)
def H (δ t a L u : ℝ) := cap δ (R t a L u)

/-- The potential of the smooth law as a function of the input potential. -/
def profile (k : ℕ) (δ t a L z u : ℝ) :=
  (1 - t) * (u + L) - k * logCap δ (R t a L u) + z

def first (k : ℕ) (δ t a L u : ℝ) :=
  (1 - t) + (k : ℝ) * t * (H δ t a L u)⁻¹

def second (k : ℕ) (δ t a L u : ℝ) :=
  (k : ℝ) * t ^ 2 * slope δ (R t a L u) / H δ t a L u ^ 2

variable {t : ℝ}

theorem H_pos (hd : 0 < δ) (t a L u : ℝ) : 0 < H δ t a L u :=
  cap_pos hd _

theorem H_smooth (δ t a L : ℝ) : ContDiff ℝ ∞ (H δ t a L) :=
  (cap_smooth δ).comp (by unfold R; fun_prop : ContDiff ℝ ∞ (R t a L))

theorem profile_smooth (k : ℕ) (hd : 0 < δ) (t a L z : ℝ) :
    ContDiff ℝ ∞ (profile k δ t a L z) := by
  have hc := (logCap_smooth hd).comp (by unfold R; fun_prop : ContDiff ℝ ∞ (R t a L))
  unfold profile
  exact ((contDiff_const.mul (contDiff_id.add contDiff_const)).sub
    (contDiff_const.mul hc)).add contDiff_const

theorem R_deriv (t a L u : ℝ) : HasDerivAt (R t a L) (-t) u := by
  have h := (((hasDerivAt_id' u).add_const L).const_mul t).const_sub a
  rw [mul_one] at h
  exact h

theorem H_deriv (δ t a L u : ℝ) :
    HasDerivAt (H δ t a L) (slope δ (R t a L u) * (-t)) u :=
  (cap_deriv δ _).comp u (R_deriv t a L u)

theorem profile_deriv (k : ℕ) (hd : 0 < δ) (t a L z u : ℝ) :
    HasDerivAt (profile k δ t a L z) (first k δ t a L u) u := by
  have h₁ := ((hasDerivAt_id' u).add_const L).const_mul (1 - t)
  have h₂ := ((logCap_deriv hd _).comp u (R_deriv t a L u)).const_mul (k : ℝ)
  convert (h₁.sub h₂).add_const z using 1
  · rfl
  unfold first H
  ring

theorem first_deriv (k : ℕ) (hd : 0 < δ) (t a L u : ℝ) :
    HasDerivAt (first k δ t a L) (second k δ t a L u) u := by
  have h := (H_deriv δ t a L u).inv (H_pos hd t a L u).ne'
  convert (h.const_mul ((k : ℝ) * t)).const_add (1 - t) using 1
  · rfl
  unfold second
  ring

theorem first_bounds (k : ℕ) (hd : 0 < δ) (ht : 0 < t) (a L u : ℝ) :
    1 - t ≤ first k δ t a L u ∧
      first k δ t a L u ≤ (1 - t) + k * t * δ⁻¹ := by
  have hp := H_pos hd t a L u
  unfold first
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (inv_anti₀ hd (cap_lower hd (R t a L u))) (by positivity))

theorem second_bounds (k : ℕ) (hd : 0 < δ) (t a L u : ℝ) :
    0 ≤ second k δ t a L u ∧ second k δ t a L u ≤ k * t ^ 2 / δ ^ 2 := by
  have hs := slope_bounds δ (R t a L u)
  unfold second
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) hs.1) (sq_nonneg _)
  · refine div_le_div₀ (by positivity) (mul_le_of_le_one_right (by positivity) hs.2)
      (by positivity) ?_
    exact pow_le_pow_left₀ hd.le (cap_lower hd _) _

theorem profile_mono (k : ℕ) (hd : 0 < δ) (ht : t ∈ Ioo (0 : ℝ) 1) (a L z : ℝ) :
    Monotone (profile k δ t a L z) := by
  apply monotone_of_deriv_nonneg ((profile_smooth k hd t a L z).differentiable (by simp))
  intro u
  rw [(profile_deriv k hd t a L z u).deriv]
  exact (sub_nonneg.mpr ht.2.le).trans (first_bounds k hd ht.1 a L u).1

theorem profile_convex (k : ℕ) (hd : 0 < δ) (t a L z : ℝ) :
    ConvexOn ℝ univ (profile k δ t a L z) := by
  have h₁ : deriv (profile k δ t a L z) = first k δ t a L :=
    funext fun u => (profile_deriv k hd t a L z u).deriv
  refine convexOn_of_deriv2_nonneg' convex_univ
    ((profile_smooth k hd t a L z).differentiable (by simp)).differentiableOn ?_ ?_
  · rw [h₁]
    exact fun u _ => (first_deriv k hd t a L u).differentiableAt.differentiableWithinAt
  · intro u _
    change 0 ≤ deriv (deriv (profile k δ t a L z)) u
    rw [h₁, (first_deriv k hd t a L u).deriv]
    exact (second_bounds k hd t a L u).1

def raw (k : ℕ) (δ t a L u : ℝ) := Real.exp (-profile k δ t a L 0 u)

theorem raw_eq (k : ℕ) (δ t a L u : ℝ) :
    raw k δ t a L u = Real.exp (-(1 - t) * (u + L)) *
      Real.exp (logCap δ (R t a L u)) ^ k := by
  rw [raw, ← Real.exp_natCast_mul, ← Real.exp_add]
  unfold profile
  congr 1
  ring

theorem raw_le (k : ℕ) (hd : 0 < δ) (t a L u : ℝ) :
    raw k δ t a L u ≤ Real.exp (-(1 - t) * (u + L)) * H δ t a L u ^ k := by
  rw [raw_eq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
    (exp_logCap_le hd _) k) (Real.exp_pos _).le

end SharpSlicing.WidthApprox

end
