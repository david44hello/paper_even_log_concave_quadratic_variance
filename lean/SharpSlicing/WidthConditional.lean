-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.WidthMoments

@[expose] public section
noncomputable section

namespace SharpSlicing.WidthMoments

open MeasureTheory Set Observation

/-! Conditional laws for Sections 7 and 9. The factor of order `k` in the
gamma density absorbs the possible pole of order two in the width tests. -/

variable {n k : ℕ} {f : Density n} {t a : ℝ}

private def kernel (f : Density n) (k : ℕ) (t a : ℝ) (x : Vec n) :=
  gammaDensity k (residual f t a x) * f x

private theorem gamma_eq (hk : 0 < k) (r : ℝ) :
    gammaDensity k r =
      1 / Real.Gamma ((k : ℝ) + 1) * max 0 r ^ k * Real.exp (-(max 0 r)) := by
  by_cases h : 0 ≤ r
  · simp [gammaDensity, ProbabilityTheory.gammaPDFReal, h, Real.rpow_natCast]
  · simp [gammaDensity, ProbabilityTheory.gammaPDFReal, h, max_eq_left (le_of_not_ge h),
      zero_pow hk.ne']

private theorem gamma_zero (hk : 0 < k) {r : ℝ} (hr : r ≤ 0) : gammaDensity k r = 0 := by
  simp [gamma_eq hk, max_eq_left hr, zero_pow hk.ne']

private theorem kernel_nonneg (hf : Law f) (k : ℕ) (t a : ℝ) (x : Vec n) :
    0 ≤ kernel f k t a x :=
  mul_nonneg (ProbabilityTheory.gammaPDFReal_nonneg (by positivity) zero_lt_one _) (hf.nonneg x)

private theorem kernel_pos_iff (hf : Law f) (hk : 0 < k) (t a : ℝ) (x : Vec n) :
    0 < kernel f k t a x ↔ 0 < f x ∧ 0 < residual f t a x := by
  constructor
  · intro h
    refine ⟨(hf.nonneg x).lt_of_ne (fun e => ?_), ?_⟩
    · simp [kernel, ← e] at h
    · by_contra! he
      simp [kernel, gamma_zero hk he] at h
  · rintro ⟨hx, hr⟩
    exact mul_pos (ProbabilityTheory.gammaPDFReal_pos (by positivity) zero_lt_one hr) hx

private theorem residual_pos_iff (f : Density n) (ht : 0 < t) (a : ℝ) (x : Vec n) :
    0 < residual f t a x ↔ potential f x < a / t := by
  rw [Observation.residual, sub_pos, mul_comm, lt_div_iff₀ ht]

private theorem integrable_trunc (hf : Law f) (ht : 0 < t) (ha : 0 < a)
    {P : ℝ → ℝ} (hP : Continuous P) :
    Integrable (fun x => P (max 0 (residual f t a x)) * f x) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := a)).exists_bound_of_continuousOn
    hP.continuousOn
  have hV : Measurable (potential f) := measurable_const.sub hf.upper.measurable.log
  have hR : Measurable (residual f t a) := measurable_const.sub (measurable_const.mul hV)
  refine (hf.int.const_mul C).mono'
    ((hP.measurable.comp (measurable_const.max hR)).mul hf.upper.measurable).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rcases (hf.nonneg x).eq_or_lt with h | h
  · simp [← h]
  · rw [norm_mul, Real.norm_of_nonneg h.le]
    refine mul_le_mul_of_nonneg_right (hC _ ⟨le_max_left _ _, max_le ha.le ?_⟩) h.le
    exact sub_le_self _ (mul_nonneg ht.le (hf.potential_nonneg h))

/-- A test admitting a continuous extension after multiplication by `r²`
is integrable against the unnormalized conditional law. -/
private theorem integrable_kernel_test (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (F P : ℝ → ℝ) (hP : Continuous P) (he : ∀ r : ℝ, 0 < r → F r * r^2 = P r) :
    Integrable (fun x => F (residual f t a x) * kernel f k t a x) := by
  let Q (r : ℝ) := P r * (1 / Real.Gamma ((k : ℝ) + 1) * r^(k-2) * Real.exp (-r))
  have hQ : Continuous Q := by unfold Q; fun_prop
  refine (integrable_trunc hf ht ha hQ).congr (ae_of_all _ fun x => ?_)
  let r := residual f t a x
  change Q (max 0 r) * f x = F r * (gammaDensity k r * f x)
  rw [gamma_eq (by omega : 0 < k)]
  rcases le_or_gt r 0 with hr | hr
  · simp [Q, max_eq_left hr, zero_pow (by omega : k - 2 ≠ 0), zero_pow (by omega : k ≠ 0)]
  · have hpow : r^k = r^2 * r^(k-2) := by rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ k)]
    unfold Q
    rw [max_eq_right hr.le, ← he r hr, hpow]
    ring

private theorem integrable_kernel (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    Integrable (kernel f k t a) := by
  simpa using integrable_kernel_test hf hk ht ha (fun _ => 1) (fun r => r^2)
    (by fun_prop) (by simp)

private theorem support_measure_pos (hf : Law f) (ht : 0 < t) (ha : 0 < a)
    {u : Vec n → ℝ} (hu : ∀ x, 0 < f x → 0 < residual f t a x → 0 < u x) :
    0 < volume (Function.support u) := by
  have h : 0 < a / t := div_pos ha ht
  have hb := hf.sublevel_body (half_pos h)
  refine (isOpen_interior.measure_pos volume hb.full).trans_le (measure_mono ?_)
  intro x hx
  obtain ⟨hfx, hV⟩ := interior_subset hx
  exact (hu x hfx ((residual_pos_iff f ht a x).mpr (hV.trans_lt (half_lt_self h)))).ne'

/-- The observation density is strictly positive at every positive observation. -/
theorem observation_pos (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    0 < observation f k t a := by
  apply (integral_pos_iff_support_of_nonneg (kernel_nonneg hf k t a)
    (integrable_kernel hf hk ht ha)).mpr
  exact support_measure_pos hf ht ha fun x hx hr =>
    (kernel_pos_iff hf (by omega : 0 < k) t a x).mpr ⟨hx, hr⟩

theorem cond_pos_iff (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) (x : Vec n) :
    0 < Observation.cond f k t a x ↔ 0 < f x ∧ 0 < residual f t a x := by
  change 0 < kernel f k t a x / observation f k t a ↔ _
  rw [lt_div_iff₀ (observation_pos hf hk ht ha), zero_mul, kernel_pos_iff hf (by omega : 0 < k)]

/-- The strict cut defining the positive set lies in a compact sublevel. -/
theorem cond_support (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    {x | 0 < Observation.cond f k t a x} = {x | 0 < f x ∧ potential f x < a / t} := by
  ext x
  simp only [mem_ofPred_eq, cond_pos_iff hf hk ht ha, residual_pos_iff f ht a]

private theorem cond_nonneg (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (x : Vec n) : 0 ≤ Observation.cond f k t a x :=
  div_nonneg (kernel_nonneg hf k t a x) (observation_pos hf hk ht ha).le

theorem cond_support_bounded (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    Bornology.IsBounded (Function.support (Observation.cond f k t a)) := by
  refine (hf.sublevel_body (div_pos ha ht)).compact.isBounded.subset ?_
  intro x hx
  have hp : x ∈ {y | 0 < Observation.cond f k t a y} :=
    (cond_nonneg hf hk ht ha x).lt_of_ne' hx
  rw [cond_support hf hk ht ha] at hp
  exact ⟨hp.1, hp.2.le⟩

/-- Removing at most two powers of the residual leaves an integrable density.
Only the values of the test at positive arguments matter. -/
theorem integrable_residual_test (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (F P : ℝ → ℝ) (hP : Continuous P) (he : ∀ r : ℝ, 0 < r → F r * r^2 = P r) :
    Integrable (fun x => F (residual f t a x) * Observation.cond f k t a x) := by
  simpa only [Observation.cond, kernel, Observation.residual, mul_div_assoc] using
    (integrable_kernel_test hf hk ht ha F P hP he).div_const (observation f k t a)

theorem widthMean_pos (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    0 < widthMean f k t a := by
  have hi := integrable_residual_test hf hk ht ha (fun r => r) (fun r => r * r^2)
    (by fun_prop) (by intros; rfl)
  have hn : 0 ≤ (fun x => residual f t a x * Observation.cond f k t a x) := by
    intro x
    rcases (cond_nonneg hf hk ht ha x).eq_or_lt with h | h
    · simp [← h]
    · exact mul_nonneg ((cond_pos_iff hf hk ht ha x).mp h).2.le h.le
  apply (integral_pos_iff_support_of_nonneg hn hi).mpr
  exact support_measure_pos hf ht ha fun x hx hr =>
    mul_pos hr ((cond_pos_iff hf hk ht ha x).mpr ⟨hx, hr⟩)

theorem normWidth_pos (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    ∀ᵐ x ∂volume, 0 < Observation.cond f k t a x → 0 < normWidth f k t a x :=
  ae_of_all _ fun x hx =>
    div_pos ((cond_pos_iff hf hk ht ha x).mp hx).2 (widthMean_pos hf hk ht ha)

theorem avg_normWidth (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    avg (Observation.cond f k t a) (normWidth f k t a) = 1 := by
  simp only [avg, normWidth, div_mul_eq_mul_div, integral_div]
  exact div_self (widthMean_pos hf hk ht ha).ne'

/-- Transfer the integrability statement to the normalized width. -/
theorem integrable_normWidth_test (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    (F P : ℝ → ℝ) (hP : Continuous P) (he : ∀ r : ℝ, 0 < r → F r * r^2 = P r) :
    Integrable (fun x => F (normWidth f k t a x) * Observation.cond f k t a x) := by
  let m := widthMean f k t a
  have hm : 0 < m := widthMean_pos hf hk ht ha
  refine integrable_residual_test hf hk ht ha (fun r => F (r / m))
    (fun r => P (r / m) * m^2) (by fun_prop) ?_
  intro r hr
  rw [← he _ (div_pos hr hm), mul_assoc, ← mul_pow, div_mul_cancel₀ r hm.ne']

theorem integrable_dValue (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    Integrable (fun x => (normWidth f k t a x - 1)^2 * Observation.cond f k t a x) :=
  integrable_normWidth_test hf hk ht ha (fun w => (w - 1)^2) (fun w => (w - 1)^2 * w^2)
    (by fun_prop) (by intros; rfl)

theorem integrable_H (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    Integrable (fun x => H (normWidth f k t a x) * Observation.cond f k t a x) := by
  refine integrable_normWidth_test hf hk ht ha H (fun w => (w - 1)^2 * w) (by fun_prop) ?_
  intro r hr
  rw [← mul_H hr]
  ring

theorem integrable_var_H (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) (z : ℝ) :
    Integrable (fun x => (H (normWidth f k t a x) - z)^2 * Observation.cond f k t a x) := by
  refine integrable_normWidth_test hf hk ht ha (fun w => (H w - z)^2)
    (fun w => ((w - 1)^2 - w*z)^2) (by fun_prop) ?_
  intro r hr
  rw [← mul_H hr]
  ring

theorem integrable_cross (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    Integrable (fun x => normWidth f k t a x ^ 2 * (normWidth f k t a x - 1) *
      Observation.cond f k t a x) :=
  integrable_normWidth_test hf hk ht ha (fun w => w^2 * (w - 1))
    (fun w => w^2 * (w - 1) * w^2) (by fun_prop) (by intros; rfl)

/-! The kernel is a continuous nondecreasing function of the original density
for `0 < t ≤ 1`. Clipping its argument below at `exp b`, where
`b = log (f 0) - a/t`, takes care of the boundary and of points where `f = 0`. -/

private def profile (k : ℕ) (t b s : ℝ) :=
  let u := Real.log (max (Real.exp b) s)
  1 / Real.Gamma ((k : ℝ) + 1) * (t * (u - b))^k * Real.exp (t*b + (1-t)*u)

private theorem profile_continuous (k : ℕ) (t b : ℝ) : Continuous (profile k t b) := by
  have hl : Continuous (fun s : ℝ => Real.log (max (Real.exp b) s)) :=
    (continuous_const.max continuous_id').log fun s =>
      ((Real.exp_pos b).trans_le (le_max_left _ s)).ne'
  unfold profile
  exact (continuous_const.mul ((continuous_const.mul
    (hl.sub continuous_const)).pow k)).mul
      (continuous_const.add (continuous_const.mul hl)).rexp

private theorem profile_monotone (k : ℕ) (ht : 0 < t) (ht' : t ≤ 1) (b : ℝ) :
    Monotone (profile k t b) := by
  intro x y hxy
  have hlog := Real.log_le_log ((Real.exp_pos b).trans_le (le_max_left _ x))
    (max_le_max_left _ hxy)
  have hlow : b ≤ Real.log (max (Real.exp b) x) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos b).trans_le (le_max_left _ x))).mpr (le_max_left _ _)
  have hlow' := hlow.trans hlog
  have hg := Real.Gamma_pos_of_pos (show 0 < (k : ℝ) + 1 by positivity)
  have hn := sub_nonneg.mpr ht'
  have hx := sub_nonneg.mpr hlow
  have hy := sub_nonneg.mpr hlow'
  dsimp only [profile]
  gcongr

private theorem residual_eq (f : Density n) (ht : 0 < t) (a : ℝ) (x : Vec n) :
    residual f t a x = t * (Real.log (f x) - (Real.log (f 0) - a/t)) := by
  unfold Observation.residual potential
  field_simp
  ring

private theorem kernel_formula (hk : 0 < k) (ht : 0 < t) {x : Vec n}
    (hx : 0 < f x) (hr : 0 < residual f t a x) :
    kernel f k t a x = 1 / Real.Gamma ((k : ℝ) + 1) * residual f t a x ^ k *
      Real.exp (t * (Real.log (f 0) - a/t) + (1-t) * Real.log (f x)) := by
  have he : t * (Real.log (f 0) - a/t) + (1-t) * Real.log (f x) =
      -residual f t a x + Real.log (f x) := by rw [residual_eq f ht]; ring
  rw [he, Real.exp_add, Real.exp_log hx, kernel, gamma_eq hk, max_eq_right hr.le, mul_assoc]

private theorem kernel_eq_profile (hf : Law f) (hk : 0 < k) (ht : 0 < t) (a : ℝ) (x : Vec n) :
    kernel f k t a x = profile k t (Real.log (f 0) - a/t) (f x) := by
  let b := Real.log (f 0) - a/t
  have hcut : b < Real.log (f x) ↔ 0 < residual f t a x := by
    rw [residual_pos_iff f ht, potential, sub_lt_comm]
  change kernel f k t a x = profile k t b (f x)
  rcases le_or_gt (f x) (Real.exp b) with h | h
  · have hz : kernel f k t a x = 0 := by
      refine le_antisymm (not_lt.mp fun hp => ?_) (kernel_nonneg hf k t a x)
      obtain ⟨hx, hr⟩ := (kernel_pos_iff hf hk t a x).mp hp
      exact h.not_gt ((Real.lt_log_iff_exp_lt hx).mp (hcut.mpr hr))
    simp [hz, profile, max_eq_left h, zero_pow hk.ne']
  · have hx := (Real.exp_pos b).trans h
    have hr := hcut.mp ((Real.lt_log_iff_exp_lt hx).mpr h)
    rw [kernel_formula hk ht hx hr, residual_eq f ht]
    simp only [profile, max_eq_right h.le, b]

private theorem cond_upper (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    UpperSemicontinuous (Observation.cond f k t a) := by
  let b := Real.log (f 0) - a/t
  let Q (s : ℝ) := profile k t b s / observation f k t a
  have he : Observation.cond f k t a = Q ∘ f := by
    funext x
    change kernel f k t a x / observation f k t a = Q (f x)
    rw [kernel_eq_profile hf (by omega : 0 < k) ht]
  have hcont : Continuous Q := (profile_continuous k t b).div_const _
  have hmono : Monotone Q := fun _ _ hxy =>
    div_le_div_of_nonneg_right (profile_monotone k ht ht' b hxy) (observation_pos hf hk ht ha).le
  rw [he]
  exact hcont.comp_upperSemicontinuous hf.upper hmono

/-- On its positive set the density is proportional to
`exp (-(1-t) V) * (a - t V)^k`. -/
theorem cond_formula (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a)
    {x : Vec n} (hx : 0 < Observation.cond f k t a x) :
    Observation.cond f k t a x =
      (f 0 * Real.exp (-a) / Real.Gamma ((k : ℝ) + 1) / observation f k t a) *
        Real.exp (-(1-t) * potential f x) * residual f t a x ^ k := by
  obtain ⟨hfx, hr⟩ := (cond_pos_iff hf hk ht ha x).mp hx
  have he : t * (Real.log (f 0) - a/t) + (1-t) * Real.log (f x) =
      Real.log (f 0) + (-a) + (-(1-t) * potential f x) := by
    unfold potential
    field_simp
    ring
  change kernel f k t a x / observation f k t a = _
  rw [kernel_formula (by omega : 0 < k) ht hfx hr, he, Real.exp_add, Real.exp_add,
    Real.exp_log hf.pos_zero]
  ring

private theorem residual_concave (hf : Law f) (ht : 0 < t) (a : ℝ) :
    ConcaveOn ℝ {x | 0 < f x} (residual f t a) := by
  refine ((hf.concave.smul ht.le).add_const (a - t * Real.log (f 0))).congr ?_
  intro x _
  simp only [Pi.add_apply, smul_eq_mul, Observation.residual, potential]
  ring

private theorem log_residual_concave (hf : Law f) (ht : 0 < t) (a : ℝ) :
    ConcaveOn ℝ {x | 0 < f x ∧ 0 < residual f t a x} (fun x => Real.log (residual f t a x)) := by
  have hR := residual_concave hf ht a
  refine ⟨hR.convex_gt 0, ?_⟩
  intro x hx y hy u v hu hv huv
  have hl := strictConcaveOn_log_Ioi.concaveOn
  exact (hl.2 hx.2 hy.2 hu hv huv).trans
    (Real.log_le_log (hl.1 hx.2 hy.2 hu hv huv) (hR.2 hx.1 hy.1 hu hv huv))

theorem cond_log_concave (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    ConcaveOn ℝ {x | 0 < Observation.cond f k t a x}
      (fun x => Real.log (Observation.cond f k t a x)) := by
  have hs : {x | 0 < Observation.cond f k t a x} =
      {x | 0 < f x ∧ 0 < residual f t a x} := Set.ext (cond_pos_iff hf hk ht ha)
  rw [hs]
  have hl := log_residual_concave hf ht a
  have hf' := hf.concave.subset (s := {x | 0 < f x ∧ 0 < residual f t a x})
    (fun _ hx => hx.1) hl.1
  let C := f 0 * Real.exp (-a) / Real.Gamma ((k : ℝ) + 1) / observation f k t a
  have hC : 0 < C := div_pos (div_pos (mul_pos hf.pos_zero (Real.exp_pos _))
    (Real.Gamma_pos_of_pos (by positivity))) (observation_pos hf hk ht ha)
  refine (((hl.smul (Nat.cast_nonneg (α := ℝ) k)).add
    (hf'.smul (sub_nonneg.mpr ht'))).add_const
      (Real.log C - (1-t) * Real.log (f 0))).congr ?_
  intro x hx
  have hp := (cond_pos_iff hf hk ht ha x).mpr hx
  dsimp only [Pi.add_apply, smul_eq_mul]
  have he : Observation.cond f k t a x =
      C * Real.exp (-(1-t) * potential f x) * residual f t a x ^ k := cond_formula hf hk ht ha hp
  rw [he, Real.log_mul (mul_pos hC (Real.exp_pos _)).ne'
    (pow_pos hx.2 k).ne', Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
  unfold potential
  ring

/-- The conditional density is a law, including at the endpoint `t = 1`. -/
theorem cond_law (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    Law (Observation.cond f k t a) where
  nonneg := cond_nonneg hf hk ht ha
  upper := cond_upper hf hk ht ht' ha
  even := by intro x; simp only [Observation.cond, potential, hf.even]
  concave := cond_log_concave hf hk ht ht' ha
  mass := by
    unfold Observation.cond
    rw [integral_div]
    exact div_self (observation_pos hf hk ht ha).ne'

/-- In particular the density divided by the squared residual is integrable. -/
theorem integrable_cond_div_residual_sq (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    Integrable (fun x => Observation.cond f k t a x / residual f t a x ^ 2) := by
  simpa only [div_eq_inv_mul] using
    integrable_residual_test hf hk ht ha (fun r => (r^2)⁻¹) (fun _ => 1) continuous_const
      (fun r hr => inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'))

/-- The seven law and moment inputs of `bracket_bound_of_mixvar`, in order.
The dimension is unrestricted. -/
theorem conditional_hypotheses (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0 : ℝ) 1) (ha : 0 < a) :
    let g := Observation.cond f k t a
    let w := normWidth f k t a
    Law g ∧
    (∀ᵐ x ∂volume, 0 < g x → 0 < w x) ∧
    avg g w = 1 ∧
    Integrable (fun x => (w x - 1)^2 * g x) ∧
    Integrable (fun x => H (w x) * g x) ∧
    Integrable (fun x => (H (w x) - zValue g w)^2 * g x) ∧
    Integrable (fun x => w x ^ 2 * (w x - 1) * g x) :=
  ⟨cond_law hf hk ht.1 ht.2 ha, normWidth_pos hf hk ht.1 ha, avg_normWidth hf hk ht.1 ha,
    integrable_dValue hf hk ht.1 ha, integrable_H hf hk ht.1 ha,
    integrable_var_H hf hk ht.1 ha _, integrable_cross hf hk ht.1 ha⟩

end SharpSlicing.WidthMoments

end
