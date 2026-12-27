-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SignalPrekopa
public import SharpSlicing.WidthConditional

@[expose] public section
noncomputable section

namespace SharpSlicing.WidthPower

open MeasureTheory Filter Set Observation Signal WidthMoments
open scoped Topology

/-! Section 9. The section powers, their log-concavity and the two scalar
bounds on the normalized conditional width. -/

variable {n j k : ℕ} {f : Density n} {t a : ℝ}

/-- Restrict the exponential weight to the effective domain, also at `t = 1`. -/
def weight (f : Density n) (t : ℝ) (x : Vec n) :=
  if 0 < f x then Real.exp (-(1-t) * potential f x) else 0

/-- The joint integrand whose marginal gives the section power. -/
def slice (f : Density n) (j : ℕ) (t : ℝ) (z : ℝ × Vec n) :=
  weight f t z.2 * max 0 (residual f t z.1 z.2) ^ j

/-- The section power `P_j(a)` of Section 9, used for positive integer `j`. -/
def sectionPower (f : Density n) (j : ℕ) (t a : ℝ) :=
  ∫ x, slice f j t (a,x)

private theorem weight_nonneg (f : Density n) (t : ℝ) (x : Vec n) : 0 ≤ weight f t x := by
  unfold weight
  split <;> positivity

private theorem slice_nonneg (f : Density n) (j : ℕ) (t : ℝ) (z : ℝ × Vec n) :
    0 ≤ slice f j t z :=
  mul_nonneg (weight_nonneg f t z.2) (pow_nonneg (le_max_left _ _) _)

private theorem slice_pos_iff (hj : 0 < j) (z : ℝ × Vec n) :
    0 < slice f j t z ↔ 0 < f z.2 ∧ 0 < residual f t z.1 z.2 := by
  by_cases hx : 0 < f z.2
  · rcases le_or_gt (residual f t z.1 z.2) 0 with hr | hr
    · simp [slice, max_eq_left hr, zero_pow hj.ne', not_lt.mpr hr]
    · simp only [slice, weight, max_eq_right hr.le, hx, hr, and_self]
      exact iff_true_intro (mul_pos (Real.exp_pos _) (pow_pos hr _))
  · simp [slice, weight, hx]

private theorem slice_measurable (hf : Law f) (j : ℕ) (t a : ℝ) :
    Measurable (fun x => slice f j t (a,x)) := by
  have hV : Measurable (potential f) := measurable_const.sub hf.upper.measurable.log
  have hR : Measurable (residual f t a) := measurable_const.sub (measurable_const.mul hV)
  have hw : Measurable (weight f t) :=
    Measurable.ite (measurableSet_lt measurable_const hf.upper.measurable)
      (measurable_const.mul hV).exp measurable_const
  exact hw.mul ((measurable_const.max hR).pow_const j)

private theorem slice_bound (hf : Law f) (hj : 0 < j) (ht : t ∈ Ioc (0 : ℝ) 1) (a : ℝ) :
    BoxBound (fun x => slice f j t (a,x)) := by
  obtain ⟨R,hR⟩ := (hf.sublevel_body (show 0 < max (a/t) 1 from
    lt_max_of_lt_right zero_lt_one)).compact.isBounded.exists_norm_le
  have ha : 0 ≤ max 0 a := le_max_left _ _
  refine ⟨R, max 0 a ^ j, pow_nonneg ha _, fun x => ⟨?_, ?_⟩⟩
  · rcases le_or_gt (slice f j t (a,x)) 0 with h | h
    · exact h.trans (pow_nonneg ha _)
    have hx := ((slice_pos_iff hj (a,x)).mp h).1
    have hV := hf.potential_nonneg hx
    have hw : weight f t x ≤ 1 := by
      rw [weight, ite_eq_left hx, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr ht.2)) hV
    have hle : residual f t a x ≤ a := sub_le_self _ (mul_nonneg ht.1.le hV)
    exact (mul_le_of_le_one_left (pow_nonneg (le_max_left _ _) _) hw).trans
      (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl hle) _)
  · intro h i
    obtain ⟨hx,hr⟩ := (slice_pos_iff hj (a,x)).mp h
    have hV : potential f x < a/t := by
      rw [lt_div_iff₀ ht.1, mul_comm]
      exact sub_pos.mp hr
    exact (norm_le_pi_norm x i).trans (hR x ⟨hx,hV.le.trans (le_max_left _ _)⟩)

private theorem slice_integrable (hf : Law f) (hj : 0 < j) (ht : t ∈ Ioc (0 : ℝ) 1)
    (a : ℝ) : Integrable (fun x => slice f j t (a,x)) :=
  (slice_bound hf hj ht a).int (fun _ => slice_nonneg _ _ _ _) (slice_measurable hf j t a)

/-- A smaller sublevel has positive volume and lies inside the strict cut. -/
theorem sectionPower_pos (hf : Law f) (hj : 0 < j) (ht : t ∈ Ioc (0 : ℝ) 1) (ha : 0 < a) :
    0 < sectionPower f j t a := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => slice_nonneg _ _ _ _)
    (slice_integrable hf hj ht a)).mpr
  have h := div_pos ha ht.1
  have hb := hf.sublevel_body (half_pos h)
  refine (isOpen_interior.measure_pos volume hb.full).trans_le (measure_mono ?_)
  intro x hx
  obtain ⟨hfx,hV⟩ := interior_subset hx
  refine ((slice_pos_iff hj (a,x)).mpr ⟨hfx, ?_⟩).ne'
  apply sub_pos.mpr
  rw [mul_comm]
  exact (lt_div_iff₀ ht.1).mp (hV.trans_lt (half_lt_self h))

private theorem log_slice (j : ℕ) (z : ℝ × Vec n)
    (hx : 0 < f z.2) (hr : 0 < residual f t z.1 z.2) :
    Real.log (slice f j t z) = -(1-t) * potential f z.2 +
      j * Real.log (residual f t z.1 z.2) := by
  rw [slice, weight, ite_eq_left hx, max_eq_right hr.le,
    Real.log_mul (Real.exp_pos _).ne' (pow_pos hr _).ne', Real.log_exp, Real.log_pow]

private theorem slice_logShape (hf : Law f) (hj : 0 < j) (ht : t ∈ Ioc (0 : ℝ) 1) :
    LogShape (slice f j t) := by
  rw [logShape_iff]
  intro x y hx hy u v hu hv huv
  obtain ⟨hfx,hrx⟩ := (slice_pos_iff hj x).mp hx
  obtain ⟨hfy,hry⟩ := (slice_pos_iff hj y).mp hy
  let z := u • x + v • y
  have hfz : 0 < f z.2 := hf.concave.1 hfx hfy hu hv huv
  have hlog := hf.concave.2 hfx hfy hu hv huv
  change u * Real.log (f x.2) + v * Real.log (f y.2) ≤ Real.log (f z.2) at hlog
  have hV : potential f z.2 ≤ u * potential f x.2 + v * potential f y.2 := by
    unfold potential
    linear_combination hlog - Real.log (f 0) * huv
  have hR : u * residual f t x.1 x.2 + v * residual f t y.1 y.2 ≤
      residual f t z.1 z.2 := by
    unfold Observation.residual
    rw [show z.1 = u * x.1 + v * y.1 from rfl]
    linarith only [mul_le_mul_of_nonneg_left hV ht.1.le]
  have hmix : 0 < u * residual f t x.1 x.2 + v * residual f t y.1 y.2 :=
    convex_Ioi (0:ℝ) hrx hry hu hv huv
  have hrz := hmix.trans_le hR
  refine ⟨(slice_pos_iff hj z).mpr ⟨hfz,hrz⟩, ?_⟩
  rw [log_slice j x hfx hrx, log_slice j y hfy hry, log_slice j z hfz hrz]
  have hl := strictConcaveOn_log_Ioi.concaveOn.2
    (show residual f t x.1 x.2 ∈ Ioi (0:ℝ) from hrx)
    (show residual f t y.1 y.2 ∈ Ioi (0:ℝ) from hry) hu hv huv
  simp only [smul_eq_mul] at hl
  linarith only [mul_le_mul_of_nonneg_left hV (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (hl.trans (Real.log_le_log hmix hR)) (Nat.cast_nonneg (α := ℝ) j)]

/-- Prékopa applied to the joint section in the observation and space variables. -/
theorem sectionPower_logShape (hf : Law f) (hj : 0 < j) (ht : t ∈ Ioc (0 : ℝ) 1) :
    LogShape (sectionPower f j t) :=
  logShape_integral_vec _ (slice_nonneg f j t) (slice_measurable hf j t)
    (slice_bound hf hj ht) (slice_logShape hf hj ht)

/-! Differentiate the positive-part powers. At the cut, the derivatives
from the two closed half-lines agree because the lower power still vanishes. -/

private theorem hasDerivAt_max_pow (hj : 0 < j) (r : ℝ) :
    HasDerivAt (fun s : ℝ => max 0 s ^ (j+1)) (((j : ℝ)+1) * max 0 r ^ j) r := by
  have hd (x : ℝ) : HasDerivAt (fun s : ℝ => s ^ (j+1)) (((j : ℝ)+1) * x ^ j) x := by
    simpa using hasDerivAt_pow (j+1) x
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [max_eq_left hr.le, zero_pow hj.ne', mul_zero]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hr] with s hs
    simp [max_eq_left hs.le]
  · rw [max_self, zero_pow hj.ne', mul_zero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0:ℝ))]
    apply HasDerivWithinAt.union
    · refine (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem ?_ self_mem_Iic
      intro s hs
      simp [max_eq_left (mem_Iic.mp hs)]
    · have h := hd 0
      rw [zero_pow hj.ne', mul_zero] at h
      refine h.hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici
      intro s hs
      rw [max_eq_right (mem_Ici.mp hs)]
  · rw [max_eq_right hr.le]
    refine (hd r).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with s hs
    rw [max_eq_right hs.le]

private theorem slice_hasDerivAt (hj : 0 < j) (f : Density n) (t a : ℝ) (x : Vec n) :
    HasDerivAt (fun b => slice f (j+1) t (b,x)) (((j : ℝ)+1) * slice f j t (a,x)) a := by
  have h := ((hasDerivAt_max_pow hj (a - t * potential f x)).comp a
    ((hasDerivAt_id' a).sub_const (t * potential f x))).const_mul (weight f t x)
  simpa only [Function.comp_def, slice, Observation.residual, mul_one, mul_left_comm] using! h

private theorem slice_mono (f : Density n) (j : ℕ) (t : ℝ) (x : Vec n) :
    Monotone (fun b => slice f j t (b,x)) := by
  intro b c hbc
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub hbc le_rfl)) j)
    (weight_nonneg f t x)

/-- Differentiation under the integral, dominated near `a` by the section
of order `j` at `a + 1`. -/
theorem sectionPower_hasDerivAt (hf : Law f) (hj : 0 < j) (ht : t ∈ Ioc (0 : ℝ) 1)
    (a : ℝ) : HasDerivAt (sectionPower f (j+1) t) (((j : ℝ)+1) * sectionPower f j t a) a := by
  let F (b : ℝ) (x : Vec n) := slice f (j+1) t (b,x)
  let D (b : ℝ) (x : Vec n) := ((j : ℝ)+1) * slice f j t (b,x)
  have hs : Iio (a+1) ∈ 𝓝 a := gt_mem_nhds (by linarith)
  have hm : ∀ᶠ b in 𝓝 a, AEStronglyMeasurable (F b) volume :=
    Eventually.of_forall fun b => (slice_measurable hf _ _ b).aestronglyMeasurable
  have hD (b : ℝ) : Integrable (D b) :=
    (slice_integrable hf hj ht b).const_mul _
  have hb : ∀ᵐ x ∂volume, ∀ b ∈ Iio (a+1), ‖D b x‖ ≤ D (a+1) x := by
    refine ae_of_all _ fun x b h => ?_
    have hc : 0 ≤ (j : ℝ)+1 := by positivity
    rw [Real.norm_of_nonneg (show 0 ≤ D b x from mul_nonneg hc (slice_nonneg _ _ _ _))]
    exact mul_le_mul_of_nonneg_left (slice_mono f j t x (mem_Iio.mp h).le) hc
  have hd : ∀ᵐ x ∂volume, ∀ b ∈ Iio (a+1), HasDerivAt (F · x) (D b x) b :=
    ae_of_all _ fun x b _ => slice_hasDerivAt hj f t b x
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) hs hm
    (slice_integrable hf (Nat.succ_pos j) ht a) (hD a).aestronglyMeasurable hb (hD _) hd).2
  unfold D at h
  rw [integral_const_mul] at h
  exact h

/-! The logarithmic derivative of `P_(j+1)` is nonincreasing. Dividing by
`j+1` and differentiating `P_j / P_(j+1)` gives the power ratio bound. -/

private theorem ratio_antitone (hf : Law f) (hj : 0 < j) (ht : t ∈ Ioc (0 : ℝ) 1) :
    AntitoneOn (fun b => sectionPower f j t b / sectionPower f (j+1) t b) (Ioi 0) := by
  have hp (b : ℝ) (hb : b ∈ Ioi (0 : ℝ)) : 0 < sectionPower f (j+1) t b :=
    sectionPower_pos hf (Nat.succ_pos _) ht hb
  have hc : ConcaveOn ℝ (Ioi 0) (fun b => Real.log (sectionPower f (j+1) t b)) :=
    (sectionPower_logShape hf (Nat.succ_pos j) ht).subset (fun b hb => hp b hb) (convex_Ioi _)
  have hd (b : ℝ) (hb : b ∈ Ioi (0 : ℝ)) :=
    (sectionPower_hasDerivAt hf hj ht b).log (hp b hb).ne'
  have hanti := hc.antitoneOn_deriv fun b hb => (hd b hb).differentiableAt
  intro x hx y hy hxy
  have h := hanti hx hy hxy
  rw [(hd x hx).deriv, (hd y hy).deriv, mul_div_assoc, mul_div_assoc] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- The second derivative test for the logarithm of `P_(j+1)`, in a
form that can be used directly for either normalized width moment. -/
theorem sectionPower_ratio_bound (hf : Law f) (hj : 2 ≤ j) (ht : t ∈ Ioc (0 : ℝ) 1)
    (ha : 0 < a) :
    j * (sectionPower f (j+1) t a * sectionPower f (j-1) t a /
      sectionPower f j t a ^ 2 - 1) ≤ 1 := by
  have hj' : 0 < j := by omega
  have hp := sectionPower_pos hf hj' ht ha
  have hp' := sectionPower_pos hf (Nat.succ_pos j) ht ha
  have hd : HasDerivAt (sectionPower f j t) (j * sectionPower f (j-1) t a) a := by
    have h := sectionPower_hasDerivAt hf (show 0 < j-1 by omega) ht a
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j), Nat.cast_sub (by omega : 1 ≤ j),
      Nat.cast_one, sub_add_cancel] at h
    exact h
  have hq := hd.fun_div (sectionPower_hasDerivAt hf hj' ht a) hp'.ne'
  have h := (ratio_antitone hf hj' ht).derivWithin_nonpos (x := a)
  rw [derivWithin_of_mem_nhds (Ioi_mem_nhds ha), hq.deriv,
    div_le_iff₀ (pow_pos hp' _), zero_mul] at h
  field_simp
  linarith only [h]

/-! Normalize the section and shift its exponent to compute the conditional
moments. On the complement of the strict cut both section powers vanish. -/

/-- The normalized section equals the conditional density everywhere. -/
theorem cond_eq_slice_div (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0 : ℝ) 1) (ha : 0 < a)
    (x : Vec n) :
    Observation.cond f k t a x = slice f k t (a,x) / sectionPower f k t a := by
  let C := f 0 * Real.exp (-a) / Real.Gamma ((k : ℝ)+1) / observation f k t a
  have hk' : 0 < k := by omega
  have hg := cond_law hf hk ht.1 ht.2 ha
  have he : Observation.cond f k t a = fun y => C * slice f k t (a,y) := by
    funext y
    rcases (hg.nonneg y).eq_or_lt with h | h
    · have hz : slice f k t (a,y) = 0 := by
        refine le_antisymm (not_lt.mp fun hp => ?_) (slice_nonneg _ _ _ _)
        exact ((cond_pos_iff hf hk ht.1 ha y).mpr ((slice_pos_iff hk' (a,y)).mp hp)).ne h
      rw [hz, mul_zero, ← h]
    · obtain ⟨hy,hr⟩ := (cond_pos_iff hf hk ht.1 ha y).mp h
      rw [cond_formula hf hk ht.1 ha h]
      simp only [C, slice, weight, ite_eq_left hy, max_eq_right hr.le, mul_assoc]
  have hm := hg.mass
  rw [he, integral_const_mul] at hm
  have hC : C = 1 / sectionPower f k t a :=
    (eq_div_iff (sectionPower_pos hf hk' ht ha).ne').mpr hm
  simp only [he, hC, one_div, inv_mul_eq_div]

private theorem avg_shift (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0 : ℝ) 1) (ha : 0 < a)
    (hj : 0 < j) (F : Vec n → ℝ)
    (hF : ∀ x, 0 < residual f t a x → F x * residual f t a x ^ k = residual f t a x ^ j) :
    avg (Observation.cond f k t a) F = sectionPower f j t a / sectionPower f k t a := by
  have he (x : Vec n) : F x * slice f k t (a,x) = slice f j t (a,x) := by
    simp only [slice]
    rcases le_or_gt (residual f t a x) 0 with hr | hr
    · simp [max_eq_left hr, zero_pow hj.ne', zero_pow (by omega : k ≠ 0)]
    · rw [max_eq_right hr.le, mul_left_comm, hF x hr]
  simp only [avg, cond_eq_slice_div hf hk ht ha, ← mul_div_assoc, he, integral_div, sectionPower]

/-- The conditional mean residual is the ratio of successive section powers. -/
theorem widthMean_eq (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0 : ℝ) 1) (ha : 0 < a) :
    widthMean f k t a = sectionPower f (k+1) t a / sectionPower f k t a :=
  avg_shift hf hk ht ha (Nat.succ_pos k) (residual f t a) fun _ _ => (pow_succ' _ k).symm

private theorem avg_inv_normWidth (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0 : ℝ) 1)
    (ha : 0 < a) :
    avg (Observation.cond f k t a) (fun x => (normWidth f k t a x)⁻¹) =
      sectionPower f (k+1) t a * sectionPower f (k-1) t a / sectionPower f k t a ^ 2 := by
  have hi := avg_shift hf hk ht ha (show 0 < k-1 by omega)
    (fun x => (residual f t a x)⁻¹) (by
      intro x hr
      have he : residual f t a x ^ k = residual f t a x * residual f t a x ^ (k-1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [he, inv_mul_cancel_left₀ hr.ne'])
  calc
    _ = widthMean f k t a * avg (Observation.cond f k t a) (fun x => (residual f t a x)⁻¹) := by
      simp only [avg, normWidth, inv_div]
      simp only [div_eq_mul_inv, mul_assoc, integral_const_mul]
    _ = _ := by rw [hi, widthMean_eq hf hk ht ha, div_mul_div_comm, sq]

private theorem avg_sq_normWidth (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0 : ℝ) 1)
    (ha : 0 < a) :
    avg (Observation.cond f k t a) (fun x => normWidth f k t a x ^ 2) =
      sectionPower f (k+2) t a * sectionPower f k t a / sectionPower f (k+1) t a ^ 2 := by
  have hs := avg_shift hf hk ht ha (show 0 < k+2 by omega)
    (fun x => residual f t a x ^ 2) (by intro x _; rw [pow_add, mul_comm])
  calc
    _ = avg (Observation.cond f k t a) (fun x => residual f t a x ^ 2) /
        widthMean f k t a ^ 2 := by
      simp only [avg, normWidth, div_pow, div_mul_eq_mul_div, integral_div]
    _ = _ := by
      rw [hs, widthMean_eq hf hk ht ha]
      have hp := sectionPower_pos hf (show 0 < k by omega) ht ha
      have hq := sectionPower_pos hf (Nat.succ_pos k) ht ha
      field_simp

/-! The linear terms in the width cancel on taking the conditional mean. -/

private theorem avg_centered_eq {g : Density n} {w : Vec n → ℝ}
    (hg : Law g) (hm : avg g w = 1) (F G : ℝ → ℝ) (c : ℝ)
    (hi : Integrable (fun x => F (w x) * g x))
    (he : ∀ r, G r = F r + c * (r - 1) + 1) :
    avg g (fun x => F (w x)) = avg g (fun x => G (w x)) - 1 := by
  have hw : Integrable (fun x => w x * g x) :=
    Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have h (x : Vec n) : G (w x) * g x =
      F (w x) * g x + c * (w x * g x - g x) + g x := by rw [he]; ring
  unfold avg at hm ⊢
  simp_rw [h]
  have hc : Integrable (fun x => c * (w x * g x - g x)) := (hw.sub hg.int).const_mul c
  have hsum : Integrable (fun x => F (w x) * g x + c * (w x * g x - g x)) := hi.add hc
  rw [integral_add hsum hg.int, integral_add hi hc, integral_const_mul,
    integral_sub hw hg.int, hm, hg.mass]
  ring

/-- The reciprocal moment identity for the conditional normalized width. -/
theorem zValue_eq (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0 : ℝ) 1) (ha : 0 < a) :
    zValue (Observation.cond f k t a) (normWidth f k t a) =
      sectionPower f (k+1) t a * sectionPower f (k-1) t a / sectionPower f k t a ^ 2 - 1 := by
  rw [← avg_inv_normWidth hf hk ht ha]
  exact avg_centered_eq (cond_law hf hk ht.1 ht.2 ha) (avg_normWidth hf hk ht.1 ha)
    H (fun r => r⁻¹) (-1) (integrable_H hf hk ht.1 ha) (by intro r; unfold H; ring)

/-- The second moment identity for the conditional normalized width. -/
theorem dValue_eq (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0 : ℝ) 1) (ha : 0 < a) :
    dValue (Observation.cond f k t a) (normWidth f k t a) =
      sectionPower f (k+2) t a * sectionPower f k t a / sectionPower f (k+1) t a ^ 2 - 1 := by
  rw [← avg_sq_normWidth hf hk ht ha]
  exact avg_centered_eq (cond_law hf hk ht.1 ht.2 ha) (avg_normWidth hf hk ht.1 ha)
    (fun r => (r-1)^2) (fun r => r^2) 2 (integrable_dValue hf hk ht.1 ha) (by intro r; ring)

/-- The two scalar bounds of Section 9, in the form used by
`WidthMoments.bracket_bound_of_mixvar`. -/
theorem conditional_bounds (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0 : ℝ) 1) (ha : 0 < a) :
    let g := Observation.cond f k t a
    let w := normWidth f k t a
    k * zValue g w ≤ 1 ∧ ((k : ℝ) + 1) * dValue g w ≤ 1 := by
  dsimp only
  rw [zValue_eq hf hk ht ha, dValue_eq hf hk ht ha]
  refine ⟨sectionPower_ratio_bound hf (by omega : 2 ≤ k) ht ha, ?_⟩
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
    sectionPower_ratio_bound hf (by omega : 2 ≤ k+1) ht ha

end SharpSlicing.WidthPower

end
