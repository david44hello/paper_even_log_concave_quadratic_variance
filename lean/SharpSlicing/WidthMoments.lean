-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Path

@[expose] public section
noncomputable section

namespace SharpSlicing.WidthMoments

open MeasureTheory Observation

/-! Section 9. Scalar moments of a normalized width. All almost-everywhere
statements use volume and constrain the width only where the density is positive. -/

variable {n : ℕ} {g : Density n} {w : Vec n → ℝ} {k : ℕ}

/-- The function whose mean is `zValue g w` when evaluated at the width. -/
def H (r : ℝ) := (r - 1) - (1 - r⁻¹)

theorem mul_H {r : ℝ} (hr : 0 < r) : r * H r = (r - 1)^2 := by
  unfold H
  field_simp

theorem H_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ H r :=
  nonneg_of_mul_nonneg_right (by rw [mul_H hr]; exact sq_nonneg _) hr

theorem dValue_nonneg (hg : Law g) (w : Vec n → ℝ) : 0 ≤ dValue g w :=
  integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hg.nonneg x)

private theorem ae_H_nonneg (hg : Law g) (hw : ∀ᵐ x ∂volume, 0 < g x → 0 < w x) :
    0 ≤ᵐ[volume] (fun x => H (w x) * g x) := by
  filter_upwards [hw] with x hx
  rcases (hg.nonneg x).eq_or_lt with h | h
  · simp [← h]
  · exact mul_nonneg (H_nonneg (hx h)) h.le

theorem zValue_nonneg (hg : Law g) (hw : ∀ᵐ x ∂volume, 0 < g x → 0 < w x) :
    0 ≤ zValue g w :=
  integral_nonneg_of_ae (ae_H_nonneg hg hw)

/-- The zero case requires integrability of the defining integrand of `zValue`,
since the real integral also vanishes on nonintegrable functions. -/
theorem ae_eq_one_of_zValue_eq_zero (hg : Law g)
    (hw : ∀ᵐ x ∂volume, 0 < g x → 0 < w x)
    (hH : Integrable (fun x => H (w x) * g x)) (hz : zValue g w = 0) :
    ∀ᵐ x ∂volume, 0 < g x → w x = 1 := by
  have he := (integral_eq_zero_iff_of_nonneg_ae (ae_H_nonneg hg hw) hH).mp hz
  filter_upwards [hw, he] with x hpos hx
  intro h
  have hzero : H (w x) = 0 := (mul_eq_zero.mp hx).resolve_right h.ne'
  have hs := mul_H (hpos h)
  rw [hzero, mul_zero] at hs
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs.symm)

private theorem avg_eq_zero_on_support (hg : Law g) {F : Vec n → ℝ}
    (h : ∀ᵐ x ∂volume, 0 < g x → F x = 0) : avg g F = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [h] with x hx
  rcases (hg.nonneg x).eq_or_lt with he | hp
  · simp [← he]
  · simp [hx hp]

/-- All remaining premises of `Observation.bracket_zero` follow even without
invertibility of the covariance or integrability assumptions on its entries. -/
theorem bracket_zero_premises (hg : Law g)
    (hw : ∀ᵐ x ∂volume, 0 < g x → 0 < w x)
    (hH : Integrable (fun x => H (w x) * g x)) (hz : zValue g w = 0) :
    pairValue g w = 0 ∧ cross g w = 0 := by
  have he := ae_eq_one_of_zValue_eq_zero hg hw hH hz
  have hu : avg g (fun x => w x - 1) = 0 :=
    avg_eq_zero_on_support hg (he.mono fun _ hx h => sub_eq_zero.mpr (hx h))
  have hm : moment g (fun x => w x - 1) = 0 := by
    ext i j
    simp only [moment, Matrix.of_apply, Matrix.zero_apply, hu]
    apply avg_eq_zero_on_support hg
    filter_upwards [he] with x hx
    intro h
    simp [hx h]
  constructor
  · simp [pairValue, pairing, hm]
  · apply avg_eq_zero_on_support hg
    filter_upwards [he] with x hx
    intro h
    simp [hx h]

/-- Cauchy--Schwarz in terms of three integrable coefficients. Taking the
discriminant also handles zero second moments without dividing by them. -/
private theorem integral_cauchy {a b c : Vec n → ℝ}
    (ha : Integrable a) (hb : Integrable b) (hc : Integrable c)
    (h : ∀ᵐ x ∂volume, ∀ t : ℝ, 0 ≤ a x * (t*t) + b x * (-2*t) + c x) :
    (∫ x, b x)^2 ≤ (∫ x, a x) * (∫ x, c x) := by
  have hq : ∀ t : ℝ, 0 ≤ (∫ x, a x) * (t*t) + (-2 * (∫ x, b x)) * t + (∫ x, c x) := by
    intro t
    have ht : 0 ≤ ∫ x, a x * (t*t) + b x * (-2*t) + c x :=
      integral_nonneg_of_ae (h.mono fun x hx => hx t)
    have hab : Integrable (fun x => a x * (t*t) + b x * (-2*t)) :=
      (ha.mul_const _).add (hb.mul_const _)
    rw [integral_add hab hc,
      integral_add (ha.mul_const _) (hb.mul_const _), integral_mul_const, integral_mul_const] at ht
    linarith only [ht]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith only [hd]

private theorem centered_width (hg : Law g) (hm : avg g w = 1) :
    Integrable (fun x => (w x - 1) * g x) ∧ (∫ x, (w x - 1) * g x) = 0 := by
  have hi : Integrable (fun x => w x * g x) :=
    Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  unfold avg at hm
  simp_rw [sub_mul, one_mul]
  exact ⟨hi.sub hg.int, by rw [integral_sub hi hg.int, hm, hg.mass, sub_self]⟩

private theorem ae_mul_H (hg : Law g) (hw : ∀ᵐ x ∂volume, 0 < g x → 0 < w x) :
    ∀ᵐ x ∂volume, w x * (H (w x) * g x) = (w x - 1)^2 * g x := by
  filter_upwards [hw] with x hx
  rcases (hg.nonneg x).eq_or_lt with h | h
  · simp [← h]
  · rw [← mul_assoc, mul_H (hx h)]

/-- Cauchy--Schwarz for `H - z` and `w - 1`. The mixed coefficient has
integral `d - z` by `w * H = (w - 1)²` and normalization. -/
theorem variance_cauchy (hg : Law g) (hw : ∀ᵐ x ∂volume, 0 < g x → 0 < w x)
    (hm : avg g w = 1) (hd : Integrable (fun x => (w x - 1)^2 * g x))
    (hH : Integrable (fun x => H (w x) * g x))
    (hV : Integrable (fun x => (H (w x) - zValue g w)^2 * g x)) :
    (dValue g w - zValue g w)^2 ≤ var g (H ∘ w) * dValue g w := by
  obtain ⟨hu, hu0⟩ := centered_width hg hm
  let z := zValue g w
  have hsub : Integrable (fun x => (w x - 1)^2 * g x - H (w x) * g x) := hd.sub hH
  have hb : Integrable (fun x => (w x - 1)^2 * g x - H (w x) * g x -
      z * ((w x - 1) * g x)) := hsub.sub (hu.const_mul z)
  have h := integral_cauchy hV hb hd (by
    filter_upwards [ae_mul_H hg hw] with x hx
    intro t
    calc
      0 ≤ (t * (H (w x) - z) - (w x - 1))^2 * g x :=
        mul_nonneg (sq_nonneg _) (hg.nonneg x)
      _ = _ := by dsimp only [z]; linear_combination -2 * t * hx)
  rw [integral_sub hsub (hu.const_mul z), integral_sub hd hH,
    integral_const_mul, hu0, mul_zero, sub_zero] at h
  exact h

/-- The square `(t - w)² H` has average `z t² - 2 d t + cross - d`.
Its discriminant gives the lower bound without extra mixed moments. -/
theorem cross_lower (hg : Law g) (hw : ∀ᵐ x ∂volume, 0 < g x → 0 < w x)
    (hm : avg g w = 1) (hd : Integrable (fun x => (w x - 1)^2 * g x))
    (hH : Integrable (fun x => H (w x) * g x))
    (hc : Integrable (fun x => w x ^ 2 * (w x - 1) * g x)) (hz : 0 < zValue g w) :
    dValue g w * (1 + dValue g w / zValue g w) ≤ cross g w := by
  obtain ⟨hu, hu0⟩ := centered_width hg hm
  have hsub : Integrable (fun x => w x ^ 2 * (w x - 1) * g x - (w x - 1)^2 * g x) :=
    hc.sub hd
  have hC : Integrable (fun x => w x ^ 2 * (w x - 1) * g x - (w x - 1)^2 * g x -
      (w x - 1) * g x) := hsub.sub hu
  have h := integral_cauchy hH hd hC (by
    filter_upwards [ae_mul_H hg hw, ae_H_nonneg hg hw] with x hx hn
    intro t
    calc
      0 ≤ (t - w x)^2 * (H (w x) * g x) := mul_nonneg (sq_nonneg _) hn
      _ = _ := by linear_combination (w x - 2*t) * hx)
  rw [integral_sub hsub hu, integral_sub hc hd, hu0, sub_zero] at h
  have hdiv : dValue g w ^ 2 / zValue g w ≤ cross g w - dValue g w :=
    (div_le_iff₀ hz).mpr (by rw [mul_comm]; exact h)
  rw [mul_add, mul_one, ← mul_div_assoc, ← sq]
  linarith only [hdiv]

/-- The derivative in the width term of the curvature inequality. -/
theorem mul_deriv_H {r : ℝ} (hr : 0 < r) :
    r * deriv H r = (r - 1) + (1 - r⁻¹) := by
  have h : HasDerivAt H (1 - -(-(r^2)⁻¹)) r :=
    ((hasDerivAt_id' r).sub_const 1).sub ((hasDerivAt_inv hr.ne').const_sub 1)
  rw [h.deriv]
  field_simp
  ring

private theorem sq_add_eq {r : ℝ} (hr : 0 < r) (z : ℝ) :
    ((r - 1) + (1 - r⁻¹))^2 = (H r - z)^2 + (4 + 2*z) * H r - z^2 := by
  unfold H
  field_simp
  ring

/-- The energy of the width test is the mean of `H² + 4H`. -/
theorem avg_add_sq (hg : Law g) (hw : ∀ᵐ x ∂volume, 0 < g x → 0 < w x)
    (hH : Integrable (fun x => H (w x) * g x))
    (hV : Integrable (fun x => (H (w x) - zValue g w)^2 * g x)) :
    avg g (fun x => ((w x - 1) + (1 - (w x)⁻¹))^2) =
      4 * zValue g w + var g (H ∘ w) + zValue g w ^ 2 := by
  let z := zValue g w
  have hi : Integrable (fun x => (H (w x) - z)^2 * g x + (4 + 2*z) * (H (w x) * g x)) :=
    hV.add (hH.const_mul _)
  calc
    _ = ∫ x, ((H (w x) - z)^2 * g x + (4 + 2*z) * (H (w x) * g x)) - z^2 * g x := by
      apply integral_congr_ae
      filter_upwards [hw] with x hx
      rcases (hg.nonneg x).eq_or_lt with h | h
      · simp [← h]
      · rw [sq_add_eq (hx h) z]
        ring
    _ = _ := by
      rw [integral_sub hi (hg.int.const_mul _), integral_add hV (hH.const_mul _),
        integral_const_mul, integral_const_mul, hg.mass]
      change var g (H ∘ w) + (4 + 2*z) * z - z^2 * 1 = 4*z + var g (H ∘ w) + z^2
      ring

/-- Specializing the curvature inequality at the zero matrix and the scalar
function `H` suffices. This premise is independent of the mixed dual test. -/
theorem variance_le_of_mixvar (hg : Law g) (hw : ∀ᵐ x ∂volume, 0 < g x → 0 < w x)
    (hH : Integrable (fun x => H (w x) * g x))
    (hV : Integrable (fun x => (H (w x) - zValue g w)^2 * g x))
    (hk : 0 < k)
    (hmix : var g (H ∘ w) ≤ 1 / (k : ℝ) * avg g (fun x => (w x * deriv H (w x))^2)) :
    k * var g (H ∘ w) ≤ 4 * zValue g w + var g (H ∘ w) + zValue g w ^ 2 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : avg g (fun x => (w x * deriv H (w x))^2) =
      avg g (fun x => ((w x - 1) + (1 - (w x)⁻¹))^2) := by
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rcases (hg.nonneg x).eq_or_lt with h | h
    · simp [← h]
    · rw [mul_deriv_H (hx h)]
  rw [he, avg_add_sq hg hw hH hV, one_div] at hmix
  exact (le_inv_mul_iff₀ hk').mp hmix

/-- Assemble the scalar estimates in `Observation.bracket_bound`. The two
Prékopa estimates and the positive-case dual test are still explicit premises,
separate from the zero-matrix curvature bound for `H`. -/
theorem bracket_bound_of_mixvar (hg : Law g) (hw : ∀ᵐ x ∂volume, 0 < g x → 0 < w x)
    (hm : avg g w = 1) (hd : Integrable (fun x => (w x - 1)^2 * g x))
    (hH : Integrable (fun x => H (w x) * g x))
    (hV : Integrable (fun x => (H (w x) - zValue g w)^2 * g x))
    (hc : Integrable (fun x => w x ^ 2 * (w x - 1) * g x))
    (hk : 11 ≤ k)
    (hmix : var g (H ∘ w) ≤ 1 / (k : ℝ) * avg g (fun x => (w x * deriv H (w x))^2))
    (hkz : k * zValue g w ≤ 1)
    (hkd : ((k : ℝ) + 1) * dValue g w ≤ 1)
    (htest : 0 < zValue g w → ∀ l : ℝ, 0 ≤ l → l ≤ 1/6 →
      let z := zValue g w
      let d := dValue g w
      let A := var g (H ∘ w) / z
      pairValue g w / z ≤ 549/100 * (1 + A/4 -
        Bracket.Jtest k z (d/z) A (1+d) d l)) :
    zValue g w / 100 ≤ bracket g w k := by
  rcases (zValue_nonneg hg hw).eq_or_lt with hz | hz
  · obtain ⟨hp, hcross⟩ := bracket_zero_premises hg hw hH hz.symm
    rw [bracket_zero g w k hz.symm hp hcross, ← hz, zero_div]
  · exact Observation.bracket_bound g w hk hz (dValue_nonneg hg w) hkz hkd
      (variance_cauchy hg hw hm hd hH hV)
      (variance_le_of_mixvar hg hw hH hV (by omega) hmix)
      (cross_lower hg hw hm hd hH hc hz) (htest hz)

end SharpSlicing.WidthMoments

end
