-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.BallNormRay

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.BallNorm

open SmallGain Signal

variable {n : ℕ} {f : Density n} {x y : Vec n}

/-!
Mixing the radii harmonically means the same weights that interpolate the
two points also interpolate their radii. The mixed derivative then pairs
with the ray density times one extra power of the radius.
-/

variable {a b u v : ℝ}

def harmonic (a b u v : ℝ) : ℝ := (a * u⁻¹ + b * v⁻¹)⁻¹

def harmonicD (a b u v du dv : ℝ) : ℝ :=
  let w := harmonic a b u v
  (a*w/u * (du/u) + b*w/v * (dv/v)) * w

theorem denom_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hu : 0 < u) (hv : 0 < v) : 0 < a * u⁻¹ + b * v⁻¹ :=
  convex_Ioi (0:ℝ) (inv_pos.mpr hu) (inv_pos.mpr hv) ha hb hab

theorem harmonic_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hu : 0 < u) (hv : 0 < v) {u' v' : ℝ} (hu' : u ≤ u') (hv' : v ≤ v') :
    harmonic a b u v ≤ harmonic a b u' v' :=
  inv_anti₀ (denom_pos ha hb hab (hu.trans_le hu') (hv.trans_le hv'))
    (add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ hu hu') ha)
      (mul_le_mul_of_nonneg_left (inv_anti₀ hv hv') hb))

theorem harmonic_deriv (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    {U V : ℝ → ℝ} {s du dv : ℝ} (hu : 0 < U s) (hv : 0 < V s)
    (hU : HasDerivAt U du s) (hV : HasDerivAt V dv s) :
    HasDerivAt (fun t => harmonic a b (U t) (V t)) (harmonicD a b (U s) (V s) du dv) s := by
  have hi := ((hU.inv hu.ne').const_mul a).add ((hV.inv hv.ne').const_mul b)
  refine (hi.inv (denom_pos ha hb hab hu hv).ne').congr_deriv ?_
  simp only [harmonicD, harmonic, Pi.add_apply, Pi.inv_apply, div_eq_mul_inv, ← inv_pow]
  ring

private theorem extra_power (f : Density n) (x : Vec n) (hu : 0 < u) :
    ray f x u * u = u^(n+2) * f (u • x) := by
  rw [ray_of_pos f x hu, pow_succ u (n+1)]
  ring

/-- Weighted AM-GM for the ray densities and the Jacobian ratios. -/
theorem harmonic_bound (hf : Law f) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hU : 0 < ray f x u) (hV : 0 < ray f y v) {C : ℝ} (hC : 0 < C) :
    C ≤ harmonicD a b u v (C / ray f x u) (C / ray f y v) *
      ray f (a • x + b • y) (harmonic a b u v) := by
  obtain ⟨hu,hP⟩ := (ray_pos_iff f x u).mp hU
  obtain ⟨hv,hQ⟩ := (ray_pos_iff f y v).mp hV
  let w := harmonic a b u v
  let l := a*w/u
  let m := b*w/v
  have hw : 0 < w := inv_pos.mpr (denom_pos ha hb hab hu hv)
  have hl : 0 ≤ l := div_nonneg (mul_nonneg ha hw.le) hu.le
  have hm : 0 ≤ m := div_nonneg (mul_nonneg hb hw.le) hv.le
  have hlm : l+m = 1 := by
    calc
      _ = (a * u⁻¹ + b * v⁻¹) * w := by dsimp [l, m]; simp only [div_eq_mul_inv]; ring
      _ = 1 := mul_inv_cancel₀ (denom_pos ha hb hab hu hv).ne'
  have hlu : l*u = a*w := div_mul_cancel₀ _ hu.ne'
  have hmv : m*v = b*w := div_mul_cancel₀ _ hv.ne'
  have he : l*u+m*v = w := by rw [hlu,hmv,← add_mul,hab,one_mul]
  have hxy : l • u • x + m • v • y = w • (a • x + b • y) := by
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hlu, hmv, mul_comm a, mul_comm b]
  have hc : LogShape f := hf.concave
  obtain ⟨hW,hlog⟩ := hc.mix hP hQ hl hm hlm
  rw [hxy] at hW hlog
  have hlog' := weighted_log_mix hl hm hlm hu hv hP hQ hW hlog (n+2)
  rw [he, ← extra_power f x hu, ← extra_power f y hv, ← extra_power f _ hw] at hlog'
  have hz := (ray_pos_iff f (a • x + b • y) w).mpr ⟨hw,hW⟩
  have hj := quantile_jacobian hl hm hlm (mul_pos hU hu) (mul_pos hV hv)
    (mul_pos hz hw) hC hC hlog'
  rw [← add_mul, hlm, one_mul, Real.exp_log hC] at hj
  change C ≤ (l * (C / ray f x u / u) + m * (C / ray f y v / v)) * w *
    ray f (a • x + b • y) w
  rw [div_div, div_div, mul_assoc _ w, mul_comm w (ray _ _ _)]
  exact hj

/-- Equal positive masses at the endpoints give a lower bound on the mixed
ray. The origin is handled separately when forming the unit ball. -/
theorem mass_mix (hf : Law f) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    {C : ℝ} (hC : 0 < C) (hx : mass f x = C) (hy : mass f y = C)
    (hz : a • x + b • y ≠ 0) : C ≤ mass f (a • x + b • y) := by
  have hp : 0 < ∫ t, ray f x t := hC.trans_eq hx.symm
  have hq : 0 < ∫ t, ray f y t := hC.trans_eq hy.symm
  obtain ⟨U,hU,hdU⟩ := exists_quantile (Integrable.of_integral_ne_zero hp.ne')
    (ray_nonneg hf x) (ray_logShape hf x) hp
  obtain ⟨V,hV,hdV⟩ := exists_quantile (Integrable.of_integral_ne_zero hq.ne')
    (ray_nonneg hf y) (ray_logShape hf y) hq
  unfold mass at hx hy
  rw [hx] at hdU
  rw [hy] at hdV
  have hu (s : ℝ) (hs : s ∈ Ioo 0 1) := ((ray_pos_iff f x _).mp (hdU s hs).1).1
  have hv (s : ℝ) (hs : s ∈ Ioo 0 1) := ((ray_pos_iff f y _).mp (hdV s hs).1).1
  let z (s : ℝ) := harmonic a b (U s) (V s)
  let d (s : ℝ) := harmonicD a b (U s) (V s) (C / ray f x (U s)) (C / ray f y (V s))
  have hmono : MonotoneOn z (Ioo 0 1) := fun s hs t ht h =>
    harmonic_mono ha hb hab (hu s hs) (hv s hs)
      (hU.monotoneOn hs ht h) (hV.monotoneOn hs ht h)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 1) : HasDerivAt z (d s) s :=
    harmonic_deriv ha hb hab (hu s hs) (hv s hs) (hdU s hs).2 (hdV s hs).2
  exact integral_lower_path (ray_integrable hf hz) (ray_nonneg hf _) hmono hd
    (fun s hs => harmonic_bound hf ha hb hab (hdU s hs).1 (hdV s hs).1 hC)

end SharpSlicing.BallNorm

end
