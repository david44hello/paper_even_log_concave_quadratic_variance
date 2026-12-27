-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Sublevels

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.SmallGain

/-! A finite-difference form of the sublevel argument in Lemma 10.2.
Along a ray the radius is concave in the level. Scaling both levels by r ≤ 1
therefore preserves at least r times the radial increment. -/

variable {n : ℕ} {f : Density n} {a b r : ℝ}

def sublevel (f : Density n) (s : ℝ) := {x | 0 < f x ∧ potential f x ≤ s}

theorem sublevel_closed (hf : Law f) (s : ℝ) : IsClosed (sublevel f s) := by
  rw [show sublevel f s = f ⁻¹' Ici (Real.exp (Real.log (f 0) - s)) from
    Set.ext (hf.sublevel_eq s)]
  exact hf.upper.isClosed_preimage _

theorem sublevel_mono (f : Density n) : Monotone (sublevel f) :=
  fun _ _ hab _ hx => ⟨hx.1, hx.2.trans hab⟩

theorem sublevel_compact (hf : Law f) (s : ℝ) : IsCompact (sublevel f s) :=
  (hf.sublevel_body (lt_max_of_lt_right (by norm_num : (0:ℝ) < 1) : 0 < max s 1)).compact
    |>.of_isClosed_subset (sublevel_closed hf s) (sublevel_mono f (le_max_left _ _))

theorem sublevel_mix (hf : Law f) {x y : Vec n}
    (hx : x ∈ sublevel f a) (hy : y ∈ sublevel f b)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    u • x + v • y ∈ sublevel f (u * a + v * b) := by
  refine ⟨hf.concave.1 hx.1 hy.1 hu hv huv, ?_⟩
  have h := hf.concave.2 hx.1 hy.1 hu hv huv
  have h' := add_le_add (mul_le_mul_of_nonneg_left hx.2 hu)
    (mul_le_mul_of_nonneg_left hy.2 hv)
  simp only [smul_eq_mul, potential] at h h' ⊢
  linarith only [h, h', congrArg (fun c => c * Real.log (f 0)) huv]

variable (θ : Direction n)

def radius (f : Density n) (θ : Direction n) (s : ℝ) :=
  sSup {z : ℝ | 0 ≤ z ∧ z • θ.val ∈ sublevel f s}

private theorem radius_bdd (hf : Law f) (s : ℝ) :
    BddAbove {z : ℝ | 0 ≤ z ∧ z • θ.val ∈ sublevel f s} := by
  obtain ⟨C, hC⟩ := (sublevel_compact hf s).isBounded.exists_norm_le
  refine ⟨C, fun z hz => ?_⟩
  have hn : ‖θ.val‖ = 1 := by simp [Direction]
  simpa only [norm_smul, hn, Real.norm_eq_abs, abs_of_nonneg hz.1, mul_one] using
    hC _ hz.2

private theorem zero_mem (hf : Law f) (ha : 0 ≤ a) : 0 ∈ sublevel f a :=
  ⟨hf.pos_zero, by simpa [potential]⟩

theorem radius_mem (hf : Law f) (ha : 0 ≤ a) :
    0 ≤ radius f θ a ∧ radius f θ a • θ.val ∈ sublevel f a := by
  have hc : IsClosed {z : ℝ | 0 ≤ z ∧ z • θ.val ∈ sublevel f a} :=
    isClosed_Ici.inter ((sublevel_closed hf a).preimage
      (continuous_id.smul (continuous_const (y := θ.val))))
  exact hc.csSup_mem ⟨0, le_rfl, by rw [zero_smul]; exact zero_mem hf ha⟩ (radius_bdd θ hf a)

theorem ray_mem_iff (hf : Law f) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    r • θ.val ∈ sublevel f a ↔ r ≤ radius f θ a := by
  refine ⟨fun hx => le_csSup (radius_bdd θ hf a) ⟨hr, hx⟩, fun h => ?_⟩
  rcases hr.eq_or_lt with he | hp
  · rw [← he, zero_smul]; exact zero_mem hf ha
  have hz := hp.trans_le h
  have h1 := (div_le_one hz).mpr h
  have hx := sublevel_mix hf (radius_mem θ hf ha).2 (zero_mem hf ha)
    (div_nonneg hr hz.le) (sub_nonneg.mpr h1) (add_sub_cancel _ _)
  rw [smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hz.ne', ← add_mul,
    add_sub_cancel] at hx
  simpa using hx

theorem radius_mono (hf : Law f) : MonotoneOn (radius f θ) (Ici 0) := by
  intro a ha b hb hab
  exact (ray_mem_iff θ hf hb (radius_mem θ hf ha).1).mp
    (sublevel_mono f hab (radius_mem θ hf ha).2)

theorem radius_concave (hf : Law f) : ConcaveOn ℝ (Ici 0) (radius f θ) := by
  refine ⟨convex_Ici _, ?_⟩
  intro a ha b hb u v hu hv huv
  have h := sublevel_mix hf (radius_mem θ hf ha).2 (radius_mem θ hf hb).2 hu hv huv
  rw [← mul_smul, ← mul_smul, ← add_smul] at h
  exact le_csSup (radius_bdd θ hf _) ⟨add_nonneg
    (mul_nonneg hu (radius_mem θ hf ha).1) (mul_nonneg hv (radius_mem θ hf hb).1), h⟩

theorem scaled_radius_le (hf : Law f) (ha : 0 ≤ a) (hr : 0 < r) (hr1 : r ≤ 1) :
    r * radius f θ a ≤ radius f θ (r * a) := by
  have h := (radius_concave θ hf).2 (show a ∈ Ici 0 from ha) (show (0:ℝ) ∈ Ici 0 from le_rfl)
    hr.le (sub_nonneg.mpr hr1) (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  exact (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hr1) (radius_mem θ hf le_rfl).1)).trans h

theorem scaled_increment_le (hf : Law f) (ha : 0 ≤ a) (hab : a < b)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    r * (radius f θ b - radius f θ a) ≤ radius f θ (r*b) - radius f θ (r*a) := by
  have hb := ha.trans hab.le
  have hra := mul_nonneg hr.le ha
  have hrb := mul_nonneg hr.le hb
  have h1 := mul_le_of_le_one_left ha hr1
  have h2 := mul_le_of_le_one_left hb hr1
  have h3 := mul_lt_mul_of_pos_left hab hr
  have hc := radius_concave θ hf
  have hs : slope (radius f θ) a b ≤ slope (radius f θ) (r*a) (r*b) := by
    rw [slope_comm _ a b]
    refine le_trans (hc.antitoneOn_slope_lt (show b ∈ Ici 0 from hb)
      (show r*a ∈ {y ∈ Ici (0:ℝ) | y < b} from ⟨hra, h1.trans_lt hab⟩)
      ⟨ha, hab⟩ h1) ?_
    rw [slope_comm _ b (r*a)]
    exact hc.antitoneOn_slope_gt hra ⟨hrb, h3⟩ ⟨hb, h1.trans_lt hab⟩ h2
  rw [slope_def_field, slope_def_field, ← mul_sub, div_le_div_iff₀ (sub_pos.mpr hab)
    (mul_pos hr (sub_pos.mpr hab)), mul_left_comm, ← mul_assoc] at hs
  exact le_of_mul_le_mul_right hs (sub_pos.mpr hab)

private theorem pow_diff_mono {x y u v : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hxu : x ≤ u) (hd : y - x ≤ v - u) (k : ℕ) : y^k - x^k ≤ v^k - u^k := by
  have hy := hx.trans hxy
  have hu := hx.trans hxu
  have hyv : y ≤ v := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := mul_le_mul hyv ih (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy k))
      (hy.trans hyv)
    have h₂ := mul_le_mul hd (pow_le_pow_left₀ hx hxu k) (pow_nonneg hx k)
      ((sub_nonneg.mpr hxy).trans hd)
    rw [pow_succ, pow_succ, pow_succ, pow_succ]
    linarith only [h₁, h₂]

theorem scaled_shell_le (hf : Law f) (ha : 0 ≤ a) (hab : a < b)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    r ^ n * (radius f θ b ^ n - radius f θ a ^ n) ≤
      radius f θ (r*b) ^ n - radius f θ (r*a) ^ n := by
  rw [mul_sub, ← mul_pow, ← mul_pow]
  exact pow_diff_mono (mul_nonneg hr.le (radius_mem θ hf ha).1)
    (mul_le_mul_of_nonneg_left (radius_mono θ hf ha (ha.trans hab.le) hab.le) hr.le)
    (scaled_radius_le θ hf ha hr hr1) (by rw [← mul_sub]; exact scaled_increment_le θ hf ha hab hr hr1) n

end SharpSlicing.SmallGain

end
