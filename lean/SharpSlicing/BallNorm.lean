-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.BallNormHarmonic

/-!
# Ball's radial body

For p = n + 2 the desired radius in a direction is the reciprocal of
`radialNorm`. We prove the triangle inequality by normalizing the two
input rays to mass f(0)/p and applying `mass_mix`. This uses harmonic
interpolation as in Ball (1988), Theorem 5, p. 74, with quantiles for
the one-dimensional integral estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.BallNorm

open SmallGain

variable {n : ℕ} {f : Density n} {x y : Vec n}

/-- The mass on a boundary ray for the normalization in Lemma 10.2. -/
def level (f : Density n) : ℝ := f 0 / ((n:ℝ)+2)

theorem level_pos (hf : Law f) : 0 < level f := div_pos hf.pos_zero (by positivity)

/-- Ball's norm scaled so its closed unit ball has the prescribed radii. -/
def radialNorm (f : Density n) (x : Vec n) : ℝ :=
  if x = 0 then 0 else (level f / mass f x) ^ (((n+2:ℕ):ℝ)⁻¹)

@[simp] theorem radialNorm_zero (f : Density n) : radialNorm f 0 = 0 := by
  simp [radialNorm]

theorem radialNorm_pos (hf : Law f) (hx : x ≠ 0) : 0 < radialNorm f x := by
  rw [radialNorm, ite_eq_right hx]
  exact Real.rpow_pos_of_pos (div_pos (level_pos hf) (mass_pos hf hx)) _

theorem radialNorm_nonneg (hf : Law f) (x : Vec n) : 0 ≤ radialNorm f x := by
  by_cases hx : x = 0
  · simp [hx]
  exact (radialNorm_pos hf hx).le

theorem radialNorm_pow_mul (hf : Law f) (hx : x ≠ 0) :
    radialNorm f x ^ (n+2) * mass f x = level f := by
  have hm := mass_pos hf hx
  rw [radialNorm, ite_eq_right hx,
    Real.rpow_inv_natCast_pow (div_pos (level_pos hf) hm).le (by omega : n+2 ≠ 0),
    div_mul_cancel₀ _ hm.ne']

theorem radialNorm_smul (hf : Law f) (x : Vec n) {c : ℝ} (hc : 0 ≤ c) :
    radialNorm f (c • x) = c * radialNorm f x := by
  rcases hc.eq_or_lt with h | h
  · simp [← h]
  by_cases hx : x = 0
  · simp [hx]
  have hcx := smul_ne_zero h.ne' hx
  apply (pow_left_inj₀ (radialNorm_nonneg hf _)
    (mul_nonneg hc (radialNorm_nonneg hf x)) (by omega : n+2 ≠ 0)).mp
  apply mul_right_cancel₀ (mass_pos hf hcx).ne'
  rw [radialNorm_pow_mul hf hcx, mul_pow, mul_comm (c^(n+2)), mul_assoc,
    mass_smul f x h, radialNorm_pow_mul hf hx]

theorem radialNorm_neg (hf : Law f) (x : Vec n) : radialNorm f (-x) = radialNorm f x := by
  have hm : mass f (-x) = mass f x := by
    simp only [mass_eq, smul_neg, hf.even]
  simp only [radialNorm, hm, neg_eq_zero]

theorem normalized_mass (hf : Law f) (hx : x ≠ 0) :
    mass f ((radialNorm f x)⁻¹ • x) = level f := by
  have hp := radialNorm_pos hf hx
  have he := mass_smul f x (inv_pos.mpr hp)
  rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (pow_pos hp _).ne'] at he
  exact he.trans ((mul_comm _ _).trans (radialNorm_pow_mul hf hx))

theorem radialNorm_le_one (hf : Law f) (hx : x ≠ 0) (h : level f ≤ mass f x) :
    radialNorm f x ≤ 1 := by
  apply (pow_le_pow_iff_left₀ (radialNorm_nonneg hf x) zero_le_one (by omega : n+2 ≠ 0)).mp
  apply (mul_le_mul_iff_left₀ (mass_pos hf hx)).mp
  rw [radialNorm_pow_mul hf hx, one_pow, one_mul]
  exact h

/-- The triangle inequality follows by mixing two rays normalized to the
same mass. The zero vector needs no quantile. -/
theorem radialNorm_add_le (hf : Law f) (x y : Vec n) :
    radialNorm f (x+y) ≤ radialNorm f x + radialNorm f y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hX := radialNorm_pos hf hx
  have hY := radialNorm_pos hf hy
  let c := radialNorm f x + radialNorm f y
  have hc : 0 < c := add_pos hX hY
  by_cases hz : x+y = 0
  · rw [hz,radialNorm_zero]
    exact hc.le
  let l := radialNorm f x / c
  let m := radialNorm f y / c
  have hl : 0 ≤ l := (div_pos hX hc).le
  have hm : 0 ≤ m := (div_pos hY hc).le
  have hlm : l+m = 1 :=
    (add_div _ _ _).symm.trans (div_self hc.ne')
  have he : l • (radialNorm f x)⁻¹ • x + m • (radialNorm f y)⁻¹ • y =
      c⁻¹ • (x+y) := by
    have h₁ : l * (radialNorm f x)⁻¹ = c⁻¹ := by unfold l; field_simp
    have h₂ : m * (radialNorm f y)⁻¹ = c⁻¹ := by unfold m; field_simp
    rw [smul_add, smul_smul, smul_smul, h₁, h₂]
  have hne := smul_ne_zero (inv_ne_zero hc.ne') hz
  have hmass := mass_mix hf hl hm hlm (level_pos hf) (normalized_mass hf hx)
    (normalized_mass hf hy) (by rw [he]; exact hne)
  rw [he] at hmass
  have hle := radialNorm_le_one hf hne hmass
  rw [radialNorm_smul hf _ (inv_pos.mpr hc).le, ← div_eq_inv_mul,
    div_le_iff₀ hc, one_mul] at hle
  exact hle

theorem radialNorm_convex (hf : Law f) : ConvexOn ℝ univ (radialNorm f) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have h := radialNorm_add_le hf (a • x) (b • y)
  rw [radialNorm_smul hf x ha, radialNorm_smul hf y hb] at h
  exact h

theorem radialNorm_continuous (hf : Law f) : Continuous (radialNorm f) := by
  have h := (radialNorm_convex hf).continuousOn_interior
  rwa [interior_univ, continuousOn_univ] at h

def unitBody (f : Density n) := {x : Vec n | radialNorm f x ≤ 1}

private theorem sphere_ne_zero (hx : x ∈ Metric.sphere (0 : Vec n) 1) : x ≠ 0 := by
  intro h
  simp [h] at hx

/-- Compactness follows from a strictly positive minimum on the ambient
unit sphere. No continuity of the density at support endpoints is required. -/
theorem unitBody_compact (hn : 1 ≤ n) (hf : Law f) : IsCompact (unitBody f) := by
  let : NeZero n := ⟨by omega⟩
  have hcont := radialNorm_continuous hf
  have hclosed : IsClosed (unitBody f) := isClosed_le hcont continuous_const
  have hne : (Metric.sphere (0 : Vec n) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v,hv,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hne hcont.continuousOn
  have hp := radialNorm_pos hf (sphere_ne_zero hv)
  refine (isCompact_closedBall (0 : Vec n) (1 / radialNorm f v)).of_isClosed_subset hclosed ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases h : x = 0
  · rw [h, norm_zero]
    exact (div_pos one_pos hp).le
  have hnorm := norm_pos_iff.mpr h
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Vec n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hnorm).le,
      inv_mul_cancel₀ hnorm.ne']
  have hle : radialNorm f v ≤ radialNorm f (‖x‖⁻¹ • x) := hmin hu
  rw [radialNorm_smul hf _ (inv_pos.mpr hnorm).le, ← div_eq_inv_mul,
    le_div_iff₀ hnorm, mul_comm] at hle
  exact (le_div_iff₀ hp).mpr (hle.trans hx)

theorem unitBody_body (hn : 1 ≤ n) (hf : Law f) : Body (unitBody f) := by
  refine ⟨unitBody_compact hn hf, ?_, ?_, ?_⟩
  · simpa only [unitBody, mem_univ, true_and] using (radialNorm_convex hf).convex_le 1
  · intro x
    simp only [unitBody, mem_ofPred_eq, radialNorm_neg hf]
  · refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    have h : radialNorm f 0 < 1 := by simp
    filter_upwards [(radialNorm_continuous hf).continuousAt.eventually (gt_mem_nhds h)]
      with x hx using hx.le

theorem unitBody_radii (hf : Law f) : BallRadii f (unitBody f) := by
  intro θ
  have hθ := sphere_ne_zero θ.property
  have hp := radialNorm_pos hf hθ
  refine ⟨1 / radialNorm f θ.val, div_pos one_pos hp, ?_, ?_⟩
  · intro r hr
    change radialNorm f (r • θ.val) ≤ 1 ↔ _
    rw [radialNorm_smul hf _ hr, le_div_iff₀ hp]
  · have hi : (∫ r in Ioi (0:ℝ), r^(n+1) * profile f (r • θ.val)) = mass f θ.val / f 0 := by
      simp only [profile, ← mul_div_assoc, integral_div, mass_eq]
    rw [hi, div_pow, one_pow, div_eq_iff (pow_pos hp _).ne', ← mul_div_assoc,
      div_mul_eq_mul_div, mul_assoc, mul_comm (mass f θ.val), radialNorm_pow_mul hf hθ, level]
    have h0 := hf.pos_zero
    field_simp

/-- Ball's Theorem 5 for the exponent and normalization of Lemma 10.2. -/
theorem ballTheorem5 : SmallGain.BallTheorem5 := by
  intro n hn f hf
  exact ⟨unitBody f, unitBody_body hn hf, unitBody_radii hf⟩

end SharpSlicing.BallNorm

end
