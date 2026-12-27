-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions
public import SharpSlicing.Power
public import SharpSlicing.Marginal

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ} {f : Density n}

theorem power_one (hf : Law f) : powerLaw f 1 = f := by
  funext x
  simp only [powerLaw,Real.rpow_one,hf.mass,div_one]

theorem power_direction (hf : Law f) {d : ℝ}
    (hd : HasDerivAt (fun t => phi (powerLaw f t)) d 1) (hne : d ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ |t-1| < ε ∧ 0 < (t-1)*d ∧
      Law (powerLaw f t) ∧ phi f < phi (powerLaw f t) := by
  let F := fun t => phi (powerLaw f t)
  have hnear : ∀ᶠ t : ℝ in 𝓝 1, 0 < t ∧ |t-1| < ε :=
    (lt_mem_nhds zero_lt_one).and (by
      filter_upwards [Metric.ball_mem_nhds (1:ℝ) hε] with t ht
      rwa [Metric.mem_ball, Real.dist_eq] at ht)
  have he : F 1 = phi f := by simp [F,power_one hf]
  obtain ⟨hl,hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  rcases hne.lt_or_gt with hneg | hpos
  · have hlt : ∀ᶠ t in 𝓝[<] (1:ℝ), slope F 1 t < 0 := hl.eventually (gt_mem_nhds hneg)
    obtain ⟨t,⟨ht,heps⟩,hs,htl⟩ :=
      ((hnear.filter_mono nhdsWithin_le_nhds).and (hlt.and self_mem_nhdsWithin)).exists
    have ht1 : t < 1 := htl
    rw [slope_comm] at hs
    exact ⟨t,ht,heps,mul_pos_of_neg_of_neg (sub_neg.mpr ht1) hneg,
      (law_power hf ht).2,he ▸ (slope_neg_iff_of_le ht1.le).mp hs⟩
  · have hgt : ∀ᶠ t in 𝓝[>] (1:ℝ), 0 < slope F 1 t := hr.eventually (lt_mem_nhds hpos)
    obtain ⟨t,⟨ht,heps⟩,hs,htr⟩ :=
      ((hnear.filter_mono nhdsWithin_le_nhds).and (hgt.and self_mem_nhdsWithin)).exists
    have ht1 : 1 < t := htr
    exact ⟨t,ht,heps,mul_pos (sub_pos.mpr ht1) hpos,
      (law_power hf ht).2,he ▸ (slope_pos_iff_of_le ht1.le).mp hs⟩

/-- The exact second order gain. The scalar t denotes tr(M²). -/
theorem stationary_gain {t v : ℝ} (hv : 0 < v) (hc : t^2 ≤ 549/100 * v * t) :
    0 < 51/200 * v ∧ 51/200 * v ≤ 3*v - t/2 := by
  have ht : t ≤ 549/100 * v := by
    by_contra! h
    have ht := lt_trans (by positivity : 0 < 549/100 * v) h
    nlinarith [mul_lt_mul_of_pos_right h ht]
  exact ⟨by positivity,by linarith⟩

theorem improved_from_expansion {v t : ℝ} (hv : 0 < v) (hc : t^2 ≤ 549/100 * v * t)
    (hl : Tendsto (fun s => (phi (intervalLaw f s) - phi f)/s^2)
      (𝓝[>] (0:ℝ)) (𝓝 (3*v-t/2))) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), phi f < phi (intervalLaw f s) := by
  obtain ⟨hp,hb⟩ := stationary_gain hv hc
  filter_upwards [hl.eventually (lt_mem_nhds (hp.trans_le hb)), self_mem_nhdsWithin]
    with s hs hs0
  have hsp : 0 < s := hs0
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sq_pos_of_pos hsp)).mp hs)

/-- The two branches of Theorem 1.2. Only the stationary case needs an expansion. -/
theorem perturbation_cases (hf : Law f) {d : ℝ}
    (hd : HasDerivAt (fun t => phi (powerLaw f t)) d 1)
    (hcase : d = 0 → ∃ v t : ℝ, 0 < v ∧ t^2 ≤ 549/100*v*t ∧
      (∀ᶠ s in 𝓝[>] (0:ℝ), Law (intervalLaw f s)) ∧
      Tendsto (fun s => (phi (intervalLaw f s)-phi f)/s^2)
        (𝓝[>] (0:ℝ)) (𝓝 (3*v-t/2))) :
    Improved f ∧ (d = 0 → ∀ᶠ s in 𝓝[>] (0 : ℝ), Law (intervalLaw f s) ∧
        phi f < phi (intervalLaw f s) ∧ HasMarginal f s) := by
  by_cases h : d = 0
  · obtain ⟨v,t,hv,hc,hg,hl⟩ := hcase h
    have he := hg.and (improved_from_expansion hv hc hl)
    obtain ⟨s,hs,hs'⟩ := he.exists
    exact ⟨Or.inr ⟨_,hs,hs'⟩,fun _ => he.mono fun r hr =>
      ⟨hr.1, hr.2, marginal_formula f r⟩⟩
  · obtain ⟨t,_,_,_,ht,ht'⟩ := power_direction hf hd h 1 zero_lt_one
    exact ⟨Or.inl ⟨_,ht,ht'⟩,fun he => (h he).elim⟩

end SharpSlicing

end
