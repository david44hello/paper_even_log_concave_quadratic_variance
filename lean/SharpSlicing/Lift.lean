-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions
public import SharpSlicing.Uniform
public import SharpSlicing.Padding
public import SharpSlicing.Rigidity
public import SharpSlicing.Gains
public import SharpSlicing.Mean
public import SharpSlicing.GammaMass
public import SharpSlicing.Fiber

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

theorem observation_nonneg {n : ℕ} {f : Density n} (hf : Law f) (k : ℕ) (t a : ℝ) :
    0 ≤ observation f k t a := by
  apply integral_nonneg
  intro x
  exact mul_nonneg (ProbabilityTheory.gammaPDFReal_nonneg (by positivity) zero_lt_one _)
    (hf.nonneg x)

/-- Deduction of Theorem 6.1 from the observation bound, the two estimates in
Section 10, the mean bound, and the geometric and integrability facts stated here. -/
theorem lift_of_estimates (hgamma : GammaComparison)
    (hsignal : ∃ a : ℝ, 0 < a ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f →
      a * Real.log (1 + varV f) ≤ information f 11 1)
    (hlow : ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f → varV f ≤ meanV f / 64 →
      ∃ L : Set (Vec n), Body L ∧ meanV f / (n + (3:ℝ)) ≤ gap f - gap (uniform L))
    (hint : ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f →
      IntegrableOn (fun a => gap (uniform (fiber f 11 a)) * observation f 11 1 a) (Ioi 0)) :
    QuantitativeLift := by
  obtain ⟨a, ha, hs⟩ := hsignal
  refine ⟨gainConstant a, lt_min (by positivity) (by norm_num), ?_⟩
  intro n hn f hf
  let S := {x : ℝ | ∃ B : Set (Vec (n+11)), Body B ∧ gap f - gap (uniform B) = x}
  have hi : ∃ x ∈ S, a * Real.log (1 + varV f) / 100 ≤ x := by
    obtain ⟨b,hb,hg⟩ := choose_observation (observation f 11 1)
      (fun b => gap (uniform (fiber f 11 b))) (observation_nonneg hf 11 1)
      (observation_mass hf 11 zero_le_one) (hint hn f hf)
    change gap (uniform (fiber f 11 b)) ≤ expectedGap f 11 at hg
    refine ⟨_,⟨fiber f 11 b, fiber_body hf (by decide : 1 ≤ 11) hb,rfl⟩,?_⟩
    linarith only [hg, hs hn f hf, hgamma hn f hf 11 le_rfl]
  have hl : varV f ≤ meanV f/64 → ∃ y ∈ S, meanV f/(n+(3:ℝ)) ≤ y := by
    intro hv
    obtain ⟨L,hL,hgl⟩ := hlow hn f hf hv
    exact ⟨_,⟨padded L 11,padded_body hL,rfl⟩,by rwa [padded_gap hL]⟩
  obtain ⟨_,⟨B,hB,rfl⟩,hx⟩ := choose_gain (N := n) (by exact_mod_cast hn)
    hf.mean_nonneg hf.mean_le hf.var_nonneg ha S hi hl
  exact ⟨B,hB,hx⟩

/-- Corollary 6.2 from the quantitative comparison and the product with the cube.
The assumption on equality in dimension n+11 is used after establishing strictness. -/
theorem transfer_of_lift (hlift : QuantitativeLift)
    (hbox : ∀ {n : ℕ}, 1 ≤ n → ∀ K : Set (Vec n), Body K →
      Parallelepiped K → gap (uniform K) = 0) : Transfer := by
  intro n hn hs f hf
  obtain ⟨c,hc,hl⟩ := hlift
  obtain ⟨B,hB,hgain⟩ := hl hn f hf
  have hbg : 0 ≤ gap (uniform B) :=
    neg_nonneg.mpr ((hB.phi_nonpos_iff (padded_cov_uniform_det_pos hB)).mpr (hs B hB))
  have hnn : 0 ≤ meanV f / n + Real.log (1 + varV f) :=
    add_nonneg (div_nonneg hf.mean_nonneg (Nat.cast_nonneg _))
      (Real.log_nonneg (by linarith [hf.var_nonneg]))
  have hstrict (hnu : ¬ UniformLaw f) : 0 < gap f :=
    lt_of_le_of_lt hbg (sub_pos.mp ((mul_pos hc (positive_gain hn hf hnu)).trans_le hgain))
  refine ⟨by linarith only [hbg,hgain,mul_nonneg hc.le hnn], hstrict, ?_⟩
  intro he
  by_cases hu : UniformLaw f
  · obtain ⟨K,hK,rfl⟩ := hu
    obtain ⟨hp,hg⟩ := pad_gap (k := 11) hK
    rw [hK.box_iff]
    constructor
    · intro h
      apply pad_rigid hK
      apply he _ hp
      rw [← hp.phi_zero_iff (padded_cov_uniform_det_pos hp)]
      exact neg_eq_zero.mp (hg.trans h)
    · exact hbox hn K hK
  · refine iff_of_false (hstrict hu).ne' ?_
    rintro ⟨K,hK,_,heq⟩
    exact hu ⟨K,hK,heq⟩

end SharpSlicing

end
