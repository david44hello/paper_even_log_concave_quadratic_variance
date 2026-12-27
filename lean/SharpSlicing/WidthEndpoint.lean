-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.WidthEndpointLimit
public import SharpSlicing.ConditionalBracket

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.WidthEndpoint

open Observation WidthMoments

variable {n k : ℕ} {f : Density n} {t a : ℝ}

/-- Precomposing a test with scalar multiplication preserves admissibility
and transports its weighted derivative. -/
theorem mixedVariance_scale {g w : Density n} (hm : WidthDual.MixedVariance g w k) (c : ℝ) :
    WidthDual.MixedVariance g (fun x => c * w x) k := by
  intro A hA F hF
  have hG : WidthDual.IsTest (fun r => F (c * r)) := by
    obtain ⟨d,b,e,h⟩ := hF
    refine ⟨d,b*c,e*c⁻¹,fun r => ?_⟩
    dsimp only
    rw [h, mul_inv_rev]
    ring
  have he : WidthDual.energy g w (fun r => F (c * r)) =
      WidthDual.energy g (fun x => c * w x) F := by
    unfold WidthDual.energy
    congr 1
    funext x
    rw [deriv_comp_mul_left, smul_eq_mul]
    ring
  have h := hm A hA _ hG
  rw [he] at h
  exact h

private theorem fixed_width (hf : Law f) (hk : 3 ≤ k) (ha : 0 < a)
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hm : WidthDual.MixedVariance (Observation.cond f k t (t*a)) (normWidth f k t (t*a)) k) :
    WidthDual.MixedVariance (Observation.cond f k t (t*a)) (normWidth f k 1 a) k := by
  let c := widthMean f k t (t*a) / (t * widthMean f k 1 a)
  have hw : normWidth f k 1 a = fun x => c * normWidth f k t (t*a) x := by
    have hr := widthMean_pos hf hk ht.1 (mul_pos ht.1 ha)
    have hr' := widthMean_pos hf hk zero_lt_one ha
    have ht' := ht.1
    funext x
    dsimp only [c, normWidth]
    rw [residual_scale]
    field_simp
  rw [hw]
  exact mixedVariance_scale hm c

/-- Lemma 8.1 at time one. The observation t a keeps the cut V < a fixed
as t increases to one, so even the reciprocal width test is fixed. -/
theorem mixedVariance_one (hsm : Curvature.SmoothMixed) (hkm : Published.KippMilmanApprox)
    (hn : 1 ≤ n) (hf : Law f) (hk : 3 ≤ k) (ha : 0 < a) :
    WidthDual.MixedVariance (Observation.cond f k 1 a) (normWidth f k 1 a) k := by
  intro A hA F hF
  have hw := conditional_width hf hk ⟨zero_lt_one, le_rfl⟩ ha
  obtain ⟨hm,he⟩ := hF.mem hw
  have hv := variance_limit hf hk ha ((WidthDual.quad_mem hw.law A).add hm)
  have hc : Continuous (fun C : Mat n => (A * C * A * C).trace) := by fun_prop
  have htr := (hc.tendsto _).comp (cov_limit hf hk ha)
  have hE := square_limit hf hk ha he
  refine le_of_tendsto_of_tendsto hv ((htr.const_mul (549/100)).add (hE.div_const (k : ℝ))) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact fixed_width hf hk ha ht
    (WidthApprox.mixedVariance hsm hkm hn hf hk ht (mul_pos ht.1 ha)) A hA F hF

theorem mixedVariance (hsm : Curvature.SmoothMixed) (hkm : Published.KippMilmanApprox)
    (hn : 1 ≤ n) (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0 : ℝ) 1) (ha : 0 < a) :
    WidthDual.MixedVariance (Observation.cond f k t a) (normWidth f k t a) k := by
  rcases ht.2.eq_or_lt with h | h
  · subst t
    exact mixedVariance_one hsm hkm hn hf hk ha
  · exact WidthApprox.mixedVariance hsm hkm hn hf hk ⟨ht.1,h⟩ ha

theorem mixedDual (hsm : Curvature.SmoothMixed) (hkm : Published.KippMilmanApprox)
    (hn : 1 ≤ n) (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0 : ℝ) 1) (ha : 0 < a) :
    WidthDual.MixedDual (Observation.cond f k t a) (normWidth f k t a) k :=
  (mixedVariance hsm hkm hn hf hk ht ha).mixedDual (conditional_width hf hk ht ha)

/-- Proposition 9.1, including time one and the constant-residual case. -/
theorem conditional_bracket (hsm : Curvature.SmoothMixed) (hkm : Published.KippMilmanApprox)
    (hn : 1 ≤ n) (hf : Law f) (hk : 11 ≤ k) (ht : t ∈ Ioc (0 : ℝ) 1) (ha : 0 < a) :
    zValue (Observation.cond f k t a) (normWidth f k t a) / 100 ≤
      bracket (Observation.cond f k t a) (normWidth f k t a) k :=
  Observation.conditional_bracket hf hk ht ha (mixedVariance hsm hkm hn hf (by omega) ht ha)

open scoped Matrix MatrixOrder

/-- Pass from raw quadratic forms to Y = C^(-1/2) X. -/
theorem whiten {g w : Density n} (hg : Law g) (hm : WidthDual.MixedVariance g w k)
    (Λ : Mat n) (hΛ : Λ.IsSymm) (F : ℝ → ℝ) (hF : WidthDual.IsTest F) :
    var g ((fun x => quad Λ ((CFC.sqrt (cov g))⁻¹ *ᵥ x)) + (F ∘ w)) ≤
      549/100 * (Λ * Λ).trace + WidthDual.energy g w F / k := by
  let S := CFC.sqrt (cov g)
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSS : S * S = cov g := CFC.sqrt_mul_sqrt_self _ hg.posDef.posSemidef.nonneg
  have hu : IsUnit S.det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply ((Commute.refl S).isUnit_mul_iff.mp ?_).1
    rw [hSS]
    exact hg.posDef.isUnit
  have hi := Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian
  have hA : (S⁻¹ * Λ * S⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hi.eq, hΛ.eq, Matrix.mul_assoc]
  have ht : (S⁻¹ * Λ * S⁻¹ * cov g * (S⁻¹ * Λ * S⁻¹) * cov g).trace = (Λ * Λ).trace := by
    rw [← hSS]
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _ hu,
      Matrix.mul_nonsing_inv_cancel_right _ _ hu]
    rw [Matrix.trace_mul_comm _ S, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  have h := hm _ hA F hF
  rw [ht] at h
  have hq : (fun x => quad Λ (S⁻¹ *ᵥ x)) = quad (S⁻¹ * Λ * S⁻¹) :=
    funext (Variance.quad_map hi)
  rw [← hq] at h
  exact h

/-- The whitened inequality (8.1), for all symmetric matrices and all the
tests in the span of 1, w and 1/w. -/
theorem mixedVariance_whitened (hsm : Curvature.SmoothMixed) (hkm : Published.KippMilmanApprox)
    (hn : 1 ≤ n) (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0 : ℝ) 1) (ha : 0 < a)
    (Λ : Mat n) (hΛ : Λ.IsSymm) (F : ℝ → ℝ) (hF : WidthDual.IsTest F) :
    let g := Observation.cond f k t a
    let w := normWidth f k t a
    var g (fun x => quad Λ ((CFC.sqrt (cov g))⁻¹ *ᵥ x) + F (w x)) ≤
      549/100 * (Λ * Λ).trace + avg g (fun x => (w x * deriv F (w x))^2) / k :=
  whiten (cond_law hf hk ht.1 ht.2 ha) (mixedVariance hsm hkm hn hf hk ht ha) Λ hΛ F hF

end SharpSlicing.WidthEndpoint

end
