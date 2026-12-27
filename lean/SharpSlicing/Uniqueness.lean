-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

/-!
# Uniqueness of the Gaussian transport gradient

Write `d = φ - ψ`, `T = grad φ`, and `S = grad ψ`. When `T x = S y`, the two
tangent inequalities give `d x ≤ φ z - ψ y - Dψ(y)(z - y)` for every z.
Taking z equal to y gives `d x ≤ d y`. Thus for each superlevel set A of d,
the preimage of T(A) under S lies in A. Equal pushforwards force this inclusion
to be an equality almost everywhere. Full support and continuity then give
the first inequality with x equal to y, so S y is a supporting slope of φ at y.
-/

@[expose] public section
noncomputable section

namespace SharpSlicing.Uniqueness

open Filter MeasureTheory Set ProbabilityTheory
open scoped ContDiff

variable {n : ℕ} {φ ψ : Density n}

/-- If matching images force both comparisons, the second comparison also
holds at each common source point. -/
private theorem compare_of_map_eq {μ : Measure (Vec n)} [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ] {T S : Vec n → Vec n} {d e : Density n}
    (hT : Continuous T) (hS : Continuous S) (hmap : μ.map T = μ.map S)
    (hd : Continuous d) (he : Continuous e)
    (h : ∀ x y, T x = S y → d x ≤ d y ∧ d x ≤ e y) (y : Vec n) :
    d y ≤ e y := by
  by_contra! hlt
  obtain ⟨r, her, hrd⟩ := exists_between hlt
  let A := {x | r ≤ d x}
  let B := T '' A
  have hA : IsClosed A := isClosed_le continuous_const hd
  have hB : MeasurableSet B := by
    have hσ : IsSigmaCompact A :=
      isSigmaCompact_univ.of_isClosed_subset hA (subset_univ _)
    obtain ⟨K, hK, hcov⟩ := hσ.image hT
    change MeasurableSet (T '' A)
    rw [← hcov]
    exact MeasurableSet.iUnion (fun i => (hK i).isClosed.measurableSet)
  -- The second preimage of B is contained in A and has at least its mass.
  have hsub : S ⁻¹' B ⊆ A := by
    rintro w ⟨x, hx, hxw⟩
    exact le_trans hx (h x w hxw).1
  have hmass : μ A ≤ μ (S ⁻¹' B) := by
    rw [← Measure.map_apply hS.measurable hB, ← hmap, Measure.map_apply hT.measurable hB]
    exact measure_mono (subset_preimage_image T A)
  have hae := ae_eq_of_subset_of_measure_ge hsub hmass
    (hS.measurable hB).nullMeasurableSet (measure_ne_top μ A)
  -- An open region with e < r < d would contradict this almost everywhere equality.
  have hopen : IsOpen ({w | e w < r} ∩ {w | r < d w}) :=
    (isOpen_lt he continuous_const).inter (isOpen_lt continuous_const hd)
  obtain ⟨w, hw, hew, hdw⟩ := (Measure.dense_of_ae (eventuallyEqSet_iff.mp hae)).exists_mem_open
    hopen ⟨y, her, hrd⟩
  change e w < r at hew
  change r < d w at hdw
  obtain ⟨x, hx, hxw⟩ := hw.mpr hdw.le
  exact hew.not_ge (le_trans hx (h x w hxw).2)

/-- Restrict to the line from x to z and compare the derivative to the secant. -/
private theorem tangent_le (hφ : Differentiable ℝ φ) (hc : ConvexOn ℝ univ φ)
    (x z : Vec n) : fderiv ℝ φ x (z - x) ≤ φ z - φ x := by
  let L : ℝ →ᵃ[ℝ] Vec n := AffineMap.lineMap x z
  have hL : HasDerivAt L (z - x) 0 := AffineMap.hasDerivAt_lineMap
  have hd := (hφ (L 0)).hasFDerivAt.comp_hasDerivAt 0 hL
  have hs := (hc.comp_affineMap L).le_slope_of_hasDerivAt
    (mem_univ _) (mem_univ _) zero_lt_one hd
  simpa [slope_def_field, L] using hs

private theorem fderiv_eq_of_grad_eq {x y : Vec n} (h : grad φ x = grad ψ y) :
    fderiv ℝ φ x = fderiv ℝ ψ y := by
  have he : (fderiv ℝ φ x).toLinearMap = (fderiv ℝ ψ y).toLinearMap := by
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact congrFun h i
  exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun he v

private theorem continuous_grad (hφ : ContDiff ℝ 1 φ) : Continuous (grad φ) :=
  continuous_pi fun _ => (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Two continuously differentiable convex potentials with the same gradient
pushforward of a finite measure of full support have equal gradients everywhere. -/
theorem grad_eq_of_map_eq {μ : Measure (Vec n)} [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ] (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hcφ : ConvexOn ℝ univ φ) (hcψ : ConvexOn ℝ univ ψ)
    (hmap : μ.map (grad φ) = μ.map (grad ψ)) : grad φ = grad ψ := by
  have hdφ := hφ.differentiable one_ne_zero
  have hdψ := hψ.differentiable one_ne_zero
  -- Every tangent of ψ supports φ at the same point after vertical translation.
  have hs (y z : Vec n) : φ y - ψ y ≤ φ z - ψ y - fderiv ℝ ψ y (z - y) := by
    refine compare_of_map_eq (continuous_grad hφ) (continuous_grad hψ) hmap
      (hφ.continuous.sub hψ.continuous)
      ((continuous_const.sub hψ.continuous).sub
        ((hψ.continuous_fderiv one_ne_zero).clm_apply (continuous_const.sub continuous_id)))
      ?_ y
    intro x w hxw
    have hb (u : Vec n) : φ x - ψ x ≤ φ u - ψ w - fderiv ℝ ψ w (u - w) := by
      have hp := tangent_le hdφ hcφ x u
      have hq := tangent_le hdψ hcψ w x
      rw [fderiv_eq_of_grad_eq hxw, map_sub] at hp
      rw [map_sub] at hq ⊢
      linarith
    exact ⟨by simpa using hb w, hb z⟩
  funext y
  have hm : IsLocalMin (fun z => φ z - fderiv ℝ ψ y z) y := by
    apply Eventually.of_forall
    intro z
    have h := hs y z
    rw [map_sub] at h
    change φ y - fderiv ℝ ψ y y ≤ φ z - fderiv ℝ ψ y z
    linarith
  have he := sub_eq_zero.mp (hm.hasFDerivAt_eq_zero
    ((hdφ y).hasFDerivAt.sub (fderiv ℝ ψ y).hasFDerivAt))
  funext i
  exact DFunLike.congr_fun he (Pi.single i 1)

/-- Uniqueness used for reflection symmetry in Section 2 of the paper. -/
theorem kippUnique : Published.KippUnique := by
  intro n _ f V α β _ φ ψ ht hu
  let _ : IsProbabilityMeasure (normal n) := by unfold normal; infer_instance
  let _ : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  let _ : Measure.IsOpenPosMeasure (normal n) := by unfold normal; infer_instance
  exact grad_eq_of_map_eq (ht.1.of_le (by simp)) (hu.1.of_le (by simp))
    ht.2.1 hu.2.1 (ht.2.2.1.trans hu.2.2.1.symm)

end SharpSlicing.Uniqueness

end
