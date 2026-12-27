-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Hessian
public import SharpSlicing.Quadratic

@[expose] public section
noncomputable section

namespace SharpSlicing.CompactProof

open MeasureTheory ProbabilityTheory Tests
open scoped ContDiff Matrix

variable {n : ℕ}

/- The product Gaussian density, as in JacobiChaosRegular. Only its first
derivative is needed for a compactly supported test. -/
private def kernel (x : Vec n) := ∏ i, gaussianPDFReal 0 1 (x i)

private theorem kernel_nonneg (x : Vec n) : 0 ≤ kernel x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

private theorem normal_density (n : ℕ) :
    normal n = volume.withDensity (fun x => ENNReal.ofReal (kernel x)) := by
  apply Measure.pi_eq
  intro s hs
  have hi : Integrable (kernel (n := n)) volume :=
    Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1)
      (fun _ => integrable_gaussianPDFReal _ _)
  rw [withDensity_apply' _ _, ← ofReal_integral_eq_lintegral_ofReal hi.restrict
    (ae_of_all _ kernel_nonneg), volume_pi, Measure.restrict_pi_pi]
  change ENNReal.ofReal (∫ x : Vec n, ∏ i, gaussianPDFReal 0 1 (x i)
    ∂Measure.pi (fun i => volume.restrict (s i))) = _
  rw [integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1)]
  simp_rw [gaussianReal_apply_eq_integral _ one_ne_zero]
  exact ENNReal.ofReal_prod_of_nonneg fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

private theorem kernel_formula :
    (kernel (n := n)) = fun x => Real.exp (-(1/2 : ℝ) * normSq x) *
      (Real.sqrt (2 * Real.pi))⁻¹ ^ n := by
  funext x
  simp only [kernel, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, normSq, ← Finset.sum_div, Finset.sum_neg_distrib]
  ring_nf

private theorem normSq_smooth : ContDiff ℝ ∞ (normSq (n := n)) := by
  unfold normSq
  fun_prop

private theorem kernel_smooth : ContDiff ℝ ∞ (kernel (n := n)) := by
  rw [kernel_formula]
  exact (contDiff_const.mul normSq_smooth).exp.mul contDiff_const

private theorem partial_kernel (i : Fin n) (x : Vec n) :
    partialD kernel i x = -x i * kernel x := by
  have hq : (normSq (n := n)) = quad 1 := by
    funext y
    simp [Variance.quad_dot, dotProduct, normSq, sq]
  have hd : partialD normSq i x = 2 * x i := by
    rw [hq, Variance.derivative_quad 1 (by simp)]
    simp [Matrix.one_apply]
  have hs := normSq_smooth.differentiable (by simp) x
  have he : DifferentiableAt ℝ (fun y => -(1/2 : ℝ) * normSq y) x := hs.const_mul _
  unfold partialD at hd ⊢
  rw [kernel_formula, fderiv_mul_const he.exp, fderiv_exp he, fderiv_const_mul hs]
  simp [hd]
  ring

private theorem integral_kernel (v : Density n) :
    (∫ x, v x ∂normal n) = ∫ x, kernel x * v x := by
  rw [normal_density, integral_withDensity_eq_integral_toReal_smul
    kernel_smooth.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ =>
      ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (kernel_nonneg _), smul_eq_mul]

/- Retain integrability on both sides so we can sum the identity over
the derivative index and the two matrix indices. -/
private structure IntegralPair (u v : Density n) : Prop where
  left : Integrable u (normal n)
  right : Integrable v (normal n)
  eq : (∫ x, u x ∂normal n) = ∫ x, v x ∂normal n

private theorem sum_pair {ι : Type} [Fintype ι] {u v : ι → Density n}
    (h : ∀ i, IntegralPair (u i) (v i)) :
    IntegralPair (fun x => ∑ i, u i x) (fun x => ∑ i, v i x) := by
  refine ⟨integrable_finsetSum _ fun i _ => (h i).left,
    integrable_finsetSum _ fun i _ => (h i).right, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).left,
    integral_finsetSum _ fun i _ => (h i).right]
  exact Finset.sum_congr rfl fun i _ => (h i).eq

private theorem compact_mul {μ : Measure (Vec n)} [IsLocallyFiniteMeasure μ]
    {w u : Density n} (hw : Continuous w) (hk : HasCompactSupport w) (hu : Continuous u) :
    Integrable (fun x => w x * u x) μ :=
  (hw.mul hu).integrable_of_hasCompactSupport hk.mul_right

/- Differentiate the product of the Gaussian density and the flux.
Compact support of w and its derivative gives all integrability conditions. -/
private theorem gaussian_ibp {w u : Density n} (hw : ContDiff ℝ ∞ w)
    (hk : HasCompactSupport w) (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    IntegralPair (fun x => w x * (x i * u x - partialD u i x))
      (fun x => partialD w i x * u x) := by
  let _ : IsProbabilityMeasure (normal n) := by unfold normal; infer_instance
  have hwi := (partial_smooth hw i).continuous
  have hki : HasCompactSupport (partialD w i) := hk.fderiv_apply ℝ (Pi.single i 1)
  refine ⟨compact_mul hw.continuous hk (((continuous_apply i).mul hu.continuous).sub
    (partial_smooth hu i).continuous), compact_mul hwi hki hu.continuous, ?_⟩
  let g : Density n := fun x => kernel x * u x
  have hg : ContDiff ℝ ∞ g := kernel_smooth.mul hu
  have hd (x : Vec n) : partialD g i x =
      kernel x * partialD u i x + u x * (-x i * kernel x) := by
    rw [← partial_kernel i x]
    unfold partialD g
    rw [fderiv_fun_mul (kernel_smooth.differentiable (by simp) x)
      (hu.differentiable (by simp) x)]
    rfl
  rw [integral_kernel, integral_kernel]
  calc
    _ = -(∫ x, w x * partialD g i x) := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hd]; ring)
    _ = ∫ x, partialD w i x * g x := by
      have h : (∫ x, w x * partialD g i x) = -(∫ x, partialD w i x * g x) :=
        integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
          (f := w) (g := g) (v := Pi.single i 1)
          (compact_mul hwi hki hg.continuous)
          (compact_mul hw.continuous hk (partial_smooth hg i).continuous)
          (compact_mul hw.continuous hk hg.continuous)
          (fun x _ => hw.differentiable (by simp) x)
          (fun x _ => hg.differentiable (by simp) x)
      rw [h, neg_neg]
    _ = _ := integral_congr_ae (ae_of_all _ fun x => by unfold g; ring)

private theorem smooth_det {J : Tests.Field n} (hJ : Smooth J) :
    ContDiff ℝ ∞ (fun x => (J x).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hJ (σ i) i)

private theorem smooth_inverse {J : Tests.Field n} (hJ : Smooth J)
    (hdet : ∀ x, (J x).det ≠ 0) : Smooth (fun x => (J x)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((smooth_det hJ).inv hdet).mul (smooth_det ?_)
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne ha]
    exact hJ a b

private theorem weighted_ibp {J : Tests.Field n} (hi : Smooth (fun x => (J x)⁻¹))
    {w u : Density n} (hw : ContDiff ℝ ∞ w) (hk : HasCompactSupport w)
    (hu : ContDiff ℝ ∞ u) :
    IntegralPair (fun x => w x * weightedL J u x)
      (fun x => ∑ i, partialD w i x * ((J x)⁻¹ *ᵥ grad u x) i) := by
  have hs (i : Fin n) : ContDiff ℝ ∞ (fun x => ((J x)⁻¹ *ᵥ grad u x) i) := by
    simp only [Matrix.mulVec, dotProduct, grad]
    exact ContDiff.sum fun j _ => (hi i j).mul (partial_smooth hu j)
  simp only [weightedL, Finset.mul_sum]
  exact sum_pair fun i => gaussian_ibp hw hk (hs i) i

private theorem swap_pairs (q : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, q i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, q i j a b := by
  have h : (∑ p : Fin n × Fin n, ∑ r : Fin n × Fin n, q p.1 p.2 r.1 r.2) =
      ∑ r : Fin n × Fin n, ∑ p : Fin n × Fin n, q p.1 p.2 r.1 r.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

/- The trace pairs the (a,b) entry of the test with the (b,a) entry of J.
The inverse acts on derivative indices i,j throughout. -/
private theorem dir_entries (J W : Tests.Field n) (x : Vec n) :
    dir J W x = ∑ a, ∑ b, ∑ i, partialD (fun y => W y a b) i x *
      ((J x)⁻¹ *ᵥ grad (fun y => J y b a) x) i := by
  simp only [dir, dirichlet, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    slots, jacSlot, Matrix.of_apply, Matrix.mulVec, dotProduct, grad, Finset.mul_sum]
  rw [swap_pairs]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact mul_left_comm _ _ _

/-- Gaussian weighted integration by parts for a smooth, everywhere
invertible matrix field and arbitrary compactly supported smooth matrix tests. -/
theorem compactIBP_of_smooth {J : Tests.Field n} (hJ : Smooth J)
    (hdet : ∀ x, (J x).det ≠ 0) : CompactIBP J := by
  intro W hW hk
  have hi := smooth_inverse hJ hdet
  have hc (a b : Fin n) : HasCompactSupport (fun x => W x a b) :=
    hk.comp_left (g := fun M : Mat n => M a b) rfl
  have h := sum_pair fun a => sum_pair fun b =>
    weighted_ibp hi (hW a b) (hc a b) (hJ b a)
  simp only [dir_entries, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    operator, Matrix.of_apply]
  exact h.eq

/-- The compact test identity in the transport setting of Kipp and Milman. -/
theorem compact : Published.KippCompact := by
  intro n _ f V α β hr φ ht
  have hb : 0 < β := hr.2.2.2.1.trans_le hr.2.2.2.2.1
  have hl : 0 < (Real.sqrt β)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  exact compactIBP_of_smooth (hess_smooth ht.1)
    (fun x => (pos_hess ht.1 ht.2.2.2 hl x).det_pos.ne')

end SharpSlicing.CompactProof

end
