-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Approximation

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped Matrix
namespace Variance

variable {n : ℕ} {f g : Density n}

theorem avg_measure (hf : Law f) (Y : Vec n → ℝ) :
    avg f Y = ∫ x, Y x ∂densityMeasure f := by
  unfold densityMeasure avg
  rw [integral_withDensity_eq_integral_toReal_smul hf.upper.measurable.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hf.nonneg x), smul_eq_mul, mul_comm])

theorem avg_map (hf : Law f) (hg : Law g) {A : Mat n}
    (hpush : (densityMeasure f).map (Matrix.mulVec A) = densityMeasure g)
    {Y : Vec n → ℝ} (hY : Measurable Y) :
    avg g Y = avg f (fun x => Y (A *ᵥ x)) := by
  rw [avg_measure hg,avg_measure hf,← hpush]
  exact integral_map (show Measurable (Matrix.mulVec A) by fun_prop).aemeasurable
    hY.aestronglyMeasurable

theorem quad_dot (M : Mat n) (x : Vec n) : quad M x = x ⬝ᵥ (M *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, quad, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quad_map {A D : Mat n} (hA : A.IsSymm) (x : Vec n) :
    quad D (A *ᵥ x) = quad (A*D*A) x := by
  rw [quad_dot,quad_dot,Matrix.mul_assoc,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x A,← Matrix.mulVec_transpose,hA.eq]

theorem variance_map (hf : Law f) {M : Mat n} (g : Density n) (A D : Mat n)
    (hg : Law g) (hA : A.PosDef) (hs : A*D*A = M)
    (hpush : (densityMeasure f).map (Matrix.mulVec A) = densityMeasure g) :
    var f (quad M) = var g (quad D) := by
  have hm : Measurable (quad D) := by unfold quad; fun_prop
  have hq := quad_map (D := D) (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)
  have he := avg_map hf hg hpush hm
  simp_rw [hq, hs] at he
  unfold var
  rw [he, avg_map hf hg hpush (show Measurable (fun x => (quad D x - avg f (quad M))^2)
    from (hm.sub measurable_const).pow_const 2)]
  simp_rw [hq, hs]

theorem invertible_enough (hf : Law f) (M : Mat n) (hM : M.IsSymm)
    (hinv : ∀ A : Mat n, A.IsSymm → IsUnit A.det →
      var f (quad A) ≤ 549/100 * (A*A).trace) :
    var f (quad M) ≤ 549/100 * (M*M).trace := by
  let A := fun r : ℝ => M - r • (1 : Mat n)
  have hspec : ∀ᶠ r : ℝ in 𝓝[≠] 0, r ∉ spectrum ℝ M :=
    (nhdsNE_le_cofinite 0) (show (spectrum ℝ M)ᶜ ∈ cofinite from
      by rw [mem_cofinite, compl_compl]; exact M.finite_real_spectrum)
  have hineq : ∀ᶠ r : ℝ in 𝓝[≠] 0,
      var f (quad (A r)) ≤ 549/100 * (A r * A r).trace := by
    filter_upwards [hspec] with r hr
    apply hinv _ (hM.sub (Matrix.isSymm_one.smul r))
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    simpa [A, Algebra.algebraMap_eq_smul_one] using (spectrum.notMem_iff.mp hr).neg
  have hq (x : Vec n) (r : ℝ) : quad (A r) x = quad M x - r * quad 1 x := by
    simp only [quad, A, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have h2 (D : Mat n) := int_quad_pow hf D 2
  have h1 (D : Mat n) : Integrable (fun x => quad D x * f x) := by
    simpa only [pow_one] using int_quad_pow hf D 1
  have hcross : Integrable (fun x => (quad M x * quad 1 x)*f x) := by
    have hm : Measurable (quad M) := by unfold quad; fun_prop
    have hu : Measurable (quad (1 : Mat n)) := by unfold quad; fun_prop
    apply ((h2 M).add (h2 1)).mono' ((hm.mul hu).mul hf.upper.measurable).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    simp only [Pi.add_apply,Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.nonneg x),← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hf.nonneg x)
    have h := sq_nonneg (|quad M x| - |quad (1 : Mat n) x|)
    rw [sub_sq, sq_abs, sq_abs] at h
    nlinarith only [h,sq_nonneg (quad M x),sq_nonneg (quad 1 x)]
  have hex (r : ℝ) :
      var f (quad (A r)) =
      avg f (fun x => quad M x^2) - 2*r*avg f (fun x => quad M x*quad 1 x) +
      r^2*avg f (fun x => quad 1 x^2) - (avg f (quad M)-r*avg f (quad 1))^2 := by
    rw [var_eq_sub hf _ (h1 _) (h2 _)]
    have he (x : Vec n) : quad (A r) x ^ 2*f x =
        quad M x^2*f x - 2*r*(quad M x*quad 1 x*f x) + r^2*(quad 1 x^2*f x) := by
      rw [hq]; ring
    have he' (x : Vec n) : quad (A r) x*f x = quad M x*f x - r*(quad 1 x*f x) := by
      rw [hq]; ring
    have hsub : Integrable (fun x => quad M x^2*f x - 2*r*(quad M x*quad 1 x*f x)) :=
      (h2 M).sub (hcross.const_mul (2*r))
    unfold avg
    simp_rw [he,he']
    rw [integral_add hsub ((h2 1).const_mul _), integral_sub (h2 M) (hcross.const_mul _),
      integral_sub (h1 M) ((h1 1).const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul]
  have hv : Continuous (fun r : ℝ => var f (quad (A r))) := by
    simp_rw [hex]
    fun_prop
  have ht : Continuous (fun r : ℝ => 549/100 * (A r * A r).trace) := by
    unfold A
    fun_prop
  have H := le_of_tendsto_of_tendsto (hv.continuousWithinAt (x := 0))
    (ht.continuousWithinAt (x := 0)) hineq
  simpa [A] using H

end Variance

end SharpSlicing

end
