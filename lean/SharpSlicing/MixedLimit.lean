-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.RankOne
public import SharpSlicing.VarianceProof

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Curvature

open WidthDual Variance ProbabilityTheory
variable {n : ℕ} {f q : Density n}

theorem quad_L2 (hf : Law f) (M : Mat n) :
    MemLp (quad M) 2 (densityMeasure f) :=
  memLp_density hf (by unfold quad; fun_prop) (int_quad_pow hf M 2)

/-- The singular limit after adding any fixed square-integrable observable. -/
theorem invertible_mixed (hf : Law f) (hq : MemLp q 2 (densityMeasure f))
    (M : Mat n) (hM : M.IsSymm) (e : ℝ)
    (hinv : ∀ A : Mat n, A.IsSymm → IsUnit A.det →
      var f (quad A + q) ≤ 549/100 * (A*A).trace + e) :
    var f (quad M + q) ≤ 549/100 * (M*M).trace + e := by
  let _ := prob hf
  let A := fun r : ℝ => M - r • (1 : Mat n)
  have hspec : ∀ᶠ r : ℝ in 𝓝[≠] 0, r ∉ spectrum ℝ M :=
    (nhdsNE_le_cofinite 0) (show (spectrum ℝ M)ᶜ ∈ cofinite from
      by rw [mem_cofinite, compl_compl]; exact M.finite_real_spectrum)
  have hineq : ∀ᶠ r : ℝ in 𝓝[≠] 0,
      var f (quad (A r) + q) ≤ 549/100 * (A r * A r).trace + e := by
    filter_upwards [hspec] with r hr
    apply hinv _ (hM.sub (Matrix.isSymm_one.smul r))
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    simpa [A, Algebra.algebraMap_eq_smul_one] using (spectrum.notMem_iff.mp hr).neg
  let Q := quad M + q
  let I := quad (1 : Mat n)
  have he (r : ℝ) : quad (A r) + q = Q - r • I := by
    ext x
    simp only [Q,I,quad,A,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
    ring
  have hQ := (quad_L2 hf M).add hq
  have hI := quad_L2 hf 1
  have hv : Continuous (fun r : ℝ => var f (quad (A r) + q)) := by
    simp_rw [he, ← covariance_self hf]
    have hcv (r : ℝ) := covariance_sub_sub hQ (hI.const_smul r) hQ (hI.const_smul r)
    simp only [Q,I,hcv,covariance_smul_left,covariance_smul_right]
    fun_prop
  have ht : Continuous (fun r : ℝ => 549/100 * (A r * A r).trace + e) := by
    unfold A
    fun_prop
  have H := le_of_tendsto_of_tendsto (hv.continuousWithinAt (x := 0))
    (ht.continuousWithinAt (x := 0)) hineq
  simpa [A] using H

end Curvature

end SharpSlicing

end
