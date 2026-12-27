-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Weighted
public import SharpSlicing.MixedTrace
public import SharpSlicing.Milestone

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open Weighted

namespace Tilt

variable {n : ℕ} {f : Density n}

def horizontalCov (f : Density n) (s : ℝ) : Mat n :=
  Matrix.of fun i j => avg f (fun x => x i * x j * width f s x) / avg f (width f s)

theorem horizontal_taylor (hf : Law f) (hi : cov f = 1) :
    Tendsto (fun s => (Real.log (horizontalCov f s).det + s*(mixed f).trace)/s^2)
      (𝓝[>] (0:ℝ)) (𝓝 (-(mixed f * mixed f).trace/2)) := by
  apply logdet_taylor _ (mixed_symm _)
  intro i j
  have h := tendsto_normalized_avg_mul_width_sub_div_sq hf hf.centered_mean hf.int_centered_pow
    (Y := fun x => x i * x j) (hf.int_coord_pair i j) (hf.int_coord_pair_centered i j)
  refine h.congr' (Eventually.of_forall fun s => ?_)
  have hij : avg f (fun x => x i * x j) = (1:Mat n) i j := congrFun (congrFun hi i) j
  simp only [horizontalCov, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, mixed, hij]
  ring

theorem interval_formula (hf : Law f) (hi : cov f = 1) {s : ℝ} (hs : 0 < s)
    (h3 : 0 < avg f (fun x => width f s x ^ 3)) :
    phi (intervalLaw f s) - phi f =
      Real.log (horizontalCov f s).det + (Real.log (avg f (fun x => width f s x ^ 3)) -
        3 * Real.log (avg f (width f s)) -
        2 * (avg f (fun x => centered f x * width f s x) / avg f (width f s))) := by
  have hZ := zero_lt_one.trans_le (hf.mean_width_ge_one s)
  have hD := (interval_law hf hs).posDef.det_pos
  rw [cov_det_intervalLaw_of_norm hf hZ hf.int_norm_mixed] at hD
  have hC : 0 < (horizontalCov f s).det :=
    pos_of_mul_pos_right hD (div_pos h3 (by positivity)).le
  rw [phi_intervalLaw_sub_phi hf hZ
    ((integrable_prod_pow_iff_integrable_norm_pow hf).mpr hf.int_norm_mixed) h3 hC,
    hi,Matrix.det_one,Real.log_one]
  unfold horizontalCov
  ring

theorem stationary_taylor (hf : Law f) (hi : cov f = 1)
    (ht : 2*varV f - (mixed f).trace = 0) :
    Tendsto (fun s => (phi (intervalLaw f s)-phi f)/s^2) (𝓝[>] (0:ℝ))
      (𝓝 (3*varV f - (mixed f * mixed f).trace/2)) := by
  have hu := tendsto_scalar_phi_diff_div_sq hf hf.centered_mean hf.int_centered_pow
  simp_rw [hf.centered_second] at hu
  have h := (horizontal_taylor hf hi).add hu
  rw [show -(mixed f * mixed f).trace/2 + 3*varV f =
      3*varV f - (mixed f * mixed f).trace/2 by ring] at h
  refine h.congr' ?_
  have he := (tendsto_avg_width_pow_three hf hf.centered_mean hf.int_centered_pow).eventually
    (lt_mem_nhds zero_lt_one)
  filter_upwards [he, self_mem_nhdsWithin] with s hs3 hs
  rw [interval_formula hf hi hs hs3, ← sub_eq_zero.mp ht]
  ring

theorem phi_invariant (hf : Law f) (L : Vec n ≃ₗ[ℝ] Vec n) :
    phi (Affine.transform L f) = phi f :=
  Affine.phi_transform L hf.mass hf.int_coord_pair hf.integrable_entropy hf.posDef.det_pos.ne'

theorem power_invariant (hf : Law f) (L : Vec n ≃ₗ[ℝ] Vec n) :
    (fun t => phi (powerLaw (Affine.transform L f) t)) =ᶠ[𝓝 (1:ℝ)]
      (fun t => phi (powerLaw f t)) := by
  filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with t ht
  rw [Affine.powerLaw_transform L hf.nonneg, phi_invariant (law_power hf ht).2]

theorem interval_invariant (hf : Law f) (L : Vec n ≃ₗ[ℝ] Vec n) {s : ℝ} (hs : 0 < s) :
    phi (intervalLaw (Affine.transform L f) s) = phi (intervalLaw f s) := by
  rw [Affine.intervalLaw_transform L hf.mass hf.integrable_entropy,
    phi_invariant (interval_law hf hs)]

end Tilt

/-- Theorem 1.2, both perturbations, assuming Theorem 1.1. -/
theorem strict_of_variance (hv : VarianceBound) : StrictImprovement := by
  apply strict_of_expansion
  intro n hn f hf _
  obtain ⟨L,hiso⟩ := exists_whitening hf
  have hg := Affine.law_transform L hf
  have hder := Tilt.phi_derivative hg hiso
  refine ⟨_,hder.congr_of_eventuallyEq (Tilt.power_invariant hf L).symm,?_⟩
  intro hz
  have hbound := Tilt.trace_bound hv hn hg hiso
  have ht := Tilt.stationary_taylor hg hiso hz
  rw [Affine.varV_transform L hf.pos_zero.ne'] at hbound ht
  refine ⟨_,hbound,ht.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Tilt.interval_invariant hf L hs, Tilt.phi_invariant hf L]

theorem eventual_of_variance (hv : VarianceBound) (hlim : Published.CubeLimit) :
    EventualStrict :=
  eventual_strict_of_improvement hlim (strict_of_variance hv)

theorem equivalence_of_variance (hv : VarianceBound) (hlim : Published.CubeLimit) :
    SlicingEquivalence :=
  equivalence_of_strict (eventual_of_variance hv hlim)

end SharpSlicing

end
