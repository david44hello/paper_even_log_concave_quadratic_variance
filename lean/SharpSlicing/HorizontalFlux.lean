-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FluxFunctions
public import SharpSlicing.WeightedTrace

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Observation

open FluxMoments WidthMoments ObservationContinuity
open scoped Matrix.Norms.Elementwise

variable {n k : ℕ} {f : Density n} {t a : ℝ}

theorem fluxC_weight (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    fluxC f k t a = observation f k t a • cov (Uweight f k t a 0) := by
  ext i j
  rw [fluxC_apply hf hk ht ha]
  simp only [Matrix.smul_apply,smul_eq_mul,cov,Matrix.of_apply,Uweight,pow_zero,
    div_one,avg,mul_assoc]

theorem deriv_fluxC_weight (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    deriv (fluxC f k t) a =
      ((k:ℝ) * observation f k t a) • cov (Uweight f k t a 1) - fluxC f k t a := by
  rw [(hasDerivAt_fluxC_a hf hk ht ha).deriv]
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,cov,Matrix.of_apply,
    Uweight,pow_one,div_eq_mul_inv,avg,mul_assoc]

theorem trace_cov_inv {g : Density n} (hg : Law g) :
    ((cov g)⁻¹ * cov g).trace = (n:ℝ) := by
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.posDef.det_pos.ne'),Matrix.trace_one]
  simp

theorem trace_B (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1) (ha : 0 < a) :
    let g := Observation.cond f k t a
    ((cov g)⁻¹ * moment g (potential f)).trace =
      ((cov g)⁻¹ * cov (Uweight f k t a 0)).trace - avg g (potential f) * n := by
  let g := Observation.cond f k t a
  have h := fluxC_weight hf hk ht.1 ha
  unfold fluxC at h
  have he : avg g (potential f) • cov g + moment g (potential f) =
      cov (Uweight f k t a 0) :=
    smul_right_injective _ (observation_pos hf hk ht.1 ha).ne' h
  dsimp only
  rw [← he,Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,
    trace_cov_inv (cond_law hf hk ht.1 ht.2 ha)]
  ring

theorem trace_C_time (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1) (ha : 0 < a) :
    let g := Observation.cond f k t a
    let p := observation f k t a
    let pt := deriv (fun s => observation f k s a) t
    let Ct := deriv (fun s => cov (Observation.cond f k s a)) t
    p * ((cov g)⁻¹ * Ct).trace =
      p * ((cov g)⁻¹ * cov (Uweight f k t a 0)).trace -
      k * p * ((cov g)⁻¹ * cov (Uweight f k t a 1)).trace - pt * n := by
  have hd := ((hasDerivAt_p_t hf hk ht.1 ha).differentiableAt.hasDerivAt.fun_smul
    (hasDerivAt_C_t hf hk ht.1 ha).differentiableAt.hasDerivAt).unique (hasDerivAt_pC_t hf hk ht.1 ha)
  rw [deriv_fluxC_weight hf hk ht.1 ha,fluxC_weight hf hk ht.1 ha,neg_sub] at hd
  have h := congrArg (fun M => ((cov (Observation.cond f k t a))⁻¹ * M).trace) hd
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.trace_add,Matrix.trace_sub,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    trace_cov_inv (cond_law hf hk ht.1 ht.2 ha)] at h
  dsimp only
  linarith only [h]

end Observation

end SharpSlicing

end
