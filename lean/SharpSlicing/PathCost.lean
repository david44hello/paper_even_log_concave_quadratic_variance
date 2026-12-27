-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FluxFunctions
public import SharpSlicing.ObservationContinuity
public import SharpSlicing.Flow

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Observation
open ObservationContinuity

variable {n k : ℕ} {f : Density n} {t : ℝ}

theorem cost_meas (hf : Law f) (hk : 1 ≤ k) (t : ℝ) : Measurable (cost f k t) := by
  have hm := density_meas hf hk t
  exact ((measurable_const.mul (hm.mul hm.log).neg).add
    (hm.mul (cov_det_meas hf hk t).log)).add (measurable_const.mul
      (hm.mul (widthSecond_meas hf hk t).log))

def offset (f : Density n) (k : ℕ) :=
  -(2-1/100) * entropyR (gammaDensity k) - Real.log (cov f).det -
    2*k*(∫ r : ℝ, Real.log r * gammaDensity k r)

theorem cost_integral (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) :
    IntegrableOn (cost f k t) (Ioi 0) ∧
    flow f k t - information f k t / 100 =
      (∫ a in Ioi (0:ℝ), cost f k t a) + offset f k := by
  obtain ⟨h1,h2,h3⟩ := integrable_terms hf hk ht
  let p := observation f k t
  let d := fun a => Real.log (cov (Observation.cond f k t a)).det
  let r := fun a => Real.log (widthSecond f k t a)
  let μ := volume.restrict (Ioi (0:ℝ))
  have hA : Integrable (fun a => (2-1/100)*(-(p a * Real.log (p a)))) μ :=
    h1.integrableOn.neg.const_mul _
  have hB : Integrable (fun a => p a * d a) μ := by
    simp_rw [mul_comm (p _)]; exact h2
  have hC : Integrable (fun a => k*(p a * r a)) μ := by
    simp_rw [mul_comm (p _)]; exact h3.const_mul (k:ℝ)
  have hAB : Integrable (fun a => (2-1/100)*(-(p a * Real.log (p a))) + p a * d a) μ := hA.add hB
  refine ⟨hAB.add hC,?_⟩
  have he : flow f k t - information f k t / 100 =
      (∫ a, ((2-1/100)*(-(p a * Real.log (p a))) + p a * d a) + k*(p a*r a) ∂μ)
        + offset f k := by
    rw [integral_add hAB hC,integral_add hA hB,integral_const_mul,integral_neg,
      integral_const_mul,flow,information,entropyR_eq hf k ht.1]
    have hd : (∫ a, p a * d a ∂μ) = horizontal f k t := by
      simp_rw [mul_comm (p _)]; rfl
    have hr : (∫ a, p a * r a ∂μ) = vertical f k t := by
      simp_rw [mul_comm (p _)]; rfl
    rw [hd,hr]
    unfold offset p μ
    ring
  exact he

end Observation

end SharpSlicing

end
