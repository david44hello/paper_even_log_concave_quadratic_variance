-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Strict

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace SharpSlicing.Tilt

/-- Dependence of the second coefficient on a nonnegative variance constant
at an isotropic stationary law. The positivity criterion uses nonuniformity. -/
theorem coefficient {n : ℕ} {f : Density n} (hf : Law f) (hi : cov f = 1)
    (hu : ¬ UniformLaw f) (ht : 2*varV f - (mixed f).trace = 0)
    {c : ℝ} (hc : 0 ≤ c) (hvar : ∀ M : Mat n, M.IsSymm →
      var f (quad M) ≤ c * (M*M).trace) :
    ∃ b : ℝ, Tendsto (fun s => (phi (intervalLaw f s) - phi f)/s^2) (𝓝[>] 0) (𝓝 b) ∧
      (3-c/2)*varV f ≤ b ∧ (0 < (3-c/2)*varV f ↔ c < 6) := by
  let t := (mixed f * mixed f).trace
  have hv := hf.var_pos hu
  have hx := centered_cauchy hf (quad (mixed f)) (hf.int_quad_variance _)
    (by simpa only [sq_abs] using hf.int_centered_pow 2) (hf.int_quad_centered _)
    hf.int_centered hf.centered_mean
  rw [quad_trace hf,hf.centered_second] at hx
  have hs : t^2 ≤ c * varV f * t := by
    unfold t
    linarith only [hx,mul_le_mul_of_nonneg_right (hvar _ (mixed_symm f)) hv.le]
  have hle : t ≤ c * varV f := by
    by_contra! h
    have hp : 0 < t := lt_of_le_of_lt (mul_nonneg hc hv.le) h
    nlinarith only [hs,mul_lt_mul_of_pos_right h hp]
  refine ⟨_,stationary_taylor hf hi ht,?_,?_⟩
  · unfold t at hle
    linarith only [hle]
  · rw [mul_pos_iff_of_pos_right hv]
    constructor <;> intro h <;> linarith only [h]

end SharpSlicing.Tilt

end
