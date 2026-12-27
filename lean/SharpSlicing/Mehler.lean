-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.TransportCovariance

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Gaussian

variable {n : ℕ} {P : ℕ → Scalar n → Scalar n} {u v : Scalar n}

local instance normal_mehler_prob (n : ℕ) : IsProbabilityMeasure (normal n) := by
  unfold normal
  infer_instance

/-- Weak number-operator equation for the integral of the Mehler operators. -/
theorem weak_equation (h : Hermite P) (hu : MemLp u 2 (normal n))
    (hr : H1 (R u)) (hv : H1 v) :
    inner (fun x => u x - R u x) v = energy (R u) v := by
  have h1 := h.gradient _ _ hr hv
  have h2 := h.parseval _ _ hr.square hv.square
  have hs := h1.add h2
  have hh (k : ℕ) : (k:ℝ) * inner (P k (R u)) (P k v) + inner (P k (R u)) (P k v) =
      inner (P k u) (P k v) := by
    rw [h.mehler u hu,left_multiple,← add_one_mul, mul_inv_cancel_left₀ (by positivity)]
  simp_rw [hh] at hs
  have he := (h.parseval _ _ hu hv.square).unique hs
  unfold inner at he ⊢
  simp_rw [sub_mul]
  have hL : Integrable (fun x => u x*v x) (normal n) := hu.integrable_mul hv.square
  have hR : Integrable (fun x => R u x*v x) (normal n) := hr.square.integrable_mul hv.square
  rw [integral_sub hL hR]
  linarith

theorem R_even (he : ∀ x, u (-x) = u x) (x : Vec n) : R u (-x) = R u x := by
  unfold R
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  let F := fun y : Vec n => u (r • (-x) + Real.sqrt (1-r^2) • y)
  have hh := Tests.normal_neg n
  have hm : MeasurePreserving (MeasurableEquiv.neg (Vec n)) (normal n) (normal n) :=
    ⟨measurable_neg,hh⟩
  have h := hm.integral_comp' F
  refine Eq.trans h.symm ?_
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change u (r • (-x) + Real.sqrt (1-r^2) • (-y)) = _
  rw [smul_neg,smul_neg,← neg_add,he]

theorem R_bounded {C : ℝ} (hu : ∀ x, ‖u x‖ ≤ C) (x : Vec n) :
    ‖R u x‖ ≤ C := by
  have h (r : ℝ) : ‖∫ y, u (r • x + Real.sqrt (1-r^2) • y) ∂normal n‖ ≤ C := by
    simpa using norm_integral_le_of_norm_le_const
      (μ := normal n) (f := fun y => u (r • x + Real.sqrt (1-r^2) • y))
      (ae_of_all _ fun _ => hu _)
  unfold R
  have he := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Icc (0:ℝ) 1))
    (f := fun r => ∫ y, u (r • x + Real.sqrt (1-r^2) • y) ∂normal n) (ae_of_all _ h)
  simpa [Measure.real,Real.volume_Icc] using he

theorem R_weak_energy (h : Hermite P) (hu : MemLp u 2 (normal n)) (hr : H1 (R u)) :
    energy (R u) (R u) + inner (R u) (R u) = inner u (R u) := by
  rw [← weak_equation h hu hr hr]
  unfold inner
  simp_rw [sub_mul]
  have hL : Integrable (fun x => u x*R u x) (normal n) := hu.integrable_mul hr.square
  have hR : Integrable (fun x => R u x*R u x) (normal n) := hr.square.integrable_mul hr.square
  rw [integral_sub hL hR]
  ring

end Gaussian

end SharpSlicing

end
