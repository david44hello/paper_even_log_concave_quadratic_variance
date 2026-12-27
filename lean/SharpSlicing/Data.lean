-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.UniformBounds
public import SharpSlicing.Transport

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff Matrix
open Tests

namespace Tests

variable {n : ℕ} {f V φ : Density n} {α β : ℝ}

theorem grad_cont (hφ : ContDiff ℝ ∞ φ) : Continuous (grad φ) :=
  continuous_pi fun i => (partial_smooth hφ i).continuous

theorem curvature_entries (hv : ContDiff ℝ ∞ V) (hφ : ContDiff ℝ ∞ φ)
    (ha : 0 < α) (h : hessianBounds V α β)
    (hJ : Entries (normal n) ⊤ (hessian φ)) :
    Entries (normal n) ⊤ (curvature V (grad φ)) := by
  let _ : IsProbabilityMeasure (normal n) := by unfold normal; infer_instance
  have hV : Entries (normal n) ⊤ (fun x => hessian V (grad φ x)) := by
    intro i j
    have hc := (hess_smooth hv i j).continuous.comp (grad_cont hφ)
    exact MemLp.of_bound hc.aestronglyMeasurable β (ae_of_all _ fun x =>
      abs_of_diag (pos_hess hv h ha (grad φ x)).posSemidef
        (diag_of_bound fun v => (h (grad φ x) v).2) i j)
  exact (hJ.mul hV ⊤).mul hJ ⊤

theorem data_of_transport (hk : Published.KippMilman) (hw : Published.KippCompact)
    (hn : 1 ≤ n) (hr : Regular f V α β) (ht : Transport f α β φ) :
    TestData (hessian φ) (curvature V (grad φ)) := by
  let _ : IsProbabilityMeasure (normal n) := by unfold normal; infer_instance
  obtain ⟨he,hg⟩ := (hk hn f V α β hr).2 φ ht
  obtain ⟨hj,hi⟩ := hess_bound ht.1
    (inv_pos.mpr (Real.sqrt_pos.mpr (hr.2.2.2.1.trans_le hr.2.2.2.2.1))) ht.2.2.2 (normal n)
  exact ⟨hess_smooth ht.1, hess_symm ht.1, hj,hi,
    curvature_entries hr.2.2.1 ht.1 hr.2.2.2.1 hr.2.2.2.2.2 hj,
    gradL2_of_integrable (hess_smooth ht.1) hg, operator_eq he,hw hn f V α β hr φ ht⟩

end Tests

end SharpSlicing

end
