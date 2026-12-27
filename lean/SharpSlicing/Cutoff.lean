-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Transport

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff
namespace Tests

variable {n : ℕ}

theorem dilated_partial (χ : Vec n → ℝ) (hc : ContDiff ℝ ∞ χ) (r : ℝ) (i : Fin n)
    (x : Vec n) :
    partialD (fun y => χ (r • y)) i x = r * partialD χ i (r • x) := by
  let L := r • ContinuousLinearMap.id ℝ (Vec n)
  have h := ((hc.differentiable (by simp)).differentiableAt (x := L x)).hasFDerivAt.comp x
    L.hasFDerivAt
  change fderiv ℝ (χ ∘ L) x (Pi.single i 1) = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ χ (r • x) (r • Pi.single i 1) = _
  rw [map_smul,smul_eq_mul]
  rfl

theorem continuous_partial {χ : Vec n → ℝ} (hc : ContDiff ℝ ∞ χ) (i : Fin n) :
    Continuous (partialD χ i) :=
  (hc.continuous_fderiv (by simp)).clm_apply continuous_const

theorem cutoff_family (n : ℕ) :
    ∃ ψ : ℕ → Vec n → ℝ, (∀ j, ContDiff ℝ ∞ (ψ j)) ∧
      (∀ j, HasCompactSupport (ψ j)) ∧
      (∀ j x, |ψ j x| ≤ 1) ∧ (∀ x, Tendsto (fun j => ψ j x) atTop (𝓝 1)) ∧
      ∀ i : Fin n, ∃ C : ℝ, (∀ j x, |partialD (ψ j) i x| ≤ C) ∧
        ∀ x, Tendsto (fun j => partialD (ψ j) i x) atTop (𝓝 0) := by
  obtain ⟨χ,_,hs,hc,hb,h1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (univ_mem : (univ : Set (Vec n)) ∈ 𝓝 0)
  let r := fun j : ℕ => 1 / ((j:ℝ)+1)
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  have hr' (j : ℕ) : r j ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlimx (x : Vec n) : Tendsto (fun j => r j • x) atTop (𝓝 0) := by
    simpa only [zero_smul] using hlim.smul_const x
  refine ⟨fun j x => χ (r j • x), fun j => hc.comp (by fun_prop),
    fun j => hs.comp_smul (hr j).ne', ?_, ?_, ?_⟩
  · intro j x
    obtain ⟨h0,h1'⟩ := hb (mem_range_self (r j • x))
    exact (abs_of_nonneg h0).trans_le h1'
  · intro x
    simpa only [h1,Function.comp_def] using (hc.continuous.tendsto 0).comp (hlimx x)
  · intro i
    have hi := continuous_partial hc i
    obtain ⟨C,hC⟩ := hi.bounded_above_of_compact_support (hs.fderiv_apply ℝ (Pi.single i 1))
    refine ⟨C, ?_, ?_⟩
    · intro j x
      rw [dilated_partial _ hc, abs_mul,abs_of_pos (hr j)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hr' j)).trans (hC _)
    · intro x
      simp_rw [dilated_partial _ hc]
      simpa only [zero_mul,Function.comp_def] using hlim.mul ((hi.tendsto 0).comp (hlimx x))

/-- Extend a weak divergence identity from compactly supported cutoffs to
the constant test. Gradients of the cutoffs converge pointwise under a common bound. -/
theorem remove_cutoff (μ : Measure (Vec n)) {A : Vec n → ℝ} {B : Fin n → Vec n → ℝ}
    (ha : Integrable A μ) (hb : ∀ i, Integrable (B i) μ)
    (hw : ∀ ψ : Vec n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, ψ x * A x ∂μ) = ∑ i, ∫ x, partialD ψ i x * B i x ∂μ) :
    (∫ x, A x ∂μ) = 0 := by
  obtain ⟨ψ,hc,hs,hbnd,hlim,hgrad⟩ := cutoff_family n
  have hl : Tendsto (fun j => ∫ x, ψ j x * A x ∂μ) atTop (𝓝 (∫ x, A x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖A x‖)
    · exact fun j => (hc j).continuous.aestronglyMeasurable.mul ha.aestronglyMeasurable
    · exact ha.norm
    · intro j
      refine ae_of_all _ fun x => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hbnd j x)
    · exact ae_of_all _ fun x => by simpa using (hlim x).mul_const (A x)
  have hr (i : Fin n) :
      Tendsto (fun j => ∫ x, partialD (ψ j) i x * B i x ∂μ) atTop (𝓝 0) := by
    obtain ⟨C,hC,hd⟩ := hgrad i
    rw [← integral_zero (μ := μ) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun x => C * ‖B i x‖)
    · exact fun j => (continuous_partial (hc j) i).aestronglyMeasurable.mul
        (hb i).aestronglyMeasurable
    · exact (hb i).norm.const_mul C
    · intro j
      refine ae_of_all _ fun x => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC j x) (norm_nonneg _)
    · exact ae_of_all _ fun x => by simpa using (hd x).mul_const (B i x)
  simp_rw [fun j => hw _ (hc j) (hs j)] at hl
  exact tendsto_nhds_unique hl (by simpa using tendsto_finsetSum Finset.univ (fun i _ => hr i))

end Tests

end SharpSlicing

end
