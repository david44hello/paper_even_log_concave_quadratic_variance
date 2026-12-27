-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Potential
public import SharpSlicing.External.TauCeti.Analysis.Convex.Measure

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ} {f : Density n}

namespace Law

theorem full (hf : Law f) : (interior {x | 0 < f x}).Nonempty := by
  apply (hf.concave.1.addHaar_pos_iff_interior_nonempty (μ := volume)).mp
  have hs : Function.support f = {x | 0 < f x} := by
    ext x
    exact (lt_iff_le_and_ne.trans (and_iff_right (hf.nonneg x)) |>.trans ne_comm).symm
  rw [← hs, ← integral_pos_iff_support_of_nonneg hf.nonneg hf.int, hf.mass]
  exact zero_lt_one

theorem uniform_of_const (hf : Law f) (hconst : ∀ x, 0 < f x → f x = f 0) :
    UniformLaw f := by
  let K := {x | 0 < f x}
  have hc : IsClosed K := by
    have he : K = f ⁻¹' Ici (f 0) := by
      ext x
      constructor
      · exact fun h => (hconst x h).ge
      · exact fun h => hf.pos_zero.trans_le h
    rw [he]
    exact hf.upper.isClosed_preimage _
  have he : f = K.indicator (fun _ => f 0) := by
    funext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, hconst x hx]
    · rw [indicator_of_notMem hx]
      exact (le_of_not_gt hx).antisymm (hf.nonneg x)
  have hm : volume.real K * f 0 = 1 := by
    have h := hf.mass
    rw [he, integral_indicator hc.measurableSet, setIntegral_const, smul_eq_mul] at h
    exact h
  have hfinite : volume K ≠ ⊤ := by
    intro h
    simp [Measure.real, h] at hm
  have hb := (Measure.isBounded_iff_measure_ne_top_of_convex volume hf.concave.1 hf.full).mpr hfinite
  refine ⟨K, ⟨(Metric.isCompact_iff_isClosed_bounded).mpr ⟨hc,hb⟩, hf.concave.1,
    fun x => by simp [K, hf.even], hf.full⟩, ?_⟩
  have hnorm : f 0 = (volume.real K)⁻¹ := (inv_eq_of_mul_eq_one_right hm).symm
  exact he.trans (by rw [hnorm]; rfl)

/-- Vanishing mean potential forces uniformity, including the canonical boundary values. -/
theorem uniform_of_mean_zero (hf : Law f) (hm : meanV f = 0) : UniformLaw f := by
  have hnn : 0 ≤ (fun x => potential f x * f x) := by
    intro x
    rcases (hf.nonneg x).eq_or_lt with h | h
    · simp [← h]
    · exact mul_nonneg (hf.potential_nonneg h) h.le
  have hae := (integral_eq_zero_iff_of_nonneg hnn hf.first_integrable).mp hm
  let S := {x | 0 < f x}
  have hinter : interior S ⊆ f ⁻¹' Ici (f 0) := by
    intro x hx
    by_contra hbad
    let U := interior S ∩ (f ⁻¹' Iio (f 0))
    have hopen : IsOpen U := isOpen_interior.inter (hf.upper.isOpen_preimage _)
    have hpos := hopen.measure_pos volume ⟨x,hx,lt_of_not_ge hbad⟩
    apply hpos.ne'
    apply measure_mono_null _ (ae_iff.mp hae)
    intro y hy
    have hypos : 0 < f y := interior_subset hy.1
    have hylt : f y < f 0 := hy.2
    have hpot : 0 < potential f y := sub_pos.mpr (Real.log_lt_log hypos hylt)
    exact (mul_pos hpot hypos).ne'
  have hs := closure_minimal hinter (hf.upper.isClosed_preimage (f 0))
  rw [hf.concave.1.closure_interior_eq_closure_of_nonempty_interior hf.full] at hs
  exact hf.uniform_of_const fun x hx => (hf.le_mode x).antisymm (hs (subset_closure hx))

theorem mean_pos (hf : Law f) (hnu : ¬ UniformLaw f) : 0 < meanV f :=
  hf.mean_nonneg.lt_of_ne fun h => hnu (hf.uniform_of_mean_zero h.symm)

end Law

end SharpSlicing

end
