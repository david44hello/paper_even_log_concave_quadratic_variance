-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.LogMoments
public import SharpSlicing.IntervalShape
public import SharpSlicing.Marginal

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ} {f : Density n} {s : ℝ}

theorem interval_nonneg (hf : Law f) (s : ℝ) (z : Vec (n+1)) :
    0 ≤ intervalLaw f s z := by
  have hm := hf.mean_width_ge_one s
  dsimp only [intervalLaw]
  split_ifs
  · exact div_nonneg (hf.nonneg _) (by linarith)
  · exact le_rfl

theorem interval_section (f : Density n) (s : ℝ) (x : Vec n) :
    Integrable (fun y : ℝ => intervalLaw f s (Fin.snoc x y)) := by
  let r := 1 - s * centered f x
  let c := f x / (2 * avg f (width f s))
  have hh : IntegrableOn (fun _ : ℝ => c) (Icc (-r) r) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine (hh.integrable_indicator measurableSet_Icc).congr (ae_of_all _ fun y => ?_)
  have hh' : y ∈ Icc (-r) r ↔ |y| + s * centered f x ≤ 1 := by
    rw [mem_Icc, ← abs_le, le_sub_iff_add_le]
  simp only [Set.indicator_apply, hh', intervalLaw, Fin.snoc_castSucc, Fin.snoc_last, c]

theorem interval_mass (hf : Law f) (hs : 0 < s) : (∫ z, intervalLaw f s z) = 1 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  let G := fun p : ℝ × Vec n => intervalLaw f s (e.symm p)
  have hG (p : ℝ × Vec n) : G p = intervalLaw f s (Fin.snoc p.2 p.1) := by
    simp [G,e,MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hm := lt_of_lt_of_le zero_lt_one (hf.mean_width_ge_one s)
  have hmeas : Measurable G :=
    (interval_shape hf s hs hm).1.measurable.comp e.symm.measurable
  have hprod : Integrable G (volume.prod volume) := by
    apply (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro x
      simp_rw [hG]
      exact interval_section f s x
    · have hn (p : ℝ × Vec n) : ‖G p‖ = G p := Real.norm_of_nonneg (interval_nonneg hf _ _)
      simp_rw [hn,hG,marginal_formula]
      simpa only [mul_comm] using (hf.int_width s).div_const (avg f (width f s))
  rw [← he.symm.integral_comp' (intervalLaw f s)]
  change (∫ p, G p ∂(volume.prod volume)) = 1
  rw [integral_prod_symm _ hprod]
  simp_rw [hG,marginal_formula,integral_div]
  convert div_self hm.ne' using 2
  unfold avg
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

theorem interval_law (hf : Law f) (hs : 0 < s) : Law (intervalLaw f s) := by
  obtain ⟨hu,hc⟩ := interval_shape hf s hs (zero_lt_one.trans_le (hf.mean_width_ge_one s))
  refine ⟨interval_nonneg hf s,hu,?_,hc,interval_mass hf hs⟩
  intro z
  have h : (fun i : Fin n => (-z) i.castSucc) = -(fun i : Fin n => z i.castSucc) := rfl
  simp only [intervalLaw, h, centered, hf.even]
  simp only [Pi.neg_apply, abs_neg]
  rfl

end SharpSlicing

end
