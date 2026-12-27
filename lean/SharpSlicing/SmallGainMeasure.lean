-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SmallGainShells

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.SmallGain

open scoped ENNReal

/-! Passing from volume comparison on shells to all nonnegative test functions.
The cumulative difference gives a positive Stieltjes measure, even if the original
level measures have an atom at zero or infinite total mass. -/

private theorem right_cont {μ : Measure ℝ} (h : ∀ x : ℝ, μ (Iic x) ≠ ⊤) (x : ℝ) :
    ContinuousWithinAt (fun y => μ.real (Iic y)) (Ici x) x := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have he : (⋂ y > x, Iic y) = Iic x := by
    ext z
    simp only [mem_iInter, mem_Iic]
    constructor
    · intro hz
      by_contra! hzx
      obtain ⟨y, hxy, hyz⟩ := exists_between hzx
      exact hyz.not_ge (hz y hxy)
    exact fun hz _ hy => hz.trans hy.le
  have ht := tendsto_measure_biInter_gt (μ := μ) (s := Iic)
    (fun y (_ : x < y) => nullMeasurableSet_Iic) (fun _ _ _ hle => Iic_subset_Iic.mpr hle)
    ⟨x+1, by linarith, h _⟩
  rw [he] at ht
  exact (ENNReal.tendsto_toReal (h x)).comp ht

private theorem real_increment {μ : Measure ℝ} (h : ∀ x : ℝ, μ (Iic x) ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) :
    μ.real (Iic b) - μ.real (Iic a) = μ.real (Ioc a b) := by
  have he : Iic b \ Iic a = Ioc a b := by ext; simp [and_comm]
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic (h b), he]

private theorem measure_le_of_intervals {μ ν : Measure ℝ}
    (hμ : ∀ x : ℝ, μ (Iic x) ≠ ⊤) (hν : ∀ x : ℝ, ν (Iic x) ≠ ⊤)
    (h : ∀ a b : ℝ, a < b → μ (Ioc a b) ≤ ν (Ioc a b)) : μ ≤ ν := by
  have hfin (a b : ℝ) : ν (Ioc a b) ≠ ⊤ := measure_ne_top_of_subset Ioc_subset_Iic_self (hν b)
  let F := fun x => ν.real (Iic x) - μ.real (Iic x)
  have hm : Monotone F := by
    intro a b hab
    rcases hab.eq_or_lt with he | hl
    · exact (congrArg F he).le
    have hh : μ.real (Ioc a b) ≤ ν.real (Ioc a b) :=
      ENNReal.toReal_mono (hfin a b) (h a b hl)
    rw [← real_increment hμ hl.le, ← real_increment hν hl.le] at hh
    unfold F
    linarith only [hh]
  let G : StieltjesFunction ℝ := ⟨F, hm, fun x => (right_cont hν x).sub (right_cont hμ x)⟩
  have he : ν = μ + G.measure := by
    refine ν.ext_of_Ioc' _ (fun _ _ _ => hfin _ _) ?_
    intro a b hab
    have hi : G b - G a = ν.real (Ioc a b) - μ.real (Ioc a b) := by
      rw [← real_increment hν hab.le, ← real_increment hμ hab.le]
      change F b - F a = _
      unfold F
      ring
    rw [add_apply, StieltjesFunction.measure_Ioc, hi,
      ENNReal.ofReal_sub _ measureReal_nonneg, measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (hfin a b), ENNReal.ofReal_toReal
        (measure_ne_top_of_subset Ioc_subset_Iic_self (hμ b)), add_tsub_cancel_of_le (h a b hab)]
  rw [he]
  exact Measure.le_add_right le_rfl

variable {n : ℕ} {f : Density n} {r : ℝ}

/-- Pushforward of Lebesgue measure restricted to the support, without density weight. -/
def levelMeasure (f : Density n) (r : ℝ) : Measure ℝ :=
  (volume.restrict {x | 0 < f x}).map (fun x => r * potential f x)

theorem measurable_scaled_potential (hf : Law f) (r : ℝ) :
    Measurable (fun x => r * potential f x) :=
  measurable_const.mul (measurable_const.sub hf.upper.measurable.log)

theorem levelMeasure_Iic (hf : Law f) (hr : 0 < r) (b : ℝ) :
    levelMeasure f r (Iic b) = volume (sublevel f (b / r)) := by
  rw [levelMeasure, Measure.map_apply (measurable_scaled_potential hf r) measurableSet_Iic,
    Measure.restrict_apply ((measurable_scaled_potential hf r) measurableSet_Iic)]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Iic, sublevel, mem_ofPred_eq, le_div_iff₀ hr]
  rw [mul_comm, and_comm]

theorem levelMeasure_Ioc (hf : Law f) (hr : 0 < r) (a b : ℝ) :
    levelMeasure f r (Ioc a b) = volume (sublevel f (b / r) \ sublevel f (a / r)) := by
  rw [levelMeasure, Measure.map_apply (measurable_scaled_potential hf r) measurableSet_Ioc,
    Measure.restrict_apply ((measurable_scaled_potential hf r) measurableSet_Ioc)]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Ioc, sublevel, mem_ofPred_eq, Set.mem_sdiff,
    le_div_iff₀ hr, mul_comm r, not_and, not_le]
  tauto

/-- Scaling the height by r costs at most the factor r⁻ⁿ in the level measure. -/
theorem levelMeasure_le (hn : 1 ≤ n) (hf : Law f) (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (r^n) • levelMeasure f r ≤ levelMeasure f 1 := by
  apply measure_le_of_intervals
  · intro b
    rw [smul_apply, smul_eq_mul, levelMeasure_Iic hf hr]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sublevel_compact hf _).measure_ne_top
  · intro b
    rw [levelMeasure_Iic hf zero_lt_one]
    exact (sublevel_compact hf _).measure_ne_top
  intro a b hab
  rw [smul_apply, smul_eq_mul, levelMeasure_Ioc hf hr, levelMeasure_Ioc hf zero_lt_one,
    div_one, div_one]
  simpa only [mul_div_cancel₀ _ hr.ne'] using
    shell_volume_le hn hf (div_lt_div_of_pos_right hab hr) hr hr1

end SharpSlicing.SmallGain

end
