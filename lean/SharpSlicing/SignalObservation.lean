-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SignalPeak
public import SharpSlicing.SignalPrekopa

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

open Set

variable {n : ℕ} {f : Density n}

/-- Joint density of (A,X), used only for the log-concavity argument. -/
def observationJoint (f : Density n) (z : ℝ × Vec n) : ℝ :=
  gammaDensity 11 (z.1 - potential f z.2) * f z.2

theorem observationJoint_nonneg (hf : Law f) (z : ℝ × Vec n) :
    0 ≤ observationJoint f z := mul_nonneg (gamma_nonneg _ _) (hf.nonneg _)

theorem observationJoint_pos (hf : Law f) (z : ℝ × Vec n) :
    0 < observationJoint f z ↔ 0 < f z.2 ∧ 0 < z.1 - potential f z.2 := by
  constructor
  · intro h
    have hpos := pos_of_mul_pos_left h (hf.nonneg _)
    refine ⟨pos_of_mul_pos_right h (gamma_nonneg _ _), ?_⟩
    by_contra! hle
    rcases hle.eq_or_lt with he | he
    · simp [gamma_formula, he] at hpos
    · simp [gamma_formula, not_le.mpr he] at hpos
  · rintro ⟨hx, hr⟩
    exact mul_pos (gammaPDFReal_pos (by positivity) zero_lt_one hr) hx

theorem observationJoint_log (z : ℝ × Vec n)
    (hx : 0 < f z.2) (hr : 0 < z.1 - potential f z.2) :
    Real.log (observationJoint f z) = Real.log (f 0) - Real.log (Nat.factorial 11) -
      z.1 + 11 * Real.log (z.1 - potential f z.2) := by
  rw [observationJoint, gamma_formula, ite_eq_left hr.le,
    Real.log_mul (by positivity) hx.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_div (pow_pos hr _).ne' (by positivity), Real.log_pow, Real.log_exp]
  unfold potential
  push_cast
  ring

theorem observationJoint_shape (hf : Law f) : LogShape (observationJoint f) := by
  rw [logShape_iff]
  intro x y hx hy a b ha hb hab
  obtain ⟨hfx, hrx⟩ := (observationJoint_pos hf x).mp hx
  obtain ⟨hfy, hry⟩ := (observationJoint_pos hf y).mp hy
  let z := a • x + b • y
  have hz : 0 < f z.2 := hf.concave.1 hfx hfy ha hb hab
  have hlog := hf.concave.2 hfx hfy ha hb hab
  change a * Real.log (f x.2) + b * Real.log (f y.2) ≤ Real.log (f z.2) at hlog
  have hz₁ : z.1 = a * x.1 + b * y.1 := rfl
  have hconst (u : ℝ) : a*u + b*u = u := by rw [← add_mul, hab, one_mul]
  have hle : a * (x.1 - potential f x.2) + b * (y.1 - potential f y.2) ≤
      z.1 - potential f z.2 := by
    unfold potential
    linarith only [hlog, hz₁, hconst (Real.log (f 0))]
  have hmix : 0 < a * (x.1 - potential f x.2) + b * (y.1 - potential f y.2) :=
    convex_Ioi (0:ℝ) hrx hry ha hb hab
  have hrz := hmix.trans_le hle
  refine ⟨(observationJoint_pos hf z).mpr ⟨hz,hrz⟩, ?_⟩
  rw [observationJoint_log x hfx hrx, observationJoint_log y hfy hry,
    observationJoint_log z hz hrz]
  have hl := strictConcaveOn_log_Ioi.concaveOn.2
    (show x.1 - potential f x.2 ∈ Ioi (0:ℝ) from hrx)
    (show y.1 - potential f y.2 ∈ Ioi (0:ℝ) from hry) ha hb hab
  simp only [smul_eq_mul] at hl
  linarith only [hl.trans (Real.log_le_log hmix hle), hz₁,
    hconst (Real.log (f 0) - Real.log (Nat.factorial 11))]

theorem observationJoint_bound (hf : Law f) (a : ℝ) :
    BoxBound (fun x => observationJoint f (a,x)) := by
  obtain ⟨R,hR⟩ := (hf.sublevel_body (show 0 < max a 1 from
    lt_max_of_lt_right zero_lt_one)).compact.isBounded.exists_norm_le
  refine ⟨R, f 0, hf.nonneg _, fun x => ⟨?_, ?_⟩⟩
  · exact (mul_le_of_le_one_left (hf.nonneg x) (gamma_le_one _ _)).trans (hf.le_mode x)
  · intro hx i
    obtain ⟨hfx,hr⟩ := (observationJoint_pos hf (a,x)).mp hx
    exact (norm_le_pi_norm x i).trans
      (hR x ⟨hfx, (sub_pos.mp hr).le.trans (le_max_left a 1)⟩)

theorem observation_logConcave (hf : Law f) : ObservationLogConcave f := by
  have hm (a : ℝ) : Measurable (fun x => observationJoint f (a,x)) := by
    have hV : Measurable (potential f) := measurable_const.sub hf.upper.measurable.log
    exact ((gamma_meas _).comp (measurable_const.sub hV)).mul hf.upper.measurable
  have h := logShape_integral_vec _ (observationJoint_nonneg hf) hm
    (observationJoint_bound hf) (observationJoint_shape hf)
  simpa only [ObservationLogConcave, LogShape, observation, avg, one_mul,
    observationJoint] using h

/-- The entropy estimate holds at every variance, with an absolute constant. -/
theorem information_entropy_lower (hf : Law f) :
    Real.log (varV f + 12) / 2 - entropyConstant ≤ information f 11 1 :=
  information_entropy_lower_of_logConcave hf (observation_logConcave hf)

end SharpSlicing.Signal

end
