-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationEndGamma
public import SharpSlicing.SignalLaw
public import SharpSlicing.Growth
public import SharpSlicing.SmallGainCentered

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.ExponentialScale

open ObservationEnd

/-- The normalization constant of the full-space exponential in the pi norm. -/
def Z (n : ℕ) : ℝ := 2^n * n.factorial

def density (n : ℕ) : Density n := fun x => Real.exp (-‖x‖) / Z n

theorem Z_pos (n : ℕ) : 0 < Z n := by
  unfold Z
  positivity

theorem density_pos {n : ℕ} (x : Vec n) : 0 < density n x :=
  div_pos (Real.exp_pos _) (Z_pos n)

theorem log_density {n : ℕ} (x : Vec n) :
    Real.log (density n x) = -‖x‖ - Real.log (Z n) := by
  rw [density, Real.log_div (Real.exp_pos _).ne' (Z_pos _).ne', Real.log_exp]

theorem potential_eq {n : ℕ} (x : Vec n) : potential (density n) x = ‖x‖ := by
  rw [potential, log_density, log_density, norm_zero]
  ring

/-- Radial integration against the normalized density, with gamma shape k + 1. -/
theorem avg_radial (k : ℕ) (g : ℝ → ℝ) :
    avg (density (k+1)) (fun x => g ‖x‖) = ∫ r, g r * gammaDensity k r := by
  have hs : (∫ r in Ioi (0 : ℝ), g r * gammaDensity k r) =
      ∫ r, g r * gammaDensity k r := by
    rw [← integral_Ici_eq_integral_Ioi]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    rw [gamma_zero k (lt_of_not_ge hr), mul_zero]
  rw [← hs]
  refine (integral_fun_norm_addHaar (volume : Measure (Vec (k+1)))
    (fun r => g r * (Real.exp (-r) / Z (k+1)))).trans ?_
  simp only [Vec, Module.finrank_pi, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul,
    smul_eq_mul, Measure.real, Real.volume_pi_ball _ zero_lt_one, mul_one,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2^(k+1))]
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [gamma_eq k (mem_Ioi.mp hr).le, Z, Nat.factorial_succ, Nat.cast_mul]
  field_simp

theorem density_mass (n : ℕ) : (∫ x, density n x) = 1 := by
  cases n with
  | zero =>
    have h : density 0 = (box 0 1).indicator (fun _ => 1) := by
      funext x
      have hx : x ∈ box 0 1 := fun i => Fin.elim0 i
      rw [indicator_of_mem hx, Subsingleton.elim x 0]
      simp [density, Z]
    rw [h, box_mass, pow_zero, one_mul]
  | succ k =>
    simpa only [avg, one_mul] using (avg_radial k (fun _ => 1)).trans (by
      simp only [one_mul, gamma_mass])

theorem normalization (n : ℕ) :
    (∫ x : Vec n, Real.exp (-‖x‖)) = 2^n * (n.factorial : ℝ) := by
  have h := density_mass n
  unfold density at h
  rw [integral_div, div_eq_iff (Z_pos n).ne', one_mul] at h
  exact h

theorem law (n : ℕ) : Law (density n) where
  nonneg x := (density_pos x).le
  upper := (show Continuous (density n) by unfold density; fun_prop).upperSemicontinuous
  even x := by simp only [density, norm_neg]
  concave := by
    have hs : {x | 0 < density n x} = univ := eq_univ_of_forall density_pos
    rw [hs]
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [log_density, smul_eq_mul]
    have h := norm_add_le (a • x) (b • y)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h
    linarith [congrArg (fun t => t * Real.log (Z n)) hab]
  mass := density_mass n

/-- In positive dimension the potential has the gamma law of shape n and rate one. -/
theorem potential_gamma {n : ℕ} (hn : 1 ≤ n) :
    Signal.input (density n) = ProbabilityTheory.gammaMeasure n 1 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [Nat.cast_succ]
    change Signal.input (density (k+1)) = Signal.weighted volume (gammaDensity k)
    have := Signal.prob_input (law (k+1))
    have := Signal.prob_weighted (gamma_meas k) (gamma_nonneg k) (gamma_mass k)
    ext s hs
    have hi := Signal.integral_input (law (k+1))
      (g := s.indicator (1 : ℝ → ℝ)) (measurable_one.indicator hs)
    simp_rw [potential_eq] at hi
    rw [avg_radial, ← Signal.integral_weighted (gamma_meas k) (gamma_nonneg k),
      integral_indicator_one hs, integral_indicator_one hs] at hi
    have he := congrArg ENNReal.ofReal hi
    rw [ofReal_measureReal (measure_ne_top _ _), ofReal_measureReal (measure_ne_top _ _)] at he
    exact he

private theorem gamma_first (k : ℕ) :
    (∫ r, r * gammaDensity k r) = (k : ℝ) + 1 := by
  simp_rw [gamma_succ k, integral_const_mul, gamma_mass, mul_one]

theorem meanV_eq (n : ℕ) : meanV (density n) = n := by
  cases n with
  | zero =>
    have h (x : Vec 0) : potential (density 0) x = 0 := by
      rw [potential_eq, Subsingleton.elim x 0, norm_zero]
    simp [meanV, avg, h]
  | succ k =>
    rw [meanV, funext (@potential_eq (k+1)), Nat.cast_succ]
    exact (avg_radial k (fun r => r)).trans (gamma_first k)

theorem second_potential (n : ℕ) :
    avg (density n) (fun x => potential (density n) x ^ 2) = n * ((n : ℝ) + 1) := by
  cases n with
  | zero =>
    have h (x : Vec 0) : potential (density 0) x = 0 := by
      rw [potential_eq, Subsingleton.elim x 0, norm_zero]
    simp [avg, h]
  | succ k =>
    simp only [potential_eq, Nat.cast_succ]
    refine (avg_radial k (fun r => r^2)).trans ?_
    have h (r : ℝ) : r ^ 2 * gammaDensity k r =
        ((k : ℝ) + 1) * (r * gammaDensity (k+1) r) := by
      rw [sq, mul_assoc, gamma_succ k, mul_left_comm]
    simp_rw [h, integral_const_mul, gamma_first, Nat.cast_succ]

theorem varV_eq (n : ℕ) : varV (density n) = n := by
  rw [SmallGain.variance_eq (law n), second_potential, meanV_eq]
  ring

theorem entropy_eq (n : ℕ) : entropy (density n) = Real.log (Z n) + n := by
  have h := (law n).mean_entropy
  rw [meanV_eq, log_density, norm_zero] at h
  linarith

end SharpSlicing.ExponentialScale

end
