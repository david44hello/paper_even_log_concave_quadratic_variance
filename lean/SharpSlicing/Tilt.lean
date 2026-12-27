-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.CovariancePositive
public import SharpSlicing.TiltDerivative
public import SharpSlicing.Growth
public import SharpSlicing.Perturbation

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ} {f : Density n}

theorem Law.posDef (hf : Law f) : (cov f).PosDef :=
  covariance_positive hf hf.zero_interior hf.int_coord_pair

namespace Tilt

def PolynomialGrowth (f : Density n) (Y : Vec n → ℝ) : Prop :=
  Measurable Y ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ x, 0 < f x → |Y x| ≤ C*(1+potential f x)^k

variable {Y Z : Vec n → ℝ}

theorem pg_one (f : Density n) : PolynomialGrowth f (fun _ => 1) :=
  ⟨measurable_const,1,zero_le_one,0,fun x _ => by simp⟩

theorem pg_log (hf : Law f) : PolynomialGrowth f (fun x => Real.log (f x)) := by
  refine ⟨hf.upper.measurable.log, |Real.log (f 0)| + 1, by positivity, 1, ?_⟩
  intro x hx
  have hv := hf.potential_nonneg hx
  dsimp only
  rw [pow_one]
  have he : Real.log (f x) = Real.log (f 0) - potential f x := by unfold potential; ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg hv]
  nlinarith [mul_nonneg (abs_nonneg (Real.log (f 0))) hv]

theorem pg_coord (hf : Law f) (i j : Fin n) : PolynomialGrowth f (fun x => x i*x j) := by
  obtain ⟨R,hR0,hR⟩ := hf.norm_control
  refine ⟨by fun_prop, R^2, by positivity, 2, ?_⟩
  intro x hx
  rw [abs_mul, ← mul_pow, sq]
  exact mul_le_mul ((norm_le_pi_norm x i).trans (hR x hx))
    ((norm_le_pi_norm x j).trans (hR x hx)) (abs_nonneg _) ((norm_nonneg _).trans (hR x hx))

theorem PolynomialGrowth.mul (h : PolynomialGrowth f Y) (h' : PolynomialGrowth f Z) :
    PolynomialGrowth f (fun x => Y x * Z x) := by
  obtain ⟨hym,C,hC,k,hY⟩ := h
  obtain ⟨hzm,D,hD,l,hZ⟩ := h'
  refine ⟨hym.mul hzm,C*D,mul_nonneg hC hD,k+l,?_⟩
  intro x hx
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hY x hx) (hZ x hx) (abs_nonneg _) ((abs_nonneg _).trans (hY x hx))

theorem PolynomialGrowth.abs (h : PolynomialGrowth f Y) :
    PolynomialGrowth f (fun x => |Y x|) := by
  obtain ⟨hym,C,hC,k,hY⟩ := h
  exact ⟨hym.abs,C,hC,k,fun x hx => by rw [abs_abs]; exact hY x hx⟩

theorem PolynomialGrowth.int (h : PolynomialGrowth f Y) (hf : Law f) :
    Integrable (fun x => Y x * f x) := by
  obtain ⟨hm,C,_,k,hc⟩ := h
  exact hf.int_polynomial hm C k hc

theorem power_potential (hf : Law f) {r : ℝ} (hr : 0 < r) {x : Vec n} (hx : 0 < f x) :
    potential (powerLaw f r) x = r * potential f x := by
  have h := (law_power hf hr).1.ne'
  simp only [potential,powerLaw, Real.log_div (Real.rpow_pos_of_pos hx _).ne' h,
    Real.log_div (Real.rpow_pos_of_pos hf.pos_zero _).ne' h,
    Real.log_rpow hx,Real.log_rpow hf.pos_zero]
  ring

theorem PolynomialGrowth.power (h : PolynomialGrowth f Y) (hf : Law f) {r : ℝ} (hr : 0 < r) :
    PolynomialGrowth (powerLaw f r) Y := by
  obtain ⟨hm,C,hC,k,hY⟩ := h
  refine ⟨hm,C*(1+r⁻¹)^k,by positivity,k,?_⟩
  intro x hx
  have hfx : 0 < f x := by
    rcases (hf.nonneg x).eq_or_lt with he|hpos
    · simp [powerLaw,← he,Real.zero_rpow hr.ne'] at hx
    · exact hpos
  have hv := hf.potential_nonneg hfx
  rw [power_potential hf hr hfx, mul_assoc, ← mul_pow]
  apply (hY x hfx).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply pow_le_pow_left₀ (by positivity)
  have he : r⁻¹*(r*potential f x) = potential f x := inv_mul_cancel_left₀ hr.ne' _
  nlinarith [inv_pos.mpr hr]

theorem PolynomialGrowth.int_power (h : PolynomialGrowth f Y) (hf : Law f)
    {r : ℝ} (hr : 0 < r) : Integrable (fun x => Y x * f x ^ r) := by
  have hh := (law_power hf hr)
  have hint := ((h.power hf hr).int hh.2).mul_const (∫ x, f x ^ r)
  refine hint.congr (ae_of_all _ fun x => ?_)
  simp only [powerLaw, mul_assoc, div_mul_cancel₀ _ hh.1.ne']

theorem raw_derivative (hf : Law f) (h : PolynomialGrowth f Y) :
    HasDerivAt (fun t : ℝ => ∫ x, Y x * f x ^ t)
      (avg f (fun x => Y x * Real.log (f x))) 1 := by
  apply tilt_derivative hf Y h.1 (h.int hf)
  have hg := h.abs.mul (pg_log hf).abs
  simp_rw [mul_add]
  exact (hg.int_power hf (by norm_num : (0:ℝ)<1/2)).add
    (hg.int_power hf (by norm_num : (0:ℝ)<2))

end Tilt

end SharpSlicing

end
