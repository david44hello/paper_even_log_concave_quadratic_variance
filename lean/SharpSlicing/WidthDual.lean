-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Path
public import SharpSlicing.Change
public import SharpSlicing.Tilt

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Matrix MatrixOrder

namespace SharpSlicing.WidthDual

/- Section 9. The observable called g in the paper is mid w here.
The density g and width w can be specialized to Observation.cond and Observation.normWidth.
MixedDual is the hypothesis (8.2). Theorem hTest supplies the last input of
Observation.bracket_bound. -/

open Observation
open ProbabilityTheory hiding moment
open Variance (avg_measure)

variable {n k : ℕ} {g : Density n} {w : Vec n → ℝ}

/-- Hypotheses on a normalized width under the conditional law. -/
structure WidthLaw (g : Density n) (w : Vec n → ℝ) : Prop where
  law : Law g
  mean : avg g w = 1
  pos : ∀ᵐ x ∂densityMeasure g, 0 < w x
  square : MemLp w 2 (densityMeasure g)
  reciprocal : MemLp (fun x => (w x)⁻¹) 2 (densityMeasure g)

def u (w : Vec n → ℝ) (x : Vec n) := w x - 1
def y (w : Vec n → ℝ) (x : Vec n) := 1 - (w x)⁻¹
def H (w : Vec n → ℝ) := u w - y w
def mid (w : Vec n → ℝ) := u w - (1/2 : ℝ) • H w

theorem mid_eq (w : Vec n → ℝ) : mid w = (1/2 : ℝ) • (u w + y w) := by
  funext x
  simp only [mid, H, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The admissible scalar functions in (8.2). -/
def IsTest (F : ℝ → ℝ) : Prop :=
  ∃ c a b : ℝ, ∀ r : ℝ, F r = c + a*r + b*r⁻¹

def energy (g : Density n) (w : Vec n → ℝ) (F : ℝ → ℝ) :=
  avg g (fun x => (w x * deriv F (w x))^2)

/-- Equation (8.2), keeping the observable and the scalar test independent. -/
def MixedDual (g : Density n) (w : Vec n → ℝ) (k : ℕ) : Prop :=
  ∀ φ : Vec n → ℝ, MemLp φ 2 (densityMeasure g) →
  ∀ F : ℝ → ℝ, IsTest F →
    pairing g φ φ / (549/100) ≤ var g φ -
      k * (2 * covariance φ (F ∘ w) (densityMeasure g) - energy g w F)

def test (a b r : ℝ) := a * (r - 1) - b * ((r - 1) - (1 - r⁻¹))

theorem isTest_test (a b : ℝ) : IsTest (test a b) := by
  refine ⟨2*b-a, a-b, -b, fun r => ?_⟩
  unfold test
  ring

theorem weighted_deriv_test (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    r * deriv (test a b) r = a*r - b*((r-1) + (1-r⁻¹)) := by
  have hu := (hasDerivAt_id' r).sub_const 1
  have hy := (hasDerivAt_inv hr.ne').const_sub 1
  have hd : HasDerivAt (test a b) _ r :=
    (hu.const_mul a).sub ((hu.sub hy).const_mul b)
  rw [hd.deriv]
  field_simp
  ring

theorem prob (hg : Law g) : IsProbabilityMeasure (densityMeasure g) := by
  constructor
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg.int (ae_of_all _ hg.nonneg), hg.mass,
    ENNReal.ofReal_one]

theorem WidthLaw.u_mem (h : WidthLaw g w) : MemLp (u w) 2 (densityMeasure g) := by
  let _ := prob h.law
  exact h.square.sub (memLp_const 1)

theorem WidthLaw.y_mem (h : WidthLaw g w) : MemLp (y w) 2 (densityMeasure g) := by
  let _ := prob h.law
  exact (memLp_const 1).sub h.reciprocal

theorem WidthLaw.H_mem (h : WidthLaw g w) : MemLp (H w) 2 (densityMeasure g) :=
  h.u_mem.sub h.y_mem

theorem WidthLaw.mid_mem (h : WidthLaw g w) : MemLp (mid w) 2 (densityMeasure g) :=
  h.u_mem.sub (h.H_mem.const_mul (1/2))

/-- Both integrability conditions for the scalar part of (8.2) follow from the two
second moments in WidthLaw, including for the reciprocal test. -/
theorem IsTest.mem (h : WidthLaw g w) {F : ℝ → ℝ} (hF : IsTest F) :
    MemLp (F ∘ w) 2 (densityMeasure g) ∧
    MemLp (fun x => w x * deriv F (w x)) 2 (densityMeasure g) := by
  let _ := prob h.law
  obtain ⟨c,a,b,he⟩ := hF
  rw [show F = fun r => c + a*r + b*r⁻¹ from funext he]
  refine ⟨((memLp_const c).add (h.square.const_mul a)).add (h.reciprocal.const_mul b), ?_⟩
  apply ((h.square.const_mul a).sub (h.reciprocal.const_mul b)).ae_eq
  filter_upwards [h.pos] with x hx
  have hd := (((hasDerivAt_id' (w x)).const_mul a).const_add c).fun_add
    ((hasDerivAt_inv hx.ne').const_mul b)
  simp only [Pi.sub_apply]
  rw [hd.deriv]
  field_simp
  ring

section ScalarMoments

theorem covariance_self (hg : Law g) (φ : Vec n → ℝ) :
    covariance φ φ (densityMeasure g) = var g φ := by
  rw [var, avg_measure hg, avg_measure hg, covariance]
  simp only [sq]

theorem second_moment (hg : Law g) {φ : Vec n → ℝ} (hφ : MemLp φ 2 (densityMeasure g)) :
    avg g (fun x => φ x ^ 2) = var g φ + (avg g φ)^2 := by
  let _ := prob hg
  rw [← covariance_self hg, covariance_eq_sub hφ hφ, avg_measure hg, avg_measure hg]
  simp only [sq, Pi.mul_def]
  ring

theorem avg_u (h : WidthLaw g w) : avg g (u w) = 0 := by
  let _ := prob h.law
  have hm := h.mean
  rw [avg_measure h.law] at hm
  unfold u
  rw [avg_measure h.law, integral_sub (h.square.integrable (by norm_num))
    (integrable_const 1), hm, integral_const, probReal_univ, one_smul, sub_self]

theorem cov_u_u (h : WidthLaw g w) :
    covariance (u w) (u w) (densityMeasure g) = dValue g w := by
  rw [covariance_self h.law, var, avg_u h]
  simp only [sub_zero]
  rfl

theorem cov_u_y (h : WidthLaw g w) :
    covariance (u w) (y w) (densityMeasure g) = zValue g w := by
  let _ := prob h.law
  have hu := avg_u h
  rw [avg_measure h.law] at hu
  rw [covariance_eq_sub h.u_mem h.y_mem, hu, zero_mul, sub_zero, zValue, avg_measure h.law]
  apply integral_congr_ae
  filter_upwards [h.pos] with x hx
  simp only [Pi.mul_apply, u, y]
  field_simp

theorem cov_u_H (h : WidthLaw g w) :
    covariance (u w) (H w) (densityMeasure g) = dValue g w - zValue g w := by
  let _ := prob h.law
  rw [H, covariance_sub_right h.u_mem h.u_mem h.y_mem, cov_u_u h, cov_u_y h]

theorem cov_mid_u (h : WidthLaw g w) :
    covariance (mid w) (u w) (densityMeasure g) = (zValue g w + dValue g w)/2 := by
  let _ := prob h.law
  rw [mid, covariance_sub_left h.u_mem (h.H_mem.const_smul _) h.u_mem,
    covariance_smul_left, covariance_comm (H w), cov_u_H h, cov_u_u h]
  ring

theorem cov_mid_H (h : WidthLaw g w) :
    covariance (mid w) (H w) (densityMeasure g) =
      dValue g w - zValue g w - var g (H w)/2 := by
  let _ := prob h.law
  rw [mid, covariance_sub_left h.u_mem (h.H_mem.const_smul _) h.H_mem,
    covariance_smul_left, cov_u_H h, covariance_self h.law]
  ring

theorem var_mid (h : WidthLaw g w) :
    var g (mid w) = zValue g w + var g (H w)/4 := by
  let _ := prob h.law
  rw [← covariance_self h.law]
  change covariance (mid w) (u w - (1/2 : ℝ) • H w) (densityMeasure g) = _
  rw [covariance_sub_right h.mid_mem h.u_mem (h.H_mem.const_smul (1/2 : ℝ)),
    covariance_smul_right, cov_mid_u h, cov_mid_H h]
  ring

theorem cov_test (h : WidthLaw g w) (a b : ℝ) :
    covariance (mid w) (test a b ∘ w) (densityMeasure g) =
      a * ((zValue g w + dValue g w)/2) -
      b * (dValue g w - zValue g w - var g (H w)/2) := by
  let _ := prob h.law
  change covariance (mid w) (a • u w - b • H w) (densityMeasure g) = _
  rw [covariance_sub_right h.mid_mem (h.u_mem.const_smul a) (h.H_mem.const_smul b),
    covariance_smul_right, covariance_smul_right, cov_mid_u h, cov_mid_H h]

end ScalarMoments

section DerivativeEnergy

theorem width_sq (h : WidthLaw g w) :
    avg g (fun x => w x^2) = 1 + dValue g w := by
  have hd : dValue g w = avg g (fun x => (w x - 1)^2) := rfl
  rw [second_moment h.law h.square, var, h.mean, hd]
  ring

theorem width_mul_sum (h : WidthLaw g w) :
    avg g (fun x => w x * (u w x + y w x)) = dValue g w := by
  let _ := prob h.law
  have hs := width_sq h
  rw [avg_measure h.law] at hs
  rw [avg_measure h.law]
  calc
    _ = ∫ x, w x^2 - 1 ∂densityMeasure g := by
      apply integral_congr_ae
      filter_upwards [h.pos] with x hx
      simp only [u, y]
      field_simp
      ring
    _ = _ := by
      rw [integral_sub h.square.integrable_sq (integrable_const 1), hs, integral_const,
        probReal_univ, one_smul]
      ring

theorem sum_sq (h : WidthLaw g w) :
    avg g (fun x => (u w x + y w x)^2) =
      4*zValue g w + var g (H w) + zValue g w^2 := by
  let _ := prob h.law
  have hH : avg g (H w) = zValue g w := rfl
  have hs := second_moment h.law h.H_mem
  rw [hH, avg_measure h.law] at hs
  rw [avg_measure h.law] at hH ⊢
  calc
    _ = ∫ x, 4 * H w x + H w x^2 ∂densityMeasure g := by
      apply integral_congr_ae
      filter_upwards [h.pos] with x hx
      simp only [H, Pi.sub_apply, u, y]
      field_simp
      ring
    _ = _ := by
      rw [integral_add ((h.H_mem.integrable (by norm_num)).const_mul 4)
        h.H_mem.integrable_sq, integral_const_mul, hH, hs]
      ring

theorem energy_test (h : WidthLaw g w) (a b : ℝ) :
    energy g w (test a b) =
      a^2 * (1 + dValue g w) - 2*a*b * dValue g w +
      b^2 * (4*zValue g w + var g (H w) + zValue g w^2) := by
  have hv : MemLp (fun x => u w x + y w x) 2 (densityMeasure g) := h.u_mem.add h.y_mem
  rw [energy, ← width_sq h, ← sum_sq h, ← width_mul_sum h]
  simp only [avg_measure h.law]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  erw [← integral_sub (h.square.integrable_sq.const_mul _) ((h.square.integrable_mul hv).const_mul _),
    ← integral_add ((h.square.integrable_sq.const_mul _).sub
      ((h.square.integrable_mul hv).const_mul _)) (hv.integrable_sq.const_mul _)]
  apply integral_congr_ae
  filter_upwards [h.pos] with x hx
  rw [weighted_deriv_test a b hx]
  simp only [Pi.sub_apply, Pi.mul_apply, u, y]
  ring

end DerivativeEnergy

section Polarization

private theorem coord_mem (hg : Law g) (i j : Fin n) :
    MemLp (fun x : Vec n => x i * x j) 2 (densityMeasure g) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  rw [densityMeasure, integrable_withDensity_iff_integrable_smul'
    hg.upper.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hg.nonneg _), smul_eq_mul, mul_comm (g _) _]
  obtain ⟨R,_,hR⟩ := hg.norm_control
  refine hg.int_polynomial (Y := fun x => (x i * x j)^2) (by fun_prop) (R^4) 4 ?_
  intro x hx
  rw [abs_pow, abs_mul, ← mul_pow, show 4 = 2 * 2 from rfl, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [sq]
  exact mul_le_mul ((norm_le_pi_norm x i).trans (hR x hx))
    ((norm_le_pi_norm x j).trans (hR x hx)) (abs_nonneg _) ((norm_nonneg _).trans (hR x hx))

theorem moment_entry (hg : Law g) {φ : Vec n → ℝ} (hφ : MemLp φ 2 (densityMeasure g))
    (i j : Fin n) :
    moment g φ i j = covariance (fun x => x i * x j) φ (densityMeasure g) := by
  let _ := prob hg
  have hp := coord_mem hg i j
  have hi : Integrable (fun x => x i * x j * φ x) (densityMeasure g) :=
    hp.integrable_mul hφ
  simp only [moment, Matrix.of_apply, avg_measure hg, covariance_eq_sub hp hφ,
    Pi.mul_apply, mul_sub]
  rw [integral_sub hi ((hp.integrable (by norm_num)).mul_const _), integral_mul_const]

theorem moment_sub (hg : Law g) {φ ψ : Vec n → ℝ} (hφ : MemLp φ 2 (densityMeasure g))
    (hψ : MemLp ψ 2 (densityMeasure g)) :
    moment g (φ - ψ) = moment g φ - moment g ψ := by
  let _ := prob hg
  ext i j
  rw [Matrix.sub_apply, moment_entry hg (hφ.sub hψ), moment_entry hg hφ, moment_entry hg hψ,
    covariance_sub_right (coord_mem hg i j) hφ hψ]

theorem moment_smul (hg : Law g) {φ : Vec n → ℝ} (hφ : MemLp φ 2 (densityMeasure g))
    (a : ℝ) :
    moment g (a • φ) = a • moment g φ := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, moment_entry hg (hφ.const_smul a), moment_entry hg hφ,
    covariance_smul_right]

theorem pairing_comm (g : Density n) (φ ψ : Vec n → ℝ) :
    pairing g φ ψ = pairing g ψ φ := by
  unfold pairing
  rw [Matrix.mul_assoc _ _ (moment g ψ), Matrix.trace_mul_comm, ← Matrix.mul_assoc]

theorem pairing_nonneg (hg : Law g) (φ : Vec n → ℝ) : 0 ≤ pairing g φ φ := by
  let S := CFC.sqrt (cov g)⁻¹
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp
    (show 0 ≤ S from CFC.sqrt_nonneg _)).isHermitian.eq
  have hSS : S*S = (cov g)⁻¹ := CFC.sqrt_mul_sqrt_self _ hg.posDef.inv.posSemidef.nonneg
  have hM : (moment g φ)ᴴ = moment g φ := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, moment, Matrix.of_apply]
    apply congrArg (avg g)
    funext x
    rw [mul_comm (x j) (x i)]
  have hp := (Matrix.posSemidef_conjTranspose_mul_self (S * moment g φ * S)).trace_nonneg
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS, hM] at hp
  unfold pairing
  rw [← hSS]
  simp only [← Matrix.mul_assoc] at hp ⊢
  rw [Matrix.trace_mul_comm _ S] at hp
  simpa only [← Matrix.mul_assoc] using hp

/-- The precise polarization remainder is the nonnegative squared norm of TH divided by 4. -/
theorem polarization (h : WidthLaw g w) :
    pairing g (mid w) (mid w) = pairValue g w + pairing g (H w) (H w)/4 := by
  have hmid : moment g (mid w) = moment g (u w) - (1/2 : ℝ) • moment g (H w) := by
    rw [mid, moment_sub h.law h.u_mem (h.H_mem.const_smul _), moment_smul h.law h.H_mem]
  have hH : moment g (H w) = moment g (u w) - moment g (y w) :=
    moment_sub h.law h.u_mem h.y_mem
  have hc := pairing_comm g (u w) (y w)
  change _ = pairing g (u w) (y w) + _
  simp only [pairing, hmid, hH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hc ⊢
  linarith only [hc]

theorem pairValue_le (h : WidthLaw g w) :
    pairValue g w ≤ pairing g (mid w) (mid w) := by
  rw [polarization h]
  exact le_add_of_nonneg_right (div_nonneg (pairing_nonneg h.law _) (by norm_num))

end Polarization

section TwoCoefficients

def alpha (z d : ℝ) := z * (1 + d/z) / (2 * (1 + d))

def beta (k : ℕ) (l : ℝ) := 11 / (k : ℝ) * l

theorem d_nonneg (hg : Law g) (w : Vec n → ℝ) : 0 ≤ dValue g w := by
  rw [dValue, Variance.avg_measure hg]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem scaled_gain {z d V : ℝ} (hk : 0 < k) (hz : 0 < z) (hd : 0 ≤ d) (l : ℝ) :
    let a := alpha z d
    let b := beta k l
    k / z * (2 * (a * ((z+d)/2) - b * (d-z-V/2)) -
      (a^2 * (1+d) - 2*a*b*d + b^2 * (4*z+V+z^2))) =
        Bracket.Jtest k z (d/z) (V/z) (1+d) d l := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hS : 0 < 1+d := by positivity
  dsimp only [alpha, beta, Bracket.Jtest]
  field_simp
  ring

/-- Exact equality before the scalar relaxation in Section 9. -/
theorem gain_eq_Jtest (h : WidthLaw g w) (hk : 0 < k) (hz : 0 < zValue g w) (l : ℝ) :
    let z := zValue g w
    let d := dValue g w
    let F := test (alpha z d) (beta k l)
    k / z * (2 * covariance (mid w) (F ∘ w) (densityMeasure g) - energy g w F) =
      Bracket.Jtest k z (d/z) (var g (H w)/z) (1+d) d l := by
  dsimp only
  rw [cov_test h, energy_test h]
  exact scaled_gain hk hz (d_nonneg h.law w) l

/-- The dual estimate gives the full Jtest bound for arbitrary real l. -/
theorem test_bound (h : WidthLaw g w) (hk : 0 < k) (hz : 0 < zValue g w)
    (hmix : MixedDual g w k) (l : ℝ) :
    let z := zValue g w
    let d := dValue g w
    let A := var g (H w) / z
    pairValue g w / z ≤ 549/100 * (1 + A/4 - Bracket.Jtest k z (d/z) A (1+d) d l) := by
  let F := test (alpha (zValue g w) (dValue g w)) (beta k l)
  have hm := hmix (mid w) h.mid_mem F (isTest_test _ _)
  have hp := (div_le_iff₀ (by norm_num : (0:ℝ) < 549/100)).mp hm
  dsimp only
  refine (div_le_div_of_nonneg_right ((pairValue_le h).trans hp) hz.le).trans_eq ?_
  rw [var_mid h, ← gain_eq_Jtest h hk hz l, mul_comm _ (549 / 100 : ℝ),
    mul_div_assoc, sub_div, add_div, div_self hz.ne']
  unfold F
  ring

/-- The final input of Observation.bracket_bound, with its original quantifiers. -/
theorem hTest (h : WidthLaw g w) (hk : 11 ≤ k) (hz : 0 < zValue g w)
    (hmix : MixedDual g w k) :
    ∀ l : ℝ, 0 ≤ l → l ≤ 1/6 →
      let z := zValue g w
      let d := dValue g w
      let A := var g (fun x => (w x-1) - (1-(w x)⁻¹)) / z
      pairValue g w / z ≤ 549/100 * (1 + A/4 -
        Bracket.Jtest k z (d/z) A (1+d) d l) :=
  fun l _ _ => test_bound h (by omega) hz hmix l

end TwoCoefficients

/-- The positive-z branch of the pointwise comparison with just the scalar estimates
and (8.2) left as inputs. -/
theorem bracket_bound_of_mixedDual (h : WidthLaw g w) (hk : 11 ≤ k)
    (hz : 0 < zValue g w)
    (hkz : k * zValue g w ≤ 1)
    (hkd : ((k:ℝ)+1)*dValue g w ≤ 1)
    (hcs : (dValue g w-zValue g w)^2 ≤ var g (H w) * dValue g w)
    (hvar : k * var g (H w) ≤ 4*zValue g w + var g (H w) + zValue g w ^ 2)
    (hc : dValue g w * (1 + dValue g w / zValue g w) ≤ cross g w)
    (hmix : MixedDual g w k) :
    zValue g w / 100 ≤ bracket g w k :=
  Observation.bracket_bound g w hk hz (d_nonneg h.law w) hkz hkd hcs hvar hc
    (hTest h hk hz hmix)

end SharpSlicing.WidthDual

end
