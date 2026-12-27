-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Cube
public import SharpSlicing.LogDet
public import SharpSlicing.SmallGainCentered

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.CubeScale

/-!
# Exponential tilts of the cube

For the first example of Section 11, `tilted_cube` gives the four asymptotics.
Scaling subcubes and applying Fubini gives `integral_mul_norm` for homogeneous
integrands. For quadratic monomials this makes the covariance derivative
a scalar multiple of the covariance, so Jacobi's formula gives the gap derivative.
-/

variable {n : ℕ}

/-- Integral of a test function against the unnormalized cubical tilt. -/
def moment (g : Vec n → ℝ) (ε : ℝ) : ℝ :=
  ∫ x in cube n, g x * Real.exp (-ε * ‖x‖)

def Z (n : ℕ) (ε : ℝ) : ℝ := moment (n := n) (fun _ => 1) ε

/-- The density vanishes off the cube. On the cube its potential is `ε * ‖x‖`. -/
def density (n : ℕ) (ε : ℝ) : Density n :=
  (cube n).indicator (fun x => Real.exp (-ε * ‖x‖) / Z n ε)

theorem mem_cube {x : Vec n} : x ∈ cube n ↔ ‖x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Real.norm_eq_abs, abs_le]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem moment_zero (g : Vec n → ℝ) : moment g 0 = ∫ x in cube n, g x := by
  simp [moment]

theorem Z_eq (n : ℕ) (ε : ℝ) :
    Z n ε = ∫ x in cube n, Real.exp (-ε * ‖x‖) := by
  simp [Z, moment]

theorem Z_pos (n : ℕ) (ε : ℝ) : 0 < Z n ε := by
  have hi : IntegrableOn (fun x : Vec n => Real.exp (-ε * ‖x‖)) (cube n) :=
    (by fun_prop : Continuous (fun x : Vec n => Real.exp (-ε * ‖x‖))).integrableOn_Icc
  have hs : Function.support (fun x : Vec n => Real.exp (-ε * ‖x‖)) = univ := by
    ext x
    simp [Function.mem_support, Real.exp_ne_zero]
  rw [Z_eq, integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) hi,
    hs, Measure.restrict_apply_univ]
  exact Measure.measure_pos_of_nonempty_interior volume (cube_body n).full

theorem Z_zero (n : ℕ) : Z n 0 = volume.real (cube n) := by
  rw [Z, moment_zero, setIntegral_const, smul_eq_mul, mul_one]

theorem density_zero (n : ℕ) : density n 0 = uniform (cube n) := by
  simp [density, uniform, Z_zero, one_div]

theorem density_pos_iff (ε : ℝ) (x : Vec n) : 0 < density n ε x ↔ x ∈ cube n := by
  by_cases hx : x ∈ cube n
  · rw [density, indicator_of_mem hx, iff_true_intro hx, iff_true]
    exact div_pos (Real.exp_pos _) (Z_pos n ε)
  · simp [density, hx]

theorem log_density (ε : ℝ) {x : Vec n} (hx : x ∈ cube n) :
    Real.log (density n ε x) = -ε * ‖x‖ - Real.log (Z n ε) := by
  rw [density, indicator_of_mem hx, Real.log_div (Real.exp_ne_zero _) (Z_pos _ _).ne',
    Real.log_exp]

theorem potential_eq (ε : ℝ) {x : Vec n} (hx : x ∈ cube n) :
    potential (density n ε) x = ε * ‖x‖ := by
  rw [potential, log_density ε (mem_cube.mpr (by simp)), log_density ε hx, norm_zero]
  ring

theorem density_law (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : Law (density n ε) where
  nonneg x := by
    by_cases hx : x ∈ cube n
    · exact ((density_pos_iff ε x).mpr hx).le
    · simp [density, hx]
  upper := by
    intro x b hb
    by_cases hx : x ∈ cube n
    · have hp := (density_pos_iff ε x).mpr hx
      have hb' := hp.trans hb
      rw [density, indicator_of_mem hx] at hb
      have hc : Continuous (fun y : Vec n => Real.exp (-ε * ‖y‖) / Z n ε) := by fun_prop
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hb)] with y hy
      by_cases hy' : y ∈ cube n
      · simpa only [density, indicator_of_mem hy'] using hy
      · simpa only [density, indicator_of_notMem hy'] using hb'
    · filter_upwards [(cube_body n).compact.isClosed.isOpen_compl.mem_nhds
        (show x ∈ (cube n)ᶜ from hx)] with y hy
      simpa only [density, indicator_of_notMem hx, indicator_of_notMem (show y ∉ cube n from hy)]
        using hb
  even x := by
    have he := (cube_body n).symm x
    by_cases hx : x ∈ cube n
    · simp [density, hx, he.mp hx]
    · simp [density, hx, mt he.mpr hx]
  concave := by
    rw [show {x | 0 < density n ε x} = cube n from Set.ext (density_pos_iff ε)]
    refine ⟨(cube_body n).convex, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := norm_add_le (a • x) (b • y)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h
    simp only [smul_eq_mul, log_density ε hx, log_density ε hy,
      log_density ε ((cube_body n).convex hx hy ha hb hab)]
    linarith only [mul_le_mul_of_nonneg_left h hε, congrArg (· * Real.log (Z n ε)) hab]
  mass := by
    rw [density, integral_indicator (cube_body n).compact.measurableSet, integral_div,
      ← Z_eq, div_self (Z_pos n ε).ne']

theorem avg_eq (ε : ℝ) (g : Vec n → ℝ) :
    avg (density n ε) g = moment g ε / Z n ε := by
  rw [avg, density, moment, ← integral_div,
    ← integral_indicator (cube_body n).compact.measurableSet]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ cube n <;> simp [hx, mul_div_assoc]

theorem meanV_eq (n : ℕ) (ε : ℝ) :
    meanV (density n ε) = ε * (moment (n := n) (‖·‖) ε / Z n ε) := by
  rw [meanV, avg_eq, ← mul_div_assoc, moment, moment, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun (cube_body n).compact.measurableSet
  intro x hx
  simp only [potential_eq ε hx, mul_assoc]

theorem entropy_eq (n : ℕ) (ε : ℝ) :
    entropy (density n ε) = Real.log (Z n ε) + meanV (density n ε) := by
  have hw : IntegrableOn (fun x : Vec n => Real.exp (-ε * ‖x‖)) (cube n) :=
    (by fun_prop : Continuous (fun x : Vec n => Real.exp (-ε * ‖x‖))).integrableOn_Icc
  have hr : IntegrableOn (fun x : Vec n => ‖x‖ * Real.exp (-ε * ‖x‖)) (cube n) :=
    (by fun_prop : Continuous (fun x : Vec n => ‖x‖ * Real.exp (-ε * ‖x‖))).integrableOn_Icc
  have h : entropy (density n ε) = avg (density n ε) (fun x => -Real.log (density n ε x)) := by
    rw [entropy, avg, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [h, avg_eq, meanV_eq, moment, moment]
  have he : (∫ x in cube n, -Real.log (density n ε x) * Real.exp (-ε * ‖x‖)) =
      Real.log (Z n ε) * Z n ε + ε * ∫ x in cube n, ‖x‖ * Real.exp (-ε * ‖x‖) := by
    conv_rhs =>
      arg 1
      arg 2
      rw [Z_eq]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hw.const_mul _) (hr.const_mul _)]
    apply setIntegral_congr_fun (cube_body n).compact.measurableSet
    intro x hx
    simp only [log_density ε hx]
    ring
  rw [he, add_div, mul_div_cancel_right₀ _ (Z_pos _ _).ne', mul_div_assoc]

/-- Differentiation of a cubical integral at the uniform law. -/
theorem moment_hasDerivAt {g : Vec n → ℝ} (hg : Continuous g) :
    HasDerivAt (moment g) (-(∫ x in cube n, g x * ‖x‖)) 0 := by
  let F := fun (t : ℝ) (x : Vec n) => g x * Real.exp (-t * ‖x‖)
  let D := fun (t : ℝ) (x : Vec n) => -(g x * ‖x‖) * Real.exp (-t * ‖x‖)
  let B := fun x : Vec n => ‖g x‖ * ‖x‖ * Real.exp ‖x‖
  have hc (t : ℝ) : Continuous (F t) := by unfold F; fun_prop
  have hd (t : ℝ) : Continuous (D t) := by unfold D; fun_prop
  have hb : Continuous B := by unfold B; fun_prop
  have hs : Ioi (-1 : ℝ) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds (by norm_num)
  have hbound : ∀ᵐ x ∂volume.restrict (cube n),
      ∀ t ∈ Ioi (-1 : ℝ), ‖D t x‖ ≤ B x := by
    refine ae_of_all _ fun x t ht => ?_
    simp only [D, B, norm_mul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, norm_norm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_of_le_one_left (norm_nonneg _) (by linarith [show -1 < t from ht]))) (by positivity)
  have hdiff : ∀ᵐ x ∂volume.restrict (cube n), ∀ t ∈ Ioi (-1 : ℝ),
      HasDerivAt (F · x) (D t x) t := by
    refine ae_of_all _ fun x t _ => ?_
    convert (((hasDerivAt_id' t).neg.mul_const ‖x‖).exp.const_mul (g x)) using 1
    dsimp [D]
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) hs
    (Eventually.of_forall fun t => (hc t).aestronglyMeasurable) (hc 0).integrableOn_Icc
    (hd 0).aestronglyMeasurable hbound hb.integrableOn_Icc hdiff).2
  simp only [F, D, neg_zero, zero_mul, Real.exp_zero, mul_one, integral_neg] at h
  exact h

/-- The mass of a homogeneous integrand on a smaller concentric cube. -/
theorem subcube_integral {g : Vec n → ℝ} {k : ℕ}
    (hg : ∀ (t : ℝ), 0 < t → ∀ x, g (t • x) = t ^ k * g x)
    {t : ℝ} (ht : 0 < t) :
    (∫ x in {x : Vec n | ‖x‖ ≤ t}, g x) = t ^ (n+k) * ∫ x in cube n, g x := by
  let f := (cube n).indicator (fun x => g (t • x))
  have he : (fun x : Vec n => f (t⁻¹ • x)) = {x : Vec n | ‖x‖ ≤ t}.indicator g := by
    funext x
    have hm : t⁻¹ • x ∈ cube n ↔ ‖x‖ ≤ t := by
      rw [mem_cube, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le,
        inv_mul_le_iff₀ ht, mul_one]
    by_cases hx : ‖x‖ ≤ t
    · rw [show f (t⁻¹ • x) = g (t • t⁻¹ • x) from indicator_of_mem (hm.mpr hx) _,
        smul_inv_smul₀ ht.ne', indicator_of_mem (show x ∈ {x : Vec n | ‖x‖ ≤ t} from hx)]
    · simp [f, mt hm.mp hx, hx]
  have h := Measure.integral_comp_inv_smul_of_nonneg volume f ht.le
  rw [he, integral_indicator (measurableSet_le continuous_norm.measurable measurable_const)] at h
  rw [h, show (∫ x, f x) = ∫ x in cube n, g (t • x) from
    integral_indicator (cube_body n).compact.measurableSet]
  simp only [Vec, Module.finrank_pi, Fintype.card_fin, hg t ht, integral_const_mul,
    smul_eq_mul, pow_add, mul_assoc]

/-- Integrate the subcubes first in the radius, then in the point. -/
theorem layer_integral {g : Vec n → ℝ} (hc : Continuous g) :
    (∫ x in cube n, (1 - ‖x‖) * g x) =
      ∫ t in Ioc (0 : ℝ) 1, ∫ x in {x : Vec n | ‖x‖ ≤ t}, g x := by
  let F := fun (x : Vec n) (t : ℝ) => if ‖x‖ ≤ t then g x else 0
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (cube n)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    have hg : IntegrableOn g (cube n) := hc.integrableOn_Icc
    have hm : MeasurableSet {p : Vec n × ℝ | ‖p.1‖ ≤ p.2} :=
      measurableSet_le measurable_fst.norm measurable_snd
    have h := (hg.comp_fst (volume.restrict (Icc (0 : ℝ) 1))).indicator hm
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [indicator, mem_ofPred_eq, Function.uncurry, F]
  have hx (x : Vec n) (hx : x ∈ cube n) : (∫ t in Icc (0 : ℝ) 1, F x t) =
      (1 - ‖x‖) * g x := by
    have he : F x = (Ici ‖x‖).indicator (fun _ => g x) := by
      funext t
      simp only [indicator, mem_Ici, F]
    have hs : Icc (0 : ℝ) 1 ∩ Ici ‖x‖ = Icc ‖x‖ 1 := by
      ext t
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(norm_nonneg _).trans h.1, h.2⟩, h.1⟩⟩
    rw [he, setIntegral_indicator measurableSet_Ici, hs, setIntegral_const,
      Real.volume_real_Icc_of_le (mem_cube.mp hx), smul_eq_mul]
  have ht (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (∫ x in cube n, F x t) =
      ∫ x in {x : Vec n | ‖x‖ ≤ t}, g x := by
    have he : (fun x => F x t) = {x : Vec n | ‖x‖ ≤ t}.indicator g := by
      funext x
      simp only [indicator, mem_ofPred_eq, F]
    have hs : {x : Vec n | ‖x‖ ≤ t} ⊆ cube n := fun _ hx => mem_cube.mpr (le_trans hx ht.2)
    rw [he, setIntegral_indicator (measurableSet_le continuous_norm.measurable measurable_const),
      inter_eq_self_of_subset_right hs]
  rw [← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_congr_fun (cube_body n).compact.measurableSet hx).symm.trans
    ((integral_integral_swap hi).trans (setIntegral_congr_fun measurableSet_Icc ht))

/-- Multiplication by the sup norm changes the integral of a homogeneous
function of degree `k` by the factor `(n+k)/(n+k+1)`. -/
theorem integral_mul_norm {g : Vec n → ℝ} {k : ℕ} (hc : Continuous g)
    (hg : ∀ (t : ℝ), 0 < t → ∀ x, g (t • x) = t ^ k * g x) :
    (∫ x in cube n, g x * ‖x‖) =
      ((n : ℝ) + k) / (n + (k : ℝ) + 1) * ∫ x in cube n, g x := by
  have he : (∫ t in Ioc (0 : ℝ) 1, ∫ x in {x : Vec n | ‖x‖ ≤ t}, g x) =
      (∫ t in Ioc (0 : ℝ) 1, t ^ (n+k)) * ∫ x in cube n, g x := by
    rw [← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ ht => subcube_integral hg ht.1
  have h := (layer_integral hc).trans he
  have he' (x : Vec n) : (1 - ‖x‖) * g x = g x - g x * ‖x‖ := by ring
  simp_rw [he'] at h
  have hi : IntegrableOn g (cube n) := hc.integrableOn_Icc
  have hi' : IntegrableOn (fun x => g x * ‖x‖) (cube n) :=
    (hc.mul continuous_norm).integrableOn_Icc
  rw [integral_sub hi hi',
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow] at h
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add] at h
  field_simp at h ⊢
  linarith

theorem moment_hasDerivAt_homogeneous {g : Vec n → ℝ} {k : ℕ} (hc : Continuous g)
    (hg : ∀ (t : ℝ), 0 < t → ∀ x, g (t • x) = t ^ k * g x) :
    HasDerivAt (moment g) (-(((n : ℝ) + k) / (n + (k : ℝ) + 1) * moment g 0)) 0 := by
  rw [moment_zero, ← integral_mul_norm hc hg]
  exact moment_hasDerivAt hc

theorem Z_hasDerivAt (n : ℕ) :
    HasDerivAt (Z n) (-((n : ℝ) / (n + 1) * Z n 0)) 0 := by
  simpa only [Nat.cast_zero, add_zero, Z] using!
    (moment_hasDerivAt_homogeneous (g := fun _ : Vec n => (1 : ℝ)) (k := 0)
      continuous_const (by simp))

theorem avg_norm_zero (n : ℕ) :
    avg (uniform (cube n)) (‖·‖) = (n : ℝ) / (n + 1) := by
  have h := integral_mul_norm (g := fun _ : Vec n => (1 : ℝ)) (k := 0)
    continuous_const (by simp)
  simp only [one_mul, Nat.cast_zero, add_zero] at h
  rw [← density_zero, avg_eq, moment_zero, h, ← moment_zero, ← Z,
    mul_div_cancel_right₀ _ (Z_pos _ _).ne']

/-- All natural moments of the sup norm under the uniform measure on the cube. -/
theorem avg_norm_pow_zero (hn : 1 ≤ n) (j : ℕ) :
    avg (uniform (cube n)) (fun x => ‖x‖ ^ j) = (n : ℝ) / (n + (j : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hn
  rw [← density_zero, avg_eq, moment_zero]
  induction j with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, add_zero, div_self hn'.ne']
    rw [← moment_zero, ← Z, div_self (Z_pos _ _).ne']
  | succ j ih =>
    have h := integral_mul_norm (g := fun x : Vec n => ‖x‖ ^ j) (k := j)
      (by fun_prop) (by
        intro t ht x
        rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow])
    simp_rw [pow_succ]
    rw [h, mul_div_assoc, ih, Nat.cast_succ]
    field_simp
    ring

theorem avg_hasDerivAt_homogeneous {g : Vec n → ℝ} {k : ℕ} (hc : Continuous g)
    (hg : ∀ (t : ℝ), 0 < t → ∀ x, g (t • x) = t ^ k * g x) :
    HasDerivAt (fun ε => avg (density n ε) g)
      (-((k : ℝ) / ((n + 1 : ℝ) * (n + (k : ℝ) + 1))) * avg (density n 0) g) 0 := by
  simp_rw [avg_eq]
  have hz := (Z_pos n 0).ne'
  convert (moment_hasDerivAt_homogeneous hc hg).div (Z_hasDerivAt n) hz using 1
  field_simp
  ring

theorem meanV_hasDerivAt (n : ℕ) :
    HasDerivAt (fun ε => meanV (density n ε)) ((n : ℝ) / (n + 1)) 0 := by
  have hr := (moment_hasDerivAt (g := fun x : Vec n => ‖x‖) continuous_norm).div
    (Z_hasDerivAt n) (Z_pos n 0).ne'
  simp_rw [meanV_eq]
  convert (hasDerivAt_id' (0 : ℝ)).mul hr using 1
  rw [one_mul, zero_mul, add_zero, Pi.div_apply, ← avg_eq, density_zero, avg_norm_zero]

theorem entropy_hasDerivAt (n : ℕ) :
    HasDerivAt (fun ε => entropy (density n ε)) 0 0 := by
  simp_rw [entropy_eq]
  convert ((Z_hasDerivAt n).log (Z_pos n 0).ne').add (meanV_hasDerivAt n) using 1
  rw [neg_div, mul_div_cancel_right₀ _ (Z_pos _ _).ne', neg_add_cancel]

/-- All covariance entries have the same relative first variation, by homogeneity. -/
theorem cov_hasDerivAt (i j : Fin n) :
    HasDerivAt (fun ε => cov (density n ε) i j)
      (-(2 / (((n : ℝ) + 1) * (n + 3))) * cov (density n 0) i j) 0 := by
  have h := avg_hasDerivAt_homogeneous (g := fun x : Vec n => x i * x j) (k := 2)
    (by fun_prop) (by
      intro t ht x
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
  rw [Nat.cast_ofNat, show (n : ℝ) + 2 + 1 = n + 3 by ring] at h
  exact h

theorem logdet_hasDerivAt (n : ℕ) :
    HasDerivAt (fun ε => Real.log (cov (density n ε)).det)
      (-(2 * (n : ℝ) / ((n + 1) * (n + 3)))) 0 := by
  let B := fun ε => cov (density n ε)
  let c : ℝ := -(2 / (((n : ℝ) + 1) * (n + 3)))
  have hd : (B 0).det ≠ 0 := by
    unfold B
    rw [density_zero]
    exact (padded_cov_uniform_det_pos (cube_body n)).ne'
  have h := LogDet.hasDerivAt_logdet B (c • B 0) 0 hd
    (fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact cov_hasDerivAt i j)
  rw [Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h
  convert h using 1
  unfold c
  ring

theorem gap_hasDerivAt (n : ℕ) :
    HasDerivAt (fun ε => gap (density n ε))
      (2 * (n : ℝ) / ((n + 1) * (n + 3))) 0 := by
  have h := (((logdet_hasDerivAt n).const_add ((n : ℝ) * Real.log 12)).sub
    ((entropy_hasDerivAt n).const_mul 2)).neg
  rw [mul_zero, sub_zero, neg_neg] at h
  exact h

theorem tendsto_meanV_div (n : ℕ) :
    Tendsto (fun ε => meanV (density n ε) / ε) (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℝ) / (n + 1))) := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp (meanV_hasDerivAt n)).2
  apply h.congr'
  filter_upwards with ε
  simp [slope_def_field, meanV_eq]

theorem tendsto_gap_div (n : ℕ) :
    Tendsto (fun ε => gap (density n ε) / ε) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * (n : ℝ) / ((n + 1) * (n + 3)))) := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp (gap_hasDerivAt n)).2
  apply h.congr'
  filter_upwards with ε
  simp [slope_def_field, density_zero, gap_cube]

theorem tendsto_gap_div_meanV (hn : 1 ≤ n) :
    Tendsto (fun ε => gap (density n ε) / meanV (density n ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (2 / ((n : ℝ) + 3))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hn
  have h := (tendsto_gap_div n).div (tendsto_meanV_div n) (by positivity)
  rw [show (2 * (n : ℝ) / ((n + 1) * (n + 3))) / (n / (n + 1)) = 2 / (n + 3)
    by field_simp] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact div_div_div_cancel_right₀ (show 0 < ε from hε).ne' _ _

theorem varV_eq (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    varV (density n ε) =
      ε ^ 2 * avg (density n ε) (fun x => ‖x‖ ^ 2) - meanV (density n ε) ^ 2 := by
  rw [SmallGain.variance_eq (density_law n hε), avg_eq, avg_eq, ← mul_div_assoc,
    moment, moment, ← integral_const_mul]
  congr 2
  apply setIntegral_congr_fun (cube_body n).compact.measurableSet
  intro x hx
  simp only [potential_eq ε hx, mul_pow, mul_assoc]

/-- The variance has a quadratic leading term given by the variance of the
radius under the uniform law. -/
theorem tendsto_varV_div_sq (hn : 1 ≤ n) :
    Tendsto (fun ε => varV (density n ε) / ε ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 ((n : ℝ) / ((n + 1) ^ 2 * (n + 2)))) := by
  have hr : Tendsto (fun ε => avg (density n ε) (fun x => ‖x‖ ^ 2)) (𝓝[>] (0 : ℝ))
      (𝓝 ((n : ℝ) / (n + 2))) := by
    have h := avg_hasDerivAt_homogeneous (g := fun x : Vec n => ‖x‖ ^ 2) (k := 2)
      (by fun_prop) (by
        intro t ht x
        rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow])
    have ht := h.continuousAt.tendsto
    rw [density_zero, avg_norm_pow_zero hn, Nat.cast_ofNat] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have h := hr.sub ((tendsto_meanV_div n).pow 2)
  rw [show (n : ℝ) / (n + 2) - (n / (n + 1 : ℝ)) ^ 2 = n / ((n + 1 : ℝ) ^ 2 * (n + 2)) by
    field_simp
    ring] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  simp only [varV_eq n hp.le, sub_div, div_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hp.ne')]

theorem varV_isBigO (hn : 1 ≤ n) :
    (fun ε => varV (density n ε)) =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 2) := by
  refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ _ (tendsto_varV_div_sq hn)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact fun he => ((pow_ne_zero 2 (show 0 < ε from hε).ne') he).elim

/-! The covariance expression for the coefficient in Section 11. Here `normSq`
is the **Euclidean** squared norm and `‖x‖` is the **sup** norm. -/

private theorem avg_prod_zero (f : Fin n → ℝ → ℝ) :
    avg (uniform (cube n)) (fun x => ∏ i, f i (x i)) =
      ∏ i, (∫ t in Icc (-1 : ℝ) 1, f i t) / 2 := by
  have hvol : volume.real (cube n) = ∏ _i : Fin n, (2 : ℝ) := by
    rw [measureReal_def, cube, Real.volume_Icc_pi_toReal (by intro i; norm_num)]
    norm_num
  rw [← density_zero, avg_eq, moment_zero, Z_zero, hvol, Finset.prod_div_distrib]
  congr 1
  rw [cube, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod f

theorem cov_zero (n : ℕ) : cov (uniform (cube n)) = (1 / 3 : ℝ) • (1 : Mat n) := by
  ext i j
  let f := fun (k : Fin n) (t : ℝ) => (if k = i then t else 1) * (if k = j then t else 1)
  have he (x : Vec n) : x i * x j = ∏ k, f k (x k) := by
    unfold f
    rw [Finset.prod_mul_distrib]
    simp
  simp only [cov, Matrix.of_apply, he, avg_prod_zero, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    have h : (∫ t in Icc (-1 : ℝ) 1, t * t) / 2 = 1 / 3 := by
      simp_rw [← sq]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
        integral_pow]
      norm_num
    rw [Matrix.one_apply_eq, mul_one, Finset.prod_eq_single i]
    · simpa [f] using h
    · intro k _ hk
      norm_num [f, hk, setIntegral_const, Real.volume_real_Icc]
    · simp
  · rw [Matrix.one_apply_ne hij, mul_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have h : (∫ t in Icc (-1 : ℝ) 1, t ^ (1 : ℕ)) = 0 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
        integral_pow]
      norm_num
    simp [f, hij, show (∫ t in Icc (-1 : ℝ) 1, t) = 0 by simpa using h]

theorem avg_three_normSq_zero (n : ℕ) :
    avg (uniform (cube n)) (fun x => 3 * normSq x) = n := by
  have hd (i : Fin n) : avg (uniform (cube n)) (fun x => x i ^ 2) = 1 / 3 := by
    have h := congrArg (fun M : Mat n => M i i) (cov_zero n)
    simpa [cov, sq] using h
  have hi (i : Fin n) : IntegrableOn (fun x : Vec n => x i ^ 2) (cube n) :=
    (by fun_prop : Continuous (fun x : Vec n => x i ^ 2)).integrableOn_Icc
  unfold normSq
  rw [← density_zero, avg_eq, moment_zero, integral_const_mul,
    integral_finsetSum _ (fun i _ => hi i), mul_div_assoc, Finset.sum_div]
  simp_rw [← moment_zero, ← avg_eq, density_zero, hd]
  simp
  ring

/-- The covariance under the uniform law which equals the gap derivative. -/
theorem covariance_eq (n : ℕ) :
    avg (uniform (cube n)) (fun x => 3 * normSq x * ‖x‖) -
      avg (uniform (cube n)) (fun x => 3 * normSq x) * avg (uniform (cube n)) (‖·‖) =
        2 * (n : ℝ) / ((n + 1) * (n + 3)) := by
  have hg := integral_mul_norm (g := fun x : Vec n => 3 * normSq x) (k := 2)
    (by unfold normSq; fun_prop) (by
      intro t ht x
      simp only [normSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      ring)
  rw [avg_norm_zero, avg_three_normSq_zero, ← density_zero, avg_eq, moment_zero, hg,
    mul_div_assoc, ← moment_zero, ← avg_eq, density_zero, avg_three_normSq_zero, Nat.cast_ofNat]
  field_simp
  ring

theorem not_uniform (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ¬ UniformLaw (density n ε) := by
  let v : Vec n := fun _ => 1
  have hv : v ∈ cube n := ⟨fun _ => by norm_num [v], fun _ => le_rfl⟩
  have hv' : v ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hn⟩ : (1 : ℝ) = 0)
  have hp : 0 < potential (density n ε) v := by
    rw [potential_eq ε hv]
    exact mul_pos hε (norm_pos_iff.mpr hv')
  rintro ⟨K, hK, h⟩
  have he : cube n = K := by
    ext x
    rw [← density_pos_iff ε, h, hK.uniform_pos]
  subst K
  have hzero : (0 : Vec n) ∈ cube n := mem_cube.mpr (by simp)
  simp [h, potential, uniform, hv, hzero] at hp

/-- Section 11, first example. All four asymptotics are unconditional. -/
theorem tilted_cube (hn : 1 ≤ n) :
    (∀ ε : ℝ, 0 < ε → Law (density n ε) ∧ ¬ UniformLaw (density n ε)) ∧
    ((fun ε => varV (density n ε)) =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 2)) ∧
    Tendsto (fun ε => meanV (density n ε) / ε) (𝓝[>] (0 : ℝ))
      (𝓝 ((n : ℝ) / (n + 1))) ∧
    Tendsto (fun ε => gap (density n ε) / ε) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * (n : ℝ) / ((n + 1) * (n + 3)))) ∧
    Tendsto (fun ε => gap (density n ε) / meanV (density n ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (2 / ((n : ℝ) + 3))) :=
  ⟨fun _ hε => ⟨density_law n hε.le, not_uniform hn hε⟩, varV_isBigO hn,
    tendsto_meanV_div n, tendsto_gap_div n, tendsto_gap_div_meanV hn⟩

/-- Assuming the geometric slicing inequality in the target dimension, any
coefficient of the mean valid for every law in dimension `n` is at most `2/(n+3)`. -/
theorem coefficient_le_of_lift (hn : 1 ≤ n) (hs : Slice (n + 11)) {c : ℝ}
    (hl : ∀ f : Density n, Law f → ∃ B : Set (Vec (n + 11)), Body B ∧
      c * meanV f ≤ gap f - gap (uniform B)) :
    c ≤ 2 / ((n : ℝ) + 3) := by
  apply ge_of_tendsto (tendsto_gap_div_meanV hn)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  have hf := density_law n he.le
  obtain ⟨B, hB, h⟩ := hl _ hf
  have hgap : 0 ≤ gap (uniform B) :=
    neg_nonneg.mpr ((hB.phi_nonpos_iff (padded_cov_uniform_det_pos hB)).mpr (hs B hB))
  exact (le_div_iff₀ (hf.mean_pos (not_uniform hn he))).mpr (h.trans (sub_le_self _ hgap))

end SharpSlicing.CubeScale

end
