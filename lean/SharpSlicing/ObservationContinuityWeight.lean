-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationEndGamma
public import SharpSlicing.Tilt

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open SharpSlicing.Observation
open scoped Topology

namespace SharpSlicing.ObservationContinuity

variable {n k : ℕ} {f : Density n} {a t : ℝ}

/-- Unnormalized weight in Section 7, with zeros of the original density excluded. -/
def weight (f : Density n) (k : ℕ) (t a : ℝ) (x : Vec n) :=
  if 0 < f x then Real.exp (-(1-t) * potential f x) * max (residual f t a x) 0 ^ k else 0

/-- The integral N_k with an optional spatial test b. -/
def N (f : Density n) (k : ℕ) (t a : ℝ) (b : Vec n → ℝ) :=
  ∫ x, b x * weight f k t a x

def prefactor (f : Density n) (k : ℕ) (a : ℝ) :=
  Real.exp (-a) * f 0 / k.factorial

def unitSublevel (f : Density n) := {x | 0 < f x ∧ potential f x ≤ 1}

theorem unit_body (hf : Law f) : Body (unitSublevel f) :=
  hf.sublevel_body zero_lt_one

theorem prefactor_pos (hf : Law f) (k : ℕ) (a : ℝ) : 0 < prefactor f k a :=
  div_pos (mul_pos (Real.exp_pos _) hf.pos_zero) (by positivity)

theorem weight_nonneg (f : Density n) (k : ℕ) (t a : ℝ) (x : Vec n) :
    0 ≤ weight f k t a x := by
  unfold weight
  split_ifs <;> positivity

theorem weight_meas (hf : Law f) (k : ℕ) (t a : ℝ) : Measurable (weight f k t a) := by
  have hm := ObservationEnd.potential_meas hf
  have hr : Measurable (residual f t a) := measurable_const.sub (measurable_const.mul hm)
  exact Measurable.ite (measurableSet_lt measurable_const hf.upper.measurable)
    ((measurable_const.mul hm).exp.mul ((hr.max measurable_const).pow_const k)) measurable_const

theorem joint_eq (hf : Law f) (hk : 1 ≤ k) (t a : ℝ) (x : Vec n) :
    gammaDensity k (a - t * potential f x) * f x = prefactor f k a * weight f k t a x := by
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · simp [weight, ← hx]
  rw [weight, ite_eq_left hx, Observation.residual]
  rcases lt_or_ge (a - t * potential f x) 0 with hr | hr
  · rw [ObservationEnd.gamma_zero k hr, max_eq_right hr.le, zero_pow (by omega : k ≠ 0)]
    ring
  have he : Real.exp (-(a - t * potential f x)) * f x =
      Real.exp (-a) * f 0 * Real.exp (-(1-t) * potential f x) := by
    conv_lhs => rw [← Real.exp_log hx, ← Real.exp_add]
    conv_rhs => rw [← Real.exp_log hf.pos_zero, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold potential
    ring
  rw [ObservationEnd.gamma_eq k hr, max_eq_left hr, mul_assoc, he, prefactor]
  ring

theorem density_eq (hf : Law f) (hk : 1 ≤ k) (t a : ℝ) :
    observation f k t a = prefactor f k a * N f k t a (fun _ => 1) := by
  simp only [observation, avg, joint_eq hf hk, integral_const_mul, N, one_mul]

/-- Homogeneous tests permit the same change of variables for mass and second moments.
Nonnegativity is needed only for the inequalities. -/
structure Test (f : Density n) (b : Vec n → ℝ) (m : ℕ) : Prop where
  meas : Measurable b
  scale : ∀ r : ℝ, 0 < r → ∀ x, b (r • x) = r^m * b x
  int : Integrable (fun x => b x * f x)

variable {m : ℕ} {b : Vec n → ℝ}

theorem one_test (hf : Law f) : Test f (fun _ => 1) 0 :=
  ⟨measurable_const, by simp, by simpa using hf.int⟩

theorem coord_test (hf : Law f) (i j : Fin n) : Test f (fun x => x i * x j) 2 := by
  refine ⟨by fun_prop, ?_, hf.int_coord_pair i j⟩
  intro r _ x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem Test.scaled_int (hb : Test f b m) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => b x * f (r • x)) := by
  refine ((hb.int.comp_smul hr.ne').div_const (r^m)).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [hb.scale r hr]
  field_simp

/-- A single dilation controls both small and large times. On the positive
section, V/(1+a) ≤ (1-t)V + 1 since tV < a. -/
theorem weight_upper (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a)
    (x : Vec n) :
    weight f k t a x ≤ (Real.exp 1 / f 0 * a^k) * f ((1+a)⁻¹ • x) := by
  have h0 := hf.pos_zero
  have hn := mul_nonneg (show 0 ≤ Real.exp 1 / f 0 * a^k by positivity)
    (hf.nonneg ((1+a)⁻¹ • x))
  rw [weight]
  split_ifs with hx
  · rcases le_or_gt (residual f t a x) 0 with hq | hq
    · rw [max_eq_right hq, zero_pow (by omega : k ≠ 0), mul_zero]
      exact hn
    have hu := hf.potential_nonneg hx
    have hr : 0 < (1+a)⁻¹ := by positivity
    have hr' : (1+a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    obtain ⟨hy,hyV⟩ := potential_dilation hf h0 _ hr hr' x hx
    have hl : (1+a)⁻¹ * potential f x ≤ (1-t)*potential f x + 1 := by
      rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < 1+a)]
      unfold Observation.residual at hq
      linarith only [hq, mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hu) ha.le]
    have he : Real.exp (-(1-t)*potential f x) ≤ Real.exp 1 / f 0 * f ((1+a)⁻¹ • x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h0]
      have hh : -(1-t)*potential f x + Real.log (f 0) ≤
          1 + Real.log (f ((1+a)⁻¹ • x)) := by
        unfold potential at hyV hl ⊢
        linarith
      have h := Real.exp_le_exp.mpr hh
      rwa [Real.exp_add, Real.exp_add, Real.exp_log h0, Real.exp_log hy] at h
    have hqa : residual f t a x ≤ a := sub_le_self _ (mul_nonneg ht.1 hu)
    rw [max_eq_left hq.le, mul_right_comm (Real.exp 1 / f 0)]
    exact mul_le_mul he (pow_le_pow_left₀ hq.le hqa _) (by positivity)
      (le_trans (Real.exp_pos _).le he)
  · exact hn

theorem dominated (b : Vec n → ℝ) (hf : Law f) (hk : 1 ≤ k)
    (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) (x : Vec n) :
    ‖b x * weight f k t a x‖ ≤
      Real.exp 1 / f 0 * a^k * ‖b x * f ((1+a)⁻¹ • x)‖ := by
  rw [norm_mul, Real.norm_of_nonneg (weight_nonneg _ _ _ _ _), norm_mul,
    Real.norm_of_nonneg (hf.nonneg _), mul_left_comm (Real.exp 1 / f 0 * a^k)]
  exact mul_le_mul_of_nonneg_left (weight_upper hf hk ht ha x) (norm_nonneg _)

theorem Test.int_weight (hb : Test f b m) (hf : Law f) (hk : 1 ≤ k)
    (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    Integrable (fun x => b x * weight f k t a x) :=
  ((hb.scaled_int (by positivity : 0 < (1+a)⁻¹)).norm.const_mul _).mono'
    (hb.meas.mul (weight_meas hf k t a)).aestronglyMeasurable
    (ae_of_all _ (dominated b hf hk ht ha))

theorem gamma_continuous (hk : 1 ≤ k) : Continuous (gammaDensity k) := by
  have he : gammaDensity k =
      fun r => (max r 0)^k / k.factorial * Real.exp (-r) := by
    funext r
    rcases le_or_gt 0 r with hr | hr
    · rw [ObservationEnd.gamma_eq k hr, max_eq_left hr]
    · rw [ObservationEnd.gamma_zero k hr, max_eq_right hr.le, zero_pow (by omega : k ≠ 0)]
      simp
  rw [he]
  fun_prop

/-- The normalized gamma kernel is bounded by one. This gives joint continuity
for all spatial tests integrable against f, including powers of the potential. -/
theorem continuous_N (hf : Law f) (hk : 1 ≤ k) (hi : Integrable (fun x => b x * f x)) :
    Continuous (fun z : ℝ × ℝ => N f k z.1 z.2 b) := by
  let F (z : ℝ × ℝ) (x : Vec n) := gammaDensity k (z.2 - z.1 * potential f x) * (b x * f x)
  have hc : Continuous (fun z => ∫ x, F z x) := by
    refine continuous_of_dominated (F := F) (fun z => ?_) (fun z => ?_) hi.norm ?_
    · exact (((ObservationEnd.gamma_meas k).comp (measurable_const.sub
        (measurable_const.mul (ObservationEnd.potential_meas hf)))).aestronglyMeasurable).mul
          hi.aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      dsimp only [F]
      rw [norm_mul, Real.norm_of_nonneg (ObservationEnd.gamma_nonneg k _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (ObservationEnd.gamma_le _ _)
    · exact ae_of_all _ fun x =>
        ((gamma_continuous hk).comp (continuous_snd.sub
          (continuous_fst.mul continuous_const))).mul continuous_const
  have he (z : ℝ × ℝ) : (∫ x, F z x) = prefactor f k z.2 * N f k z.1 z.2 b := by
    rw [N, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [F]
    rw [mul_left_comm, joint_eq hf hk]
    ring
  have hp : Continuous (fun z : ℝ × ℝ => prefactor f k z.2) := by
    unfold prefactor
    fun_prop
  have h := hc.div hp (fun z => (prefactor_pos hf _ _).ne')
  convert h using 1
  funext z
  simp only [Pi.div_apply, he, mul_div_cancel_left₀ _ (prefactor_pos hf _ _).ne']

theorem Test.continuousOn_N (hb : Test f b m) (hf : Law f) (hk : 1 ≤ k) (a : ℝ) :
    ContinuousOn (fun t => N f k t a b) (Icc (0:ℝ) 1) :=
  ((continuous_N hf hk hb.int).comp (continuous_id.prodMk continuous_const)).continuousOn

theorem Test.scale_integral (hb : Test f b m) (g : Density n) {r : ℝ} (hr : 0 < r) :
    (∫ x, b x * g (r • x)) = (r^(n+m))⁻¹ * avg g b := by
  have h := Measure.integral_comp_smul_of_nonneg volume (fun x => b x * g x) r (hR := hr.le)
  simp only [hb.scale r hr, mul_assoc, integral_const_mul, smul_eq_mul,
    Vec, Module.finrank_pi, Fintype.card_fin] at h
  rw [avg, pow_add]
  field_simp
  field_simp at h
  linarith

def upperFactor (f : Density n) := Real.exp 1 / f 0

def lowerFactor (f : Density n) (k m : ℕ) :=
  Real.exp (-1) * volume.real (unitSublevel f) / (2:ℝ)^(k+n+m)

theorem upperFactor_pos (hf : Law f) : 0 < upperFactor f :=
  div_pos (Real.exp_pos _) hf.pos_zero

theorem lowerFactor_pos (hf : Law f) (k m : ℕ) : 0 < lowerFactor f k m :=
  div_pos (mul_pos (Real.exp_pos _) (unit_body hf).vol_pos) (by positivity)

theorem Test.N_upper (hb : Test f b m) (hn : ∀ x, 0 ≤ b x)
    (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    N f k t a b ≤ upperFactor f * avg f b * a^k * (1+a)^(n+m) := by
  have hr : 0 < (1+a)⁻¹ := by positivity
  calc
    _ ≤ ∫ x, (Real.exp 1 / f 0 * a^k) * (b x * f ((1+a)⁻¹ • x)) := by
      apply integral_mono (hb.int_weight hf hk ht ha) ((hb.scaled_int hr).const_mul _)
      intro x
      dsimp only
      rw [mul_left_comm (Real.exp 1 / f 0 * a^k)]
      exact mul_le_mul_of_nonneg_left (weight_upper hf hk ht ha x) (hn x)
    _ = _ := by
      rw [integral_const_mul, hb.scale_integral f hr, inv_pow, inv_inv, upperFactor]
      ring

theorem weight_lower (hf : Law f) (k : ℕ) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a)
    (x : Vec n) :
    Real.exp (-1) * (a/2)^k * volume.real (unitSublevel f) * uniform (unitSublevel f) x ≤
      weight f k t a ((min a 1 / 2) • x) := by
  by_cases hx : x ∈ unitSublevel f
  · obtain ⟨hx0,hx1⟩ := hx
    have hr : 0 < min a 1 / 2 := by positivity
    have hr' : min a 1 / 2 ≤ 1 := by linarith [min_le_right a (1:ℝ)]
    obtain ⟨hy,hv⟩ := potential_dilation hf hf.pos_zero _ hr hr' x hx0
    have hu := hf.potential_nonneg hy
    have hu' := hv.trans (mul_le_of_le_one_right hr.le hx1)
    have hq : a/2 ≤ residual f t a ((min a 1 / 2) • x) := by
      unfold Observation.residual
      linarith [mul_le_of_le_one_left hu ht.2, min_le_left a (1:ℝ)]
    have hc : -1 ≤ -(1-t) * potential f ((min a 1 / 2) • x) := by
      linarith [mul_nonneg ht.1 hu]
    rw [uniform, indicator_of_mem (show x ∈ unitSublevel f from ⟨hx0,hx1⟩),
      mul_assoc _ (volume.real _), mul_inv_cancel₀ (unit_body hf).vol_pos.ne', mul_one,
      weight, ite_eq_left hy]
    exact mul_le_mul (Real.exp_le_exp.mpr hc)
      (pow_le_pow_left₀ (by positivity) (le_max_of_le_left hq) k)
      (by positivity) (Real.exp_pos _).le
  · rw [uniform, indicator_of_notMem hx, mul_zero]
    exact weight_nonneg _ _ _ _ _

theorem Test.N_lower (hb : Test f b m) (hn : ∀ x, 0 ≤ b x)
    (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    lowerFactor f k m * avg (uniform (unitSublevel f)) b * a^k * (min a 1)^(n+m) ≤
      N f k t a b := by
  let r := min a 1 / 2
  have hr : 0 < r := by unfold r; positivity
  let c := Real.exp (-1) * (a/2)^k * volume.real (unitSublevel f)
  have hc : 0 ≤ c := by unfold c; positivity
  have hi : Test (weight f k t a) b m := ⟨hb.meas, hb.scale, hb.int_weight hf hk ht ha⟩
  have h : (∫ x, c * (b x * uniform (unitSublevel f) x)) ≤
      ∫ x, b x * weight f k t a (r • x) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg hc
      (mul_nonneg (hn x) ((unit_body hf).uniform_law.nonneg x))) (hi.scaled_int hr) ?_
    refine ae_of_all _ fun x => ?_
    dsimp only
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (weight_lower hf k ht ha x) (hn x)
  rw [integral_const_mul, hb.scale_integral _ hr, ← div_eq_inv_mul,
    le_div_iff₀ (pow_pos hr _)] at h
  refine le_trans (le_of_eq ?_) h
  unfold lowerFactor c r avg
  rw [div_pow, div_pow, pow_add, pow_add, pow_add (2:ℝ)]
  ring

theorem pathbounds (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    lowerFactor f k 0 * a^k * (min a 1)^n ≤ N f k t a (fun _ => 1) ∧
    N f k t a (fun _ => 1) ≤ upperFactor f * a^k * (1+a)^n := by
  constructor
  · simpa only [avg, one_mul, (unit_body hf).uniform_law.mass, mul_one, Nat.add_zero] using
      (one_test hf).N_lower (fun _ => zero_le_one) hf hk ht ha
  · simpa only [avg, one_mul, hf.mass, mul_one, Nat.add_zero] using
      (one_test hf).N_upper (fun _ => zero_le_one) hf hk ht ha

theorem N_pos (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    0 < N f k t a (fun _ => 1) :=
  lt_of_lt_of_le (mul_pos (mul_pos (lowerFactor_pos hf k 0) (pow_pos ha _))
    (pow_pos (lt_min ha zero_lt_one) _)) (pathbounds hf hk ht ha).1

theorem density_pos (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    0 < observation f k t a := by
  rw [density_eq hf hk]
  exact mul_pos (prefactor_pos hf _ _) (N_pos hf hk ht ha)

theorem cond_eq (hf : Law f) (hk : 1 ≤ k) (t a : ℝ) (x : Vec n) :
    cond f k t a x = weight f k t a x / N f k t a (fun _ => 1) := by
  rw [Observation.cond, joint_eq hf hk, density_eq hf hk,
    mul_div_mul_left _ _ (prefactor_pos hf _ _).ne']

theorem avg_eq (hf : Law f) (hk : 1 ≤ k) (t a : ℝ) (b : Vec n → ℝ) :
    avg (cond f k t a) b = N f k t a b / N f k t a (fun _ => 1) := by
  simp only [avg, cond_eq hf hk, ← mul_div_assoc, integral_div, N]

end SharpSlicing.ObservationContinuity

end
