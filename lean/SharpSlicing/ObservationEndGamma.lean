-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationEndMoments
public import SharpSlicing.LogMoments

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open SharpSlicing.Observation

namespace SharpSlicing.ObservationEnd

variable {n k : ℕ} {f : Density n} {a : ℝ}

theorem gamma_nonneg (k : ℕ) (r : ℝ) : 0 ≤ gammaDensity k r :=
  ProbabilityTheory.gammaPDFReal_nonneg (by positivity) zero_lt_one _

theorem gamma_meas (k : ℕ) : Measurable (gammaDensity k) :=
  ProbabilityTheory.measurable_gammaPDFReal _ _

theorem gamma_int (k : ℕ) : Integrable (gammaDensity k) :=
  Integrable.of_integral_ne_zero ((gamma_mass k).trans_ne one_ne_zero)

theorem gamma_eq (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    gammaDensity k r = (r^k / k.factorial) * Real.exp (-r) := by
  simp only [gammaDensity, ProbabilityTheory.gammaPDFReal, ite_eq_left hr,
    Real.Gamma_nat_eq_factorial, Real.one_rpow, add_sub_cancel_right, Real.rpow_natCast, one_mul]
  ring

theorem gamma_zero (k : ℕ) {r : ℝ} (hr : r < 0) : gammaDensity k r = 0 := by
  simp [gammaDensity, ProbabilityTheory.gammaPDFReal, not_le_of_gt hr]

theorem gamma_le (k : ℕ) (r : ℝ) : gammaDensity k r ≤ 1 := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [gamma_zero k hr]
    exact zero_le_one
  rw [gamma_eq k hr, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
  exact Real.pow_div_factorial_le_exp r hr k

theorem gamma_succ (k : ℕ) (r : ℝ) :
    r * gammaDensity k r = ((k:ℝ)+1) * gammaDensity (k+1) r := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [gamma_zero k hr, gamma_zero _ hr, mul_zero, mul_zero]
  rw [gamma_eq k hr, gamma_eq _ hr, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

theorem gamma_first_int (k : ℕ) : Integrable (fun r => r * gammaDensity k r) := by
  simp_rw [gamma_succ k]
  exact (gamma_int _).const_mul _

theorem gamma_second_int (k : ℕ) : Integrable (fun r => r^2 * gammaDensity k r) := by
  refine ((gamma_first_int (k+1)).const_mul ((k:ℝ)+1)).congr (ae_of_all _ fun r => ?_)
  dsimp only
  rw [sq, mul_assoc, gamma_succ k, mul_left_comm]

/-- A density bounded by one has integrable entropy on the positive half-line
if its first moment is finite. Compare it to the unit exponential. -/
theorem int_log_of_first {p : ℝ → ℝ} (hm : Measurable p) (hp : ∀ r, 0 ≤ p r)
    (hu : ∀ r, p r ≤ 1) (hi : IntegrableOn (fun r => r * p r) (Ioi 0)) :
    IntegrableOn (fun r => p r * Real.log (p r)) (Ioi 0) := by
  refine ((integrableOn_exp_neg_Ioi 0).add hi).mono' (hm.mul hm.log).aestronglyMeasurable ?_
  filter_upwards with r
  change ‖p r * Real.log (p r)‖ ≤ Real.exp (-r) + r * p r
  rcases (hp r).eq_or_lt with hz | hz
  · simp [← hz, (Real.exp_pos _).le]
  rw [Real.norm_eq_abs, abs_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hz.le (Real.log_nonpos hz.le (hu r)))]
  have h := Real.log_le_self (div_pos (Real.exp_pos (-r)) hz).le
  rw [Real.log_div (Real.exp_pos _).ne' hz.ne', Real.log_exp, le_div_iff₀ hz] at h
  linarith

theorem gamma_entropy_int (k : ℕ) :
    Integrable (fun r => gammaDensity k r * Real.log (gammaDensity k r)) := by
  have h := int_log_of_first (gamma_meas k) (gamma_nonneg k) (gamma_le k)
    (gamma_first_int k).integrableOn
  rw [← integrableOn_Ici_iff_integrableOn_Ioi] at h
  refine (h.integrable_indicator measurableSet_Ici).congr (ae_of_all _ fun r => ?_)
  by_cases hr : 0 ≤ r
  · exact indicator_of_mem hr _
  · simp [indicator, hr, gamma_zero k (lt_of_not_ge hr)]

theorem gamma_log_bound (k : ℕ) (r : ℝ) :
    ‖Real.log r * gammaDensity (k+1) r‖ ≤
      r * gammaDensity (k+1) r + gammaDensity k r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp [gamma_zero _ hr]
  · simpa using gamma_nonneg k 0
  have h := gamma_nonneg (k+1) r
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hlog := Real.log_le_self (inv_pos.mpr hr).le
    rw [Real.log_inv] at hlog
    have hdiv : r⁻¹ * gammaDensity (k+1) r ≤ gammaDensity k r := by
      rw [← div_eq_inv_mul, div_le_iff₀ hr, mul_comm (gammaDensity k r), gamma_succ]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h]
    linarith [mul_le_mul_of_nonneg_right hlog h, mul_nonneg hr.le h]
  · exact (mul_le_mul_of_nonneg_right (Real.log_le_self hr.le) h).trans
      (le_add_of_nonneg_right (gamma_nonneg k _))

theorem gamma_log_int (hk : 1 ≤ k) :
    Integrable (fun r => Real.log r * gammaDensity k r) := by
  cases k with
  | zero => omega
  | succ k =>
    exact ((gamma_first_int (k+1)).add (gamma_int k)).mono'
      (measurable_id.log.mul (gamma_meas _)).aestronglyMeasurable
      (ae_of_all _ (gamma_log_bound k))

theorem potential_meas (hf : Law f) : Measurable (potential f) :=
  measurable_const.sub hf.upper.measurable.log

theorem density_meas (hf : Law f) (k : ℕ) : Measurable (observation f k 1) := by
  have hm : Measurable (fun p : Vec n × ℝ =>
      gammaDensity k (p.2 - 1 * potential f p.1) * f p.1) :=
    ((gamma_meas k).comp (measurable_snd.sub
      (measurable_const.mul ((potential_meas hf).comp measurable_fst)))).mul
      (hf.upper.measurable.comp measurable_fst)
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem density_zero_neg (hf : Law f) (k : ℕ) (ha : a < 0) : observation f k 1 a = 0 := by
  unfold observation avg
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  dsimp only [Pi.zero_apply]
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, mul_zero]
  · rw [gamma_zero _ (by linarith [hf.potential_nonneg hx] : a - 1 * potential f x < 0),
      zero_mul]

theorem density_int (hf : Law f) (k : ℕ) : Integrable (observation f k 1) :=
  Integrable.of_integral_ne_zero ((observation_mass_univ hf k 1).trans_ne one_ne_zero)

theorem density_nonneg (hf : Law f) (k : ℕ) (a : ℝ) : 0 ≤ observation f k 1 a :=
  integral_nonneg fun x => mul_nonneg (gamma_nonneg k _) (hf.nonneg x)

theorem density_le (hf : Law f) (k : ℕ) (a : ℝ) : observation f k 1 a ≤ 1 := by
  rw [← hf.mass]
  exact integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (gamma_nonneg k _) (hf.nonneg x)) hf.int
      (ae_of_all _ fun x => mul_le_of_le_one_left (hf.nonneg x) (gamma_le k _))

/-- Fubini with the actual shifted kernel. The change of variables in the
observation coordinate is a translation for every fixed x. -/
theorem shifted_integral (hf : Law f) {H : Vec n → ℝ} {G : ℝ → ℝ}
    (hm : Measurable H) (gm : Measurable G) (hi : Integrable H) (gi : Integrable G) :
    Integrable (fun a => ∫ x, H x * G (residual f 1 a x)) ∧
    (∫ a, ∫ x, H x * G (residual f 1 a x)) = (∫ x, H x) * ∫ r, G r := by
  let F (x : Vec n) (a : ℝ) := H x * G (a - 1 * potential f x)
  have hmeas : Measurable (Function.uncurry F) :=
    (hm.comp measurable_fst).mul (gm.comp (measurable_snd.sub
      (measurable_const.mul ((potential_meas hf).comp measurable_fst))))
  have hint : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · refine ae_of_all _ fun x => Integrable.const_mul ?_ (H x)
      exact (measurePreserving_sub_right volume (1 * potential f x)).integrable_comp_of_integrable gi
    · have he (x : Vec n) : (∫ a, ‖Function.uncurry F (x,a)‖) = ‖H x‖ * ∫ r, ‖G r‖ := by
        simp only [Function.uncurry, F, norm_mul, integral_const_mul]
        exact congrArg (‖H x‖ * ·) (integral_sub_right_eq_self (fun r => ‖G r‖) _)
      simp_rw [he]
      exact hi.norm.mul_const _
  refine ⟨hint.integral_prod_right, ?_⟩
  change (∫ a, ∫ x, F x a) = _
  rw [← integral_integral_swap hint]
  simp only [F, integral_const_mul, integral_sub_right_eq_self, integral_mul_const]

/-- Averaging a product of tests on X and the residual recovers the product
of their original expectations. Both absolute integrals are hypotheses. -/
theorem average_transfer (hf : Law f) (hk : 1 ≤ k) {h : Vec n → ℝ} {g : ℝ → ℝ}
    (hm : Measurable h) (gm : Measurable g)
    (hi : Integrable (fun x => h x * f x)) (gi : Integrable (fun r => g r * gammaDensity k r)) :
    IntegrableOn (fun a => avg (cond f k 1 a) (fun x => h x * g (residual f 1 a x)) *
      observation f k 1 a) (Ioi 0) ∧
    (∫ a in Ioi (0:ℝ), avg (cond f k 1 a) (fun x => h x * g (residual f 1 a x)) *
      observation f k 1 a) = avg f h * ∫ r, g r * gammaDensity k r := by
  let F := fun a => ∫ x, (h x * f x) * (g (residual f 1 a x) * gammaDensity k (residual f 1 a x))
  obtain ⟨hI,hE⟩ := shifted_integral hf (hm.mul hf.upper.measurable) (gm.mul (gamma_meas k)) hi gi
  have he (a : ℝ) (ha : 0 < a) :
      avg (cond f k 1 a) (fun x => h x * g (residual f 1 a x)) * observation f k 1 a = F a := by
    rw [avg, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [Observation.cond, Observation.residual]
    rw [← mul_div_assoc, div_mul_cancel₀ _ (density_one_pos hf hk ha).ne']
    ring
  refine ⟨hI.integrableOn.congr_fun (fun a ha => (he a ha).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, ← integral_Ici_eq_integral_Ioi,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hE
  intro a ha
  have hneg : a < 0 := lt_of_not_ge ha
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  dsimp only [Pi.zero_apply, Observation.residual]
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, mul_zero, zero_mul]
  · rw [gamma_zero _ (by linarith [hf.potential_nonneg hx] : a - 1 * potential f x < 0),
      mul_zero, mul_zero]

theorem transfer_horizontal (hf : Law f) (hk : 1 ≤ k) {h : Vec n → ℝ}
    (hm : Measurable h) (hi : Integrable (fun x => h x * f x)) :
    IntegrableOn (fun a => avg (cond f k 1 a) h * observation f k 1 a) (Ioi 0) ∧
    (∫ a in Ioi (0:ℝ), avg (cond f k 1 a) h * observation f k 1 a) = avg f h := by
  simpa only [one_mul, mul_one, gamma_mass] using
    average_transfer hf hk hm (measurable_const (a := (1:ℝ))) hi
      (by simpa only [one_mul] using gamma_int k)

theorem transfer_residual (hf : Law f) (hk : 1 ≤ k) {g : ℝ → ℝ}
    (gm : Measurable g) (gi : Integrable (fun r => g r * gammaDensity k r)) :
    IntegrableOn (fun a => avg (cond f k 1 a) (fun x => g (residual f 1 a x)) *
      observation f k 1 a) (Ioi 0) ∧
    (∫ a in Ioi (0:ℝ), avg (cond f k 1 a) (fun x => g (residual f 1 a x)) *
      observation f k 1 a) = ∫ r, g r * gammaDensity k r := by
  simpa only [avg, one_mul, hf.mass] using
    average_transfer hf hk (measurable_const (a := (1:ℝ))) gm
      (by simpa only [one_mul] using hf.int) gi

theorem residual_meas (hf : Law f) (a : ℝ) : Measurable (residual f 1 a) :=
  measurable_const.sub (measurable_const.mul (potential_meas hf))

theorem cond_int_horizontal (hf : Law f) (k : ℕ) (a : ℝ) {h : Vec n → ℝ}
    (hi : Integrable (fun x => h x * f x)) :
    Integrable (fun x => h x * cond f k 1 a x) := by
  have hG := hi.bdd_mul ((gamma_meas k).comp (residual_meas hf a)).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun x => by
      rw [Function.comp_apply, Real.norm_of_nonneg (gamma_nonneg _ _)]
      exact gamma_le _ _)
  refine (hG.div_const (observation f k 1 a)).congr (ae_of_all _ fun x => ?_)
  dsimp only [Function.comp_apply, Observation.cond, Observation.residual]
  ring

theorem cond_int_residual (hf : Law f) (k : ℕ) (a : ℝ) {g : ℝ → ℝ} {b : ℝ}
    (hm : Measurable g) (hb : ∀ r, ‖g r * gammaDensity k r‖ ≤ b) :
    Integrable (fun x => g (residual f 1 a x) * cond f k 1 a x) := by
  have hG := hf.int.bdd_mul (((hm.mul (gamma_meas k)).comp
    (residual_meas hf a)).aestronglyMeasurable) (c := b) (ae_of_all _ fun x => hb _)
  refine (hG.div_const (observation f k 1 a)).congr (ae_of_all _ fun x => ?_)
  dsimp only [Function.comp_apply, Pi.mul_apply, Observation.cond, Observation.residual]
  ring

theorem cond_log_residual_int (hf : Law f) (hk : 1 ≤ k) (a : ℝ) :
    Integrable (fun x => Real.log (residual f 1 a x) * cond f k 1 a x) := by
  cases k with
  | zero => omega
  | succ k =>
    apply cond_int_residual hf (k+1) a (g := Real.log) (b := ((k+1:ℕ):ℝ)+1+1)
      Real.measurable_log
    intro r
    apply (gamma_log_bound k r).trans
    rw [gamma_succ (k+1)]
    exact add_le_add (mul_le_of_le_one_right (by positivity) (gamma_le _ _)) (gamma_le _ _)

theorem cond_log_gamma_int (hf : Law f) (k : ℕ) (a : ℝ) :
    Integrable (fun x =>
      Real.log (gammaDensity k (residual f 1 a x)) * cond f k 1 a x) := by
  apply cond_int_residual hf k a (g := fun r => Real.log (gammaDensity k r))
    (b := 1) (gamma_meas k).log
  intro r
  rcases (gamma_nonneg k r).eq_or_lt with hz | hz
  · simp [← hz]
  have h := Real.log_le_self (inv_pos.mpr hz).le
  rw [Real.log_inv] at h
  rw [Real.norm_eq_abs, abs_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hz.le (gamma_le k r)) hz.le), ← neg_mul]
  exact (mul_le_mul_of_nonneg_right h hz.le).trans_eq (inv_mul_cancel₀ hz.ne')

theorem density_first_int (hf : Law f) (hk : 1 ≤ k) :
    IntegrableOn (fun a => a * observation f k 1 a) (Ioi 0) := by
  have hu := (transfer_horizontal hf hk (potential_meas hf) hf.first_integrable).1
  have hr := (transfer_residual hf hk measurable_id (gamma_first_int k)).1
  refine (hu.add hr).congr_fun (fun a ha => ?_) measurableSet_Ioi
  have hi : Integrable (fun x => residual f 1 a x * cond f k 1 a x) := by
    apply cond_int_residual hf k a (g := id) (b := (k:ℝ)+1) measurable_id
    intro r
    rw [id, gamma_succ, Real.norm_of_nonneg (mul_nonneg (by positivity) (gamma_nonneg _ _))]
    exact mul_le_of_le_one_right (by positivity) (gamma_le _ _)
  dsimp only [Pi.add_apply, id, avg]
  rw [← add_mul, ← integral_add (cond_int_horizontal hf k a hf.first_integrable) hi]
  simp only [← add_mul, Observation.residual, one_mul, add_sub_cancel,
    integral_const_mul, cond_mass hf hk ha, mul_one]

theorem density_entropy_int (hf : Law f) (hk : 1 ≤ k) :
    IntegrableOn (fun a => observation f k 1 a * Real.log (observation f k 1 a)) (Ioi 0) :=
  int_log_of_first (density_meas hf k) (density_nonneg hf k) (density_le hf k)
    (density_first_int hf hk)

theorem density_entropy_int_univ (hf : Law f) (hk : 1 ≤ k) :
    Integrable (fun a => observation f k 1 a * Real.log (observation f k 1 a)) := by
  have h := density_entropy_int hf hk
  rw [← integrableOn_Ici_iff_integrableOn_Ioi] at h
  refine (h.integrable_indicator measurableSet_Ici).congr (ae_of_all _ fun a => ?_)
  by_cases ha : 0 ≤ a
  · exact indicator_of_mem ha _
  · simp [indicator, ha, density_zero_neg hf k (lt_of_not_ge ha)]

end SharpSlicing.ObservationEnd

end
