-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Growth

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.CubeConvergence

variable {n k : ℕ} {f : Density n}

/-- The section volume divided by the volume of the radius-k cube, for positive k.
Off the positive set of the law the section is empty. -/
def weight (f : Density n) (k : ℕ) : Density n := fun x =>
  if 0 < f x then max (1 + Real.log (f x) / k) 0 ^ k else 0

def mass (f : Density n) (k : ℕ) := ∫ x, weight f k x

def normalized (f : Density n) (k : ℕ) : Density n := fun x => weight f k x / mass f k

theorem weight_measurable (hf : Law f) (k : ℕ) : Measurable (weight f k) :=
  Measurable.ite (measurableSet_lt measurable_const hf.upper.measurable)
    (((measurable_const.add (hf.upper.measurable.log.div_const _)).max
      measurable_const).pow_const k) measurable_const

theorem weight_nonneg (f : Density n) (k : ℕ) (x : Vec n) : 0 ≤ weight f k x := by
  unfold weight
  split
  · exact pow_nonneg (le_max_right _ _) _
  · exact le_rfl

theorem weight_le (hf : Law f) (hk : 1 ≤ k) (x : Vec n) : weight f k x ≤ f x := by
  by_cases hx : 0 < f x
  · rw [weight, ite_eq_left hx]
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hle : max (1 + Real.log (f x) / k) 0 ≤ Real.exp (Real.log (f x) / k) :=
      max_le (by rw [add_comm]; exact Real.add_one_le_exp _) (Real.exp_pos _).le
    refine (pow_le_pow_left₀ (le_max_right _ _) hle k).trans_eq ?_
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hk', Real.exp_log hx]
  · rw [weight, ite_eq_right hx]
    exact hf.nonneg x

theorem tendsto_weight (hf : Law f) (x : Vec n) :
    Tendsto (fun k : ℕ => weight f k x) atTop (𝓝 (f x)) := by
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · simp [weight, ← hx]
  have hlim := Real.tendsto_one_add_div_pow_exp (Real.log (f x))
  rw [Real.exp_log hx] at hlim
  refine hlim.congr' ?_
  have hpos : ∀ᶠ k : ℕ in atTop, -Real.log (f x) < (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hpos, eventually_ge_atTop 1] with k hk hk1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
  have hb : 0 ≤ 1 + Real.log (f x) / k := by
    rw [← neg_le_iff_add_nonneg', le_div_iff₀ hk']
    linarith
  rw [weight, ite_eq_left hx, max_eq_left hb]

theorem weighted_bound (hf : Law f) (hk : 1 ≤ k) (g : Vec n → ℝ) (x : Vec n) :
    ‖g x * weight f k x‖ ≤ ‖g x * f x‖ := by
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (weight_nonneg _ _ _),
    Real.norm_of_nonneg (hf.nonneg _)]
  exact mul_le_mul_of_nonneg_left (weight_le hf hk _) (norm_nonneg _)

theorem integrable_weighted (hf : Law f) (hk : 1 ≤ k) {g : Vec n → ℝ}
    (hm : Measurable g) (hi : Integrable (fun x => g x * f x)) :
    Integrable (fun x => g x * weight f k x) :=
  hi.mono (hm.mul (weight_measurable hf k)).aestronglyMeasurable
    (ae_of_all _ (weighted_bound hf hk g))

/-- Dominated convergence for all integrable tests against the section weights. -/
theorem tendsto_weighted (hf : Law f) {g : Vec n → ℝ}
    (hm : Measurable g) (hi : Integrable (fun x => g x * f x)) :
    Tendsto (fun k => avg (weight f k) g) atTop (𝓝 (avg f g)) := by
  unfold avg
  exact tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x * f x‖)
    (Eventually.of_forall fun k => (hm.mul (weight_measurable hf k)).aestronglyMeasurable)
    ((eventually_ge_atTop 1).mono fun _ hk => ae_of_all _ (weighted_bound hf hk g))
    hi.norm (ae_of_all _ fun x => (tendsto_weight hf x).const_mul (g x))

theorem tendsto_mass (hf : Law f) : Tendsto (mass f) atTop (𝓝 1) := by
  simpa only [avg, one_mul, hf.mass] using!
    tendsto_weighted hf (g := fun _ => 1) measurable_const (by simpa using hf.int)

theorem tendsto_normalized (hf : Law f) {g : Vec n → ℝ}
    (hm : Measurable g) (hi : Integrable (fun x => g x * f x)) :
    Tendsto (fun k => avg (normalized f k) g) atTop (𝓝 (avg f g)) := by
  simpa only [avg, normalized, ← mul_div_assoc, integral_div, div_one] using!
    (tendsto_weighted hf hm hi).div (tendsto_mass hf) one_ne_zero

theorem tendsto_cov_entry (hf : Law f) (i j : Fin n) :
    Tendsto (fun k => cov (normalized f k) i j) atTop (𝓝 (cov f i j)) :=
  tendsto_normalized hf (g := fun x => x i * x j) (by fun_prop) (hf.int_coord_pair i j)

theorem tendsto_cov_det (hf : Law f) :
    Tendsto (fun k => (cov (normalized f k)).det) atTop (𝓝 (cov f).det) := by
  have h : Tendsto (fun k i j => cov (normalized f k) i j) atTop (𝓝 (fun i j => cov f i j)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_cov_entry hf i j
  have hd : Continuous (fun M : Fin n → Fin n → ℝ => (Matrix.of M).det) :=
    (continuous_matrix (fun i j => (continuous_apply j).comp (continuous_apply i))).matrix_det
  exact (hd.tendsto _).comp h

theorem integrable_log (hf : Law f) :
    Integrable (fun x => Real.log (f x) * f x) := by
  simpa only [mul_comm] using hf.integrable_entropy

theorem integrable_log_sq (hf : Law f) :
    Integrable (fun x => Real.log (f x) ^ 2 * f x) := by
  have h := ((hf.int_potential_pow 2).sub (hf.int.const_mul (Real.log (f 0) ^ 2))).add
    ((integrable_log hf).const_mul (2 * Real.log (f 0)))
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, potential]
  ring

theorem tendsto_log (hf : Law f) :
    Tendsto (fun k => avg (normalized f k) (fun x => Real.log (f x))) atTop
      (𝓝 (-entropy f)) := by
  have he : -entropy f = avg f (fun x => Real.log (f x)) := by
    simp only [entropy, neg_neg, avg, mul_comm]
  rw [he]
  exact tendsto_normalized hf hf.upper.measurable.log (integrable_log hf)

theorem tendsto_log_sq (hf : Law f) :
    Tendsto (fun k => avg (normalized f k) (fun x => Real.log (f x) ^ 2)) atTop
      (𝓝 (avg f (fun x => Real.log (f x) ^ 2))) :=
  tendsto_normalized hf (hf.upper.measurable.log.pow_const 2) (integrable_log_sq hf)

theorem integrable_normalized (hf : Law f) (hk : 1 ≤ k) {g : Vec n → ℝ}
    (hm : Measurable g) (hi : Integrable (fun x => g x * f x)) :
    Integrable (fun x => g x * normalized f k x) := by
  simp only [normalized, ← mul_div_assoc]
  exact (integrable_weighted hf hk hm hi).div_const _

/-- The normalized squared half-width averaged over the horizontal marginal.
The polynomial expression is valid on its support even when some sections vanish. -/
def widthRatio (f : Density n) (k : ℕ) :=
  1 + (2 * avg (normalized f k) (fun x => Real.log (f x)) +
    avg (normalized f k) (fun x => Real.log (f x) ^ 2) / k) / k

/-- The first two log moments determine the contribution of all k vertical coordinates. -/
theorem tendsto_widthRatio_pow (hf : Law f) :
    Tendsto (fun k => widthRatio f k ^ k) atTop (𝓝 (Real.exp (-(2 * entropy f)))) := by
  unfold widthRatio
  apply Real.tendsto_one_add_pow_exp_of_tendsto
  have h := ((tendsto_log hf).const_mul 2).add
    ((tendsto_log_sq hf).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero, mul_neg] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [mul_div_cancel₀ _ hk'.ne']

end SharpSlicing.CubeConvergence

end
