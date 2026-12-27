-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Potential

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.Weighted

variable {n : ℕ}

/-! ### Elementary pointwise inequalities for positive-part linear widths -/

/-- Pointwise cubic bound for the positive-part truncation `max (1 - u) 0`. -/
theorem abs_max_one_sub_zero_sub (u : ℝ) :
    |max (1 - u) 0 - (1 - u)| ≤ |u| ^ 3 := by
  rcases le_total 0 (1 - u) with h | h
  · rw [max_eq_left h, sub_self, abs_zero]
    exact pow_nonneg (abs_nonneg u) 3
  · have hu1 : 1 ≤ u := by linarith
    have hu0 : 0 ≤ u := by linarith
    rw [max_eq_right h, zero_sub, neg_sub, abs_of_nonneg (by linarith), abs_of_nonneg hu0]
    have hdecomp : u ^ 3 - (u - 1) = (u - 1) * u ^ 2 + (u - 1) ^ 2 + (u - 1) + 1 := by ring
    have hmul : 0 ≤ (u - 1) * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg u)
    linarith [sq_nonneg (u - 1)]

/-- Pointwise cubic bound comparing `max (1 - u) 0 ^ 3` to `(1 - u) ^ 3`. -/
theorem abs_max_one_sub_zero_pow_three_sub (u : ℝ) :
    |max (1 - u) 0 ^ 3 - (1 - u) ^ 3| ≤ |u| ^ 3 := by
  rcases le_total 0 (1 - u) with h | h
  · rw [max_eq_left h, sub_self, abs_zero]
    exact pow_nonneg (abs_nonneg u) 3
  · have hu1 : 1 ≤ u := by linarith
    have hu0 : 0 ≤ u := by linarith
    rw [max_eq_right h]
    have hsub : (0 : ℝ) ^ 3 - (1 - u) ^ 3 = (u - 1) ^ 3 := by ring
    have hpow_nonneg : 0 ≤ (u - 1) ^ 3 := pow_nonneg (by linarith) 3
    rw [hsub, abs_of_nonneg hpow_nonneg, abs_of_nonneg hu0]
    have hdecomp : u ^ 3 - (u - 1) ^ 3 = 3 * (u - 1) ^ 2 + 3 * (u - 1) + 1 := by ring
    linarith [sq_nonneg (u - 1)]

/-- Pointwise cubic bound comparing `max (1 - u) 0 ^ 3` directly to its degree-2 Taylor
polynomial `1 - 3 * u + 3 * u ^ 2`. -/
theorem abs_max_one_sub_zero_pow_three_sub_quad (u : ℝ) :
    |max (1 - u) 0 ^ 3 - (1 - 3 * u + 3 * u ^ 2)| ≤ |u| ^ 3 := by
  rcases le_total 0 (1 - u) with h | h
  · rw [max_eq_left h]
    have hsub : (1 - u) ^ 3 - (1 - 3 * u + 3 * u ^ 2) = -(u ^ 3) := by ring
    rw [hsub, abs_neg, abs_pow]
  · have hu1 : 1 ≤ u := by linarith
    have hu0 : 0 ≤ u := by linarith
    rw [max_eq_right h]
    have hsub : (0 : ℝ) ^ 3 - (1 - 3 * u + 3 * u ^ 2) =
        -(3 * (u - 1) ^ 2 + 3 * (u - 1) + 1) := by ring
    have hq_nonneg : 0 ≤ 3 * (u - 1) ^ 2 + 3 * (u - 1) + 1 := by
      linarith [sq_nonneg (u - 1)]
    rw [hsub, abs_neg, abs_of_nonneg hq_nonneg, abs_of_nonneg hu0]
    have hdecomp : u ^ 3 - (3 * (u - 1) ^ 2 + 3 * (u - 1) + 1) = (u - 1) ^ 3 := by ring
    have hpow_nonneg : 0 ≤ (u - 1) ^ 3 := pow_nonneg (by linarith) 3
    linarith

/-- Pointwise cubic remainder estimate for `width f s x`. -/
theorem abs_width_sub (f : Density n) (s : ℝ) (x : Vec n) :
    |width f s x - (1 - s * centered f x)| ≤ |s| ^ 3 * |centered f x| ^ 3 := by
  simpa only [width, abs_mul, mul_pow] using abs_max_one_sub_zero_sub (s * centered f x)

/-- Pointwise cubic remainder estimate comparing `width f s x ^ 3` to `(1 - s * centered f x) ^ 3`. -/
theorem abs_width_pow_three_sub (f : Density n) (s : ℝ) (x : Vec n) :
    |width f s x ^ 3 - (1 - s * centered f x) ^ 3| ≤ |s| ^ 3 * |centered f x| ^ 3 := by
  simpa only [width, abs_mul, mul_pow] using
    abs_max_one_sub_zero_pow_three_sub (s * centered f x)

/-- Pointwise cubic remainder estimate comparing `width f s x ^ 3` to its quadratic expansion in `s`. -/
theorem abs_width_pow_three_sub_quad (f : Density n) (s : ℝ) (x : Vec n) :
    |width f s x ^ 3 - (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2)| ≤
      |s| ^ 3 * |centered f x| ^ 3 := by
  have heq : 1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2 =
      1 - 3 * (s * centered f x) + 3 * (s * centered f x) ^ 2 := by ring
  rw [heq]
  simpa only [width, abs_mul, mul_pow] using
    abs_max_one_sub_zero_pow_three_sub_quad (s * centered f x)

/-! ### Measurability and integrability deduced from `Law f` and moment hypotheses -/

/-- The centered potential `centered f` is measurable whenever `Law f`. -/
theorem measurable_centered {f : Density n} (hf : Law f) : Measurable (centered f) :=
  (Real.measurable_log.comp hf.upper.measurable).neg.sub_const (entropy f)

/-- The truncated width `width f s` is measurable whenever `Law f`. -/
theorem measurable_width {f : Density n} (hf : Law f) (s : ℝ) : Measurable (width f s) :=
  (measurable_const.sub (measurable_const.mul (measurable_centered hf))).max measurable_const

/-- Signed polynomial moments of `centered f` are integrable under `f`. -/
theorem integrable_centered_pow_mul {f : Density n} (hf : Law f)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) (k : ℕ) :
    Integrable (fun x => centered f x ^ k * f x) := by
  refine (hpoly k).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (((measurable_centered hf).pow_const k).mul hf.upper.measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hf.nonneg x)]

/-- `centered f` is integrable under `f` assuming `Law f` and polynomial moments. -/
theorem integrable_centered_mul {f : Density n} (hf : Law f)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) :
    Integrable (fun x => centered f x * f x) := by
  simpa using integrable_centered_pow_mul hf hpoly 1

/-- For an a.e. strongly measurable observable `Y` with `|Y|` integrable under `f`,
`Y` itself is integrable under `f`. -/
theorem integrable_mul_of_aestronglyMeasurable {f : Density n} (hf : Law f)
    {Y : Vec n → ℝ} (hY_meas : AEStronglyMeasurable Y volume)
    (hY_abs : Integrable (fun x => |Y x| * f x)) :
    Integrable (fun x => Y x * f x) := by
  refine hY_abs.mono' (hY_meas.mul hf.upper.measurable.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x)]

/-- For an observable `Y` integrable under `f` with `|Y| * |centered f|` integrable under `f`,
the signed product `Y * centered f` is integrable under `f` without extra measurability assumptions. -/
theorem integrable_mul_centered_mul {f : Density n} (hf : Law f) {Y : Vec n → ℝ}
    (hY : Integrable (fun x => Y x * f x))
    (hYW1 : Integrable (fun x => |Y x| * |centered f x| * f x)) :
    Integrable (fun x => Y x * centered f x * f x) := by
  have hmeas : AEStronglyMeasurable (fun x => Y x * centered f x * f x) volume := by
    have heq : (fun x => Y x * centered f x * f x) =
        fun x => (Y x * f x) * centered f x := by
      ext x; ring
    rw [heq]
    exact hY.aestronglyMeasurable.mul (measurable_centered hf).aestronglyMeasurable
  refine hYW1.mono' hmeas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf.nonneg x)]

/-- Integrability of the weighted width remainder `Y x * (width f s x - (1 - s * centered f x)) * f x`. -/
theorem integrable_mul_width_sub_mul {f : Density n} (hf : Law f) {Y : Vec n → ℝ}
    (hY : Integrable (fun x => Y x * f x))
    (hYW3 : Integrable (fun x => |Y x| * |centered f x| ^ 3 * f x)) (s : ℝ) :
    Integrable (fun x => Y x * (width f s x - (1 - s * centered f x)) * f x) := by
  have hrem_meas : Measurable (fun x => width f s x - (1 - s * centered f x)) :=
    (measurable_width hf s).sub (measurable_const.sub (measurable_const.mul (measurable_centered hf)))
  have hmeas :
      AEStronglyMeasurable (fun x => Y x * (width f s x - (1 - s * centered f x)) * f x) volume := by
    have heq : (fun x => Y x * (width f s x - (1 - s * centered f x)) * f x) =
        fun x => (Y x * f x) * (width f s x - (1 - s * centered f x)) := by
      ext x; ring
    rw [heq]
    exact hY.aestronglyMeasurable.mul hrem_meas.aestronglyMeasurable
  refine (hYW3.const_mul (|s| ^ 3)).mono' hmeas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf.nonneg x)]
  calc |Y x| * |width f s x - (1 - s * centered f x)| * f x
      ≤ |Y x| * (|s| ^ 3 * |centered f x| ^ 3) * f x := by
        refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg x)
        exact mul_le_mul_of_nonneg_left (abs_width_sub f s x) (abs_nonneg (Y x))
    _ = |s| ^ 3 * (|Y x| * |centered f x| ^ 3 * f x) := by ring

/-- Integrability of `Y x * width f s x` under `f`. -/
theorem integrable_mul_width_mul {f : Density n} (hf : Law f) {Y : Vec n → ℝ}
    (hY : Integrable (fun x => Y x * f x))
    (hYW1 : Integrable (fun x => |Y x| * |centered f x| * f x))
    (hYW3 : Integrable (fun x => |Y x| * |centered f x| ^ 3 * f x)) (s : ℝ) :
    Integrable (fun x => Y x * width f s x * f x) := by
  have hlin : Integrable (fun x => Y x * f x - s * (Y x * centered f x * f x)) :=
    hY.sub ((integrable_mul_centered_mul hf hY hYW1).const_mul s)
  have hrem := integrable_mul_width_sub_mul hf hY hYW3 s
  have heq : (fun x => Y x * width f s x * f x) =
      fun x => (Y x * f x - s * (Y x * centered f x * f x)) +
        Y x * (width f s x - (1 - s * centered f x)) * f x := by
    ext x; ring
  rw [heq]
  exact hlin.add hrem

/-- Integrability of `width f s` under `f`. -/
theorem integrable_width_mul {f : Density n} (hf : Law f)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) (s : ℝ) :
    Integrable (fun x => width f s x * f x) := by
  have hY : Integrable (fun x => (1 : ℝ) * f x) := by simpa using hf.int
  have h1 : Integrable (fun x => |(1 : ℝ)| * |centered f x| * f x) := by simpa using hpoly 1
  have h3 : Integrable (fun x => |(1 : ℝ)| * |centered f x| ^ 3 * f x) := by simpa using hpoly 3
  simpa using integrable_mul_width_mul hf hY h1 h3 s

/-- Integrability of `centered f x * width f s x` under `f`. -/
theorem integrable_centered_mul_width_mul {f : Density n} (hf : Law f)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) (s : ℝ) :
    Integrable (fun x => centered f x * width f s x * f x) := by
  have hY : Integrable (fun x => centered f x * f x) := integrable_centered_mul hf hpoly
  have h1 : Integrable (fun x => |centered f x| * |centered f x| * f x) := by
    simpa [sq] using hpoly 2
  have h3 : Integrable (fun x => |centered f x| * |centered f x| ^ 3 * f x) := by
    have heq : (fun x => |centered f x| * |centered f x| ^ 3 * f x) =
        fun x => |centered f x| ^ 4 * f x := by
      ext x; ring
    rw [heq]
    exact hpoly 4
  exact integrable_mul_width_mul hf hY h1 h3 s

/-- Integrability of the cubic width remainder
`(width f s x ^ 3 - (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2)) * f x`. -/
theorem integrable_width_pow_three_sub_quad_mul {f : Density n} (hf : Law f)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) (s : ℝ) :
    Integrable (fun x =>
      (width f s x ^ 3 - (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2)) * f x) := by
  have hW := measurable_centered hf
  have hq_meas : Measurable (fun x =>
      (width f s x ^ 3 - (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2)) * f x) :=
    (((measurable_width hf s).pow_const 3).sub
      ((measurable_const.sub (measurable_const.mul hW)).add
        (measurable_const.mul (hW.pow_const 2)))).mul hf.upper.measurable
  refine ((hpoly 3).const_mul (|s| ^ 3)).mono' hq_meas.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x)]
  calc |width f s x ^ 3 - (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2)| * f x
      ≤ (|s| ^ 3 * |centered f x| ^ 3) * f x :=
        mul_le_mul_of_nonneg_right (abs_width_pow_three_sub_quad f s x) (hf.nonneg x)
    _ = |s| ^ 3 * (|centered f x| ^ 3 * f x) := by ring

/-- Integrability of `width f s x ^ 3` under `f`. -/
theorem integrable_width_pow_three_mul {f : Density n} (hf : Law f)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) (s : ℝ) :
    Integrable (fun x => width f s x ^ 3 * f x) := by
  have hquad : Integrable (fun x =>
      (f x - (3 * s) * (centered f x * f x)) +
        (3 * s ^ 2) * (centered f x ^ 2 * f x)) :=
    (hf.int.sub ((integrable_centered_mul hf hpoly).const_mul (3 * s))).add
      ((integrable_centered_pow_mul hf hpoly 2).const_mul (3 * s ^ 2))
  have hrem := integrable_width_pow_three_sub_quad_mul hf hpoly s
  have heq : (fun x => width f s x ^ 3 * f x) =
      fun x => ((f x - (3 * s) * (centered f x * f x)) +
        (3 * s ^ 2) * (centered f x ^ 2 * f x)) +
        (width f s x ^ 3 - (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2)) * f x := by
    ext x; ring
  rw [heq]
  exact hquad.add hrem

/-! ### Quantitative `O(|s|^3)` bounds on expectations -/

/-- Quantitative `O(|s|^3)` remainder bound for `avg f (fun x => Y x * width f s x)`. -/
theorem abs_avg_mul_width_sub {f : Density n} (hf : Law f) {Y : Vec n → ℝ}
    (hY : Integrable (fun x => Y x * f x))
    (hYW1 : Integrable (fun x => |Y x| * |centered f x| * f x))
    (hYW3 : Integrable (fun x => |Y x| * |centered f x| ^ 3 * f x)) (s : ℝ) :
    |avg f (fun x => Y x * width f s x) - avg f Y +
      s * avg f (fun x => Y x * centered f x)| ≤
      |s| ^ 3 * avg f (fun x => |Y x| * |centered f x| ^ 3) := by
  unfold avg
  have h1 := integrable_mul_width_mul hf hY hYW1 hYW3 s
  have h3 := integrable_mul_centered_mul hf hY hYW1
  have h3s := h3.const_mul s
  have hrem := integrable_mul_width_sub_mul hf hY hYW3 s
  have h12 : Integrable (fun x => Y x * width f s x * f x - Y x * f x) := h1.sub hY
  have hint_eq :
      (∫ x, Y x * width f s x * f x) - (∫ x, Y x * f x) +
        s * (∫ x, Y x * centered f x * f x) =
      ∫ x, Y x * (width f s x - (1 - s * centered f x)) * f x := by
    rw [← integral_const_mul, ← integral_sub h1 hY, ← integral_add h12 h3s]
    congr 1
    ext x
    ring
  rw [hint_eq, ← Real.norm_eq_abs]
  calc ‖∫ x, Y x * (width f s x - (1 - s * centered f x)) * f x‖
      ≤ ∫ x, ‖Y x * (width f s x - (1 - s * centered f x)) * f x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, |s| ^ 3 * (|Y x| * |centered f x| ^ 3 * f x) := by
        refine integral_mono hrem.norm (hYW3.const_mul (|s| ^ 3)) fun x => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf.nonneg x)]
        calc |Y x| * |width f s x - (1 - s * centered f x)| * f x
            ≤ |Y x| * (|s| ^ 3 * |centered f x| ^ 3) * f x := by
              refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg x)
              exact mul_le_mul_of_nonneg_left (abs_width_sub f s x) (abs_nonneg (Y x))
          _ = |s| ^ 3 * (|Y x| * |centered f x| ^ 3 * f x) := by ring
    _ = |s| ^ 3 * ∫ x, |Y x| * |centered f x| ^ 3 * f x := integral_const_mul _ _

/-- Quantitative `O(|s|^3)` bound for `avg f (width f s) - 1`. -/
theorem abs_avg_width_sub_one {f : Density n} (hf : Law f)
    (hmean : avg f (centered f) = 0)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) (s : ℝ) :
    |avg f (width f s) - 1| ≤ |s| ^ 3 * avg f (fun x => |centered f x| ^ 3) := by
  have hY : Integrable (fun x => (1 : ℝ) * f x) := by simpa using hf.int
  have h1 : Integrable (fun x => |(1 : ℝ)| * |centered f x| * f x) := by simpa using hpoly 1
  have h3 : Integrable (fun x => |(1 : ℝ)| * |centered f x| ^ 3 * f x) := by simpa using hpoly 3
  have hbound := abs_avg_mul_width_sub hf hY h1 h3 s
  have havg1 : avg f (fun _ => (1 : ℝ)) = 1 := by
    simpa [avg] using hf.mass
  have havgW : avg f (fun x => (1 : ℝ) * centered f x) = 0 := by
    simpa [avg] using hmean
  have havg_w : avg f (fun x => (1 : ℝ) * width f s x) = avg f (width f s) := by
    simp [avg]
  have havg_abs : avg f (fun x => |(1 : ℝ)| * |centered f x| ^ 3) =
      avg f (fun x => |centered f x| ^ 3) := by
    simp [avg]
  rw [havg1, havgW, havg_w, havg_abs, mul_zero, add_zero] at hbound
  exact hbound

/-- Quantitative `O(|s|^3)` bound for `avg f (fun x => centered f x * width f s x) + s * v`. -/
theorem abs_avg_centered_mul_width_add {f : Density n} (hf : Law f)
    (hmean : avg f (centered f) = 0)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) (s : ℝ) :
    |avg f (fun x => centered f x * width f s x) +
      s * avg f (fun x => centered f x ^ 2)| ≤
      |s| ^ 3 * avg f (fun x => |centered f x| ^ 4) := by
  have hY : Integrable (fun x => centered f x * f x) := integrable_centered_mul hf hpoly
  have h1 : Integrable (fun x => |centered f x| * |centered f x| * f x) := by
    simpa [sq] using hpoly 2
  have h3 : Integrable (fun x => |centered f x| * |centered f x| ^ 3 * f x) := by
    have heq : (fun x => |centered f x| * |centered f x| ^ 3 * f x) =
        fun x => |centered f x| ^ 4 * f x := by
      ext x; ring
    rw [heq]
    exact hpoly 4
  have hbound := abs_avg_mul_width_sub hf hY h1 h3 s
  have hsq : avg f (fun x => centered f x * centered f x) =
      avg f (fun x => centered f x ^ 2) := by
    congr 1; ext x; ring
  have habs4 : avg f (fun x => |centered f x| * |centered f x| ^ 3) =
      avg f (fun x => |centered f x| ^ 4) := by
    congr 1; ext x; ring
  rw [hmean, sub_zero, hsq, habs4] at hbound
  exact hbound

/-- Quantitative `O(|s|^3)` bound for `avg f (fun x => width f s x ^ 3)`. -/
theorem abs_avg_width_pow_three_sub {f : Density n} (hf : Law f)
    (hmean : avg f (centered f) = 0)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) (s : ℝ) :
    |avg f (fun x => width f s x ^ 3) -
      (1 + 3 * s ^ 2 * avg f (fun x => centered f x ^ 2))| ≤
      |s| ^ 3 * avg f (fun x => |centered f x| ^ 3) := by
  have hw3 := integrable_width_pow_three_mul hf hpoly s
  have hW1 := integrable_centered_mul hf hpoly
  have hW2 := integrable_centered_pow_mul hf hpoly 2
  have hrem := integrable_width_pow_three_sub_quad_mul hf hpoly s
  have hquad_int : Integrable (fun x =>
      (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2) * f x) := by
    have heq : (fun x => (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2) * f x) =
        fun x => (f x - (3 * s) * (centered f x * f x)) +
          (3 * s ^ 2) * (centered f x ^ 2 * f x) := by
      ext x; ring
    rw [heq]
    exact (hf.int.sub (hW1.const_mul (3 * s))).add (hW2.const_mul (3 * s ^ 2))
  have hquad_val :
      (∫ x, (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2) * f x) =
        1 + 3 * s ^ 2 * avg f (fun x => centered f x ^ 2) := by
    have heq : (fun x => (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2) * f x) =
        fun x => (f x - (3 * s) * (centered f x * f x)) +
          (3 * s ^ 2) * (centered f x ^ 2 * f x) := by
      ext x; ring
    have hsub1 : Integrable (fun x => f x - (3 * s) * (centered f x * f x)) :=
      hf.int.sub (hW1.const_mul (3 * s))
    rw [heq, integral_add hsub1 (hW2.const_mul (3 * s ^ 2)),
      integral_sub hf.int (hW1.const_mul (3 * s)), integral_const_mul, integral_const_mul,
      hf.mass]
    have hmean' : (∫ x, centered f x * f x) = 0 := hmean
    rw [hmean', mul_zero, sub_zero]
    rfl
  unfold avg at *
  rw [← hquad_val, ← integral_sub hw3 hquad_int]
  have hsub_eq :
      (∫ x, (width f s x ^ 3 * f x -
        (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2) * f x)) =
      ∫ x, (width f s x ^ 3 -
        (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2)) * f x := by
    congr 1; ext x; ring
  rw [hsub_eq, ← Real.norm_eq_abs]
  calc ‖∫ x, (width f s x ^ 3 -
        (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2)) * f x‖
      ≤ ∫ x, ‖(width f s x ^ 3 -
          (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2)) * f x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, |s| ^ 3 * (|centered f x| ^ 3 * f x) := by
        refine integral_mono hrem.norm ((hpoly 3).const_mul (|s| ^ 3)) fun x => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x)]
        calc |width f s x ^ 3 -
              (1 - 3 * s * centered f x + 3 * s ^ 2 * centered f x ^ 2)| * f x
            ≤ (|s| ^ 3 * |centered f x| ^ 3) * f x :=
              mul_le_mul_of_nonneg_right (abs_width_pow_three_sub_quad f s x) (hf.nonneg x)
          _ = |s| ^ 3 * (|centered f x| ^ 3 * f x) := by ring
    _ = |s| ^ 3 * ∫ x, |centered f x| ^ 3 * f x := integral_const_mul _ _

/-! ### Section 5 `Tendsto` estimates at `𝓝[>] (0 : ℝ)` -/

/-- General `O(s^3)`-to-`o(s^2)` limit helper at `𝓝[>] (0 : ℝ)`. -/
theorem tendsto_div_sq_nhdsGT_zero_of_abs_le_cube {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ s : ℝ, 0 < s → |g s| ≤ s ^ 3 * C) :
    Tendsto (fun s => g s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ => s * C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => s * C) (𝓝 0) (𝓝 (0 * C)) :=
      (continuous_id'.mul continuous_const).tendsto (0 : ℝ)
    rw [zero_mul] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hs)]
  calc |g s| / s ^ 2 ≤ (s ^ 3 * C) / s ^ 2 :=
        div_le_div_of_nonneg_right (hg s hs) (sq_nonneg s)
    _ = s * C := by
        have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs)
        have hmul : s ^ 3 * C = (s * C) * s ^ 2 := by ring
        rw [hmul, mul_div_cancel_right₀ _ hs2]

/-- `(avg f (width f s) - 1) / s ^ 2 → 0` as `s → 0⁺`. -/
theorem tendsto_avg_width_sub_one_div_sq {f : Density n} (hf : Law f)
    (hmean : avg f (centered f) = 0)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) :
    Tendsto (fun s => (avg f (width f s) - 1) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_div_sq_nhdsGT_zero_of_abs_le_cube fun s hs => by
    simpa only [abs_of_pos hs] using abs_avg_width_sub_one hf hmean hpoly s

/-- `(avg f (fun x => width f s x ^ 3) - 1) / s ^ 2 → 3 * v` as `s → 0⁺`,
where `v = avg f (fun x => centered f x ^ 2)`. -/
theorem tendsto_avg_width_pow_three_sub_one_div_sq {f : Density n} (hf : Law f)
    (hmean : avg f (centered f) = 0)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) :
    Tendsto (fun s => (avg f (fun x => width f s x ^ 3) - 1) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (3 * avg f (fun x => centered f x ^ 2))) := by
  let v := avg f (fun x => centered f x ^ 2)
  have hrem : Tendsto
      (fun s => (avg f (fun x => width f s x ^ 3) - (1 + 3 * s ^ 2 * v)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_div_sq_nhdsGT_zero_of_abs_le_cube fun s hs => by
      simpa only [abs_of_pos hs] using abs_avg_width_pow_three_sub hf hmean hpoly s
  have hsum : Tendsto
      (fun s => (avg f (fun x => width f s x ^ 3) - (1 + 3 * s ^ 2 * v)) / s ^ 2 + 3 * v)
      (𝓝[>] (0 : ℝ)) (𝓝 (3 * v)) := by
    simpa only [zero_add] using hrem.add tendsto_const_nhds
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs)
  field_simp
  ring

/-- `(avg f (fun x => centered f x * width f s x) + s * v) / s ^ 2 → 0` as `s → 0⁺`,
where `v = avg f (fun x => centered f x ^ 2)`. -/
theorem tendsto_avg_centered_mul_width_add_div_sq {f : Density n} (hf : Law f)
    (hmean : avg f (centered f) = 0)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) :
    Tendsto
      (fun s => (avg f (fun x => centered f x * width f s x) +
        s * avg f (fun x => centered f x ^ 2)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_div_sq_nhdsGT_zero_of_abs_le_cube fun s hs => by
    simpa only [abs_of_pos hs] using abs_avg_centered_mul_width_add hf hmean hpoly s

/-- Observable expansion `(avg f (fun x => Y x * width f s x) - avg f Y + s * avg f (Y * W)) / s ^ 2 → 0`
at `𝓝[>] (0 : ℝ)`, using only integrability of `Y` and its first and third mixed moments with `|W|`. -/
theorem tendsto_avg_mul_width_sub_div_sq_of_moments {f : Density n} (hf : Law f)
    {Y : Vec n → ℝ} (hY : Integrable (fun x => Y x * f x))
    (hYW1 : Integrable (fun x => |Y x| * |centered f x| * f x))
    (hYW3 : Integrable (fun x => |Y x| * |centered f x| ^ 3 * f x)) :
    Tendsto
      (fun s => (avg f (fun x => Y x * width f s x) - avg f Y +
        s * avg f (fun x => Y x * centered f x)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_div_sq_nhdsGT_zero_of_abs_le_cube fun s hs => by
    simpa only [abs_of_pos hs] using abs_avg_mul_width_sub hf hY hYW1 hYW3 s

/-- Observable expansion `(avg f (fun x => Y x * width f s x) - avg f Y + s * avg f (Y * W)) / s ^ 2 → 0`
at `𝓝[>] (0 : ℝ)` for an integrable observable `Y` with all moments `|Y| * |centered f|^k` integrable
under `f`. -/
theorem tendsto_avg_mul_width_sub_div_sq {f : Density n} (hf : Law f)
    {Y : Vec n → ℝ} (hY : Integrable (fun x => Y x * f x))
    (hmix : ∀ k : ℕ, Integrable (fun x => |Y x| * |centered f x| ^ k * f x)) :
    Tendsto
      (fun s => (avg f (fun x => Y x * width f s x) - avg f Y +
        s * avg f (fun x => Y x * centered f x)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Integrable (fun x => |Y x| * |centered f x| * f x) := by
    simpa using hmix 1
  exact tendsto_avg_mul_width_sub_div_sq_of_moments hf hY h1 (hmix 3)

/-- Observable expansion `(avg f (fun x => Y x * width f s x) - avg f Y + s * avg f (Y * W)) / s ^ 2 → 0`
at `𝓝[>] (0 : ℝ)` for an integrable observable `Y` with all bivariate mixed moments
`|Y|^j * |centered f|^k` integrable under `f`. -/
theorem tendsto_avg_mul_width_sub_div_sq_of_mixed {f : Density n} (hf : Law f)
    {Y : Vec n → ℝ} (hY : Integrable (fun x => Y x * f x))
    (hmix : ∀ j k : ℕ, Integrable (fun x => |Y x| ^ j * |centered f x| ^ k * f x)) :
    Tendsto
      (fun s => (avg f (fun x => Y x * width f s x) - avg f Y +
        s * avg f (fun x => Y x * centered f x)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_avg_mul_width_sub_div_sq hf hY fun k => ?_
  simpa using hmix 1 k

/-- Observable expansion `(avg f (fun x => Y x * width f s x) - avg f Y + s * avg f (Y * W)) / s ^ 2 → 0`
at `𝓝[>] (0 : ℝ)` for an a.e. strongly measurable observable `Y` with all moments
`|Y| * |centered f|^k` integrable under `f` (deducing `Integrable (Y * f)` from `k = 0`). -/
theorem tendsto_avg_mul_width_sub_div_sq_of_aestronglyMeasurable {f : Density n} (hf : Law f)
    {Y : Vec n → ℝ} (hY_meas : AEStronglyMeasurable Y volume)
    (hmix : ∀ k : ℕ, Integrable (fun x => |Y x| * |centered f x| ^ k * f x)) :
    Tendsto
      (fun s => (avg f (fun x => Y x * width f s x) - avg f Y +
        s * avg f (fun x => Y x * centered f x)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : Integrable (fun x => |Y x| * f x) := by simpa using hmix 0
  exact tendsto_avg_mul_width_sub_div_sq hf
    (integrable_mul_of_aestronglyMeasurable hf hY_meas h0) hmix

/-! ### Normalized and logarithmic Section 5 corollaries -/

/-- Helper: if `(u s - 1) / s ^ 2 → L` as `s → 0⁺`, then `u s → 1` as `s → 0⁺`. -/
theorem tendsto_one_of_sub_one_div_sq {u : ℝ → ℝ} {L : ℝ}
    (hu : Tendsto (fun s => (u s - 1) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hs2 : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) :=
      (continuous_pow 2).tendsto (0 : ℝ)
    have hz : (0 : ℝ) ^ 2 = 0 := by ring
    rw [hz] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  have hprod : Tendsto (fun s => ((u s - 1) / s ^ 2) * s ^ 2 + 1) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (hu.mul hs2).add tendsto_const_nhds
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hne : s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs)
  rw [div_mul_cancel₀ _ hne, sub_add_cancel]

/-- Helper: if `(u s - 1) / s ^ 2 → L` as `s → 0⁺`, then `Real.log (u s) / s ^ 2 → L` as `s → 0⁺`. -/
theorem tendsto_log_div_sq_of_sub_one_div_sq {u : ℝ → ℝ} {L : ℝ}
    (hu : Tendsto (fun s => (u s - 1) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun s => Real.log (u s) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hu1 : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_one_of_sub_one_div_sq hu
  have hu_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < u s :=
    hu1.eventually (Ioi_mem_nhds zero_lt_one)
  have hlow_lim : Tendsto (fun s => ((u s - 1) / s ^ 2) * (u s)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa using hu.mul (hu1.inv₀ one_ne_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hu_pos] with s (hs : 0 < s) (hus : 0 < u s)
    have hlog_inv : Real.log (u s)⁻¹ ≤ (u s)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hus)
    rw [Real.log_inv] at hlog_inv
    have hlow : (u s - 1) * (u s)⁻¹ ≤ Real.log (u s) := by
      have h1 : 1 - (u s)⁻¹ = (u s - 1) * (u s)⁻¹ := by
        have hne : u s ≠ 0 := ne_of_gt hus
        field_simp
      linarith
    calc ((u s - 1) / s ^ 2) * (u s)⁻¹
        = ((u s - 1) * (u s)⁻¹) / s ^ 2 := by ring
      _ ≤ Real.log (u s) / s ^ 2 :=
          div_le_div_of_nonneg_right hlow (sq_nonneg s)
  · filter_upwards [self_mem_nhdsWithin, hu_pos] with s (_ : 0 < s) (hus : 0 < u s)
    exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hus) (sq_nonneg s)

/-- `avg f (width f s) → 1` as `s → 0⁺`. -/
theorem tendsto_avg_width {f : Density n} (hf : Law f)
    (hmean : avg f (centered f) = 0)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) :
    Tendsto (fun s => avg f (width f s)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  tendsto_one_of_sub_one_div_sq (tendsto_avg_width_sub_one_div_sq hf hmean hpoly)

/-- `0 < avg f (width f s)` eventually for small `s > 0`. -/
theorem eventually_avg_width_pos {f : Density n} (hf : Law f)
    (hmean : avg f (centered f) = 0)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < avg f (width f s) :=
  (tendsto_avg_width hf hmean hpoly).eventually (Ioi_mem_nhds zero_lt_one)

/-- `avg f (fun x => width f s x ^ 3) → 1` as `s → 0⁺`. -/
theorem tendsto_avg_width_pow_three {f : Density n} (hf : Law f)
    (hmean : avg f (centered f) = 0)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) :
    Tendsto (fun s => avg f (fun x => width f s x ^ 3)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  tendsto_one_of_sub_one_div_sq (tendsto_avg_width_pow_three_sub_one_div_sq hf hmean hpoly)

/-- `Real.log (avg f (width f s)) / s ^ 2 → 0` as `s → 0⁺`. -/
theorem tendsto_log_avg_width_div_sq {f : Density n} (hf : Law f)
    (hmean : avg f (centered f) = 0)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) :
    Tendsto (fun s => Real.log (avg f (width f s)) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_log_div_sq_of_sub_one_div_sq (tendsto_avg_width_sub_one_div_sq hf hmean hpoly)

/-- `Real.log (avg f (fun x => width f s x ^ 3)) / s ^ 2 → 3 * v` as `s → 0⁺`. -/
theorem tendsto_log_avg_width_pow_three_div_sq {f : Density n} (hf : Law f)
    (hmean : avg f (centered f) = 0)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) :
    Tendsto (fun s => Real.log (avg f (fun x => width f s x ^ 3)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (3 * avg f (fun x => centered f x ^ 2))) :=
  tendsto_log_div_sq_of_sub_one_div_sq (tendsto_avg_width_pow_three_sub_one_div_sq hf hmean hpoly)

/-- Normalized observable expansion
`(avg f (Y * width f s) / avg f (width f s) - avg f Y + s * avg f (Y * centered f)) / s ^ 2 → 0`
as `s → 0⁺`. -/
theorem tendsto_normalized_avg_mul_width_sub_div_sq {f : Density n} (hf : Law f)
    (hmean : avg f (centered f) = 0)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x))
    {Y : Vec n → ℝ} (hY : Integrable (fun x => Y x * f x))
    (hmix : ∀ k : ℕ, Integrable (fun x => |Y x| * |centered f x| ^ k * f x)) :
    Tendsto
      (fun s => (avg f (fun x => Y x * width f s x) / avg f (width f s) - avg f Y +
        s * avg f (fun x => Y x * centered f x)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnum := tendsto_avg_mul_width_sub_div_sq hf hY hmix
  have hden1 := tendsto_avg_width hf hmean hpoly
  have hden_err := tendsto_avg_width_sub_one_div_sq hf hmean hpoly
  have hs0 : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
  have hlin : Tendsto
      (fun s : ℝ => avg f Y - s * avg f (fun x => Y x * centered f x))
      (𝓝[>] (0 : ℝ)) (𝓝 (avg f Y)) := by
    simpa using tendsto_const_nhds.sub (hs0.mul tendsto_const_nhds)
  have hcomb : Tendsto
      (fun s => ((avg f (fun x => Y x * width f s x) - avg f Y +
          s * avg f (fun x => Y x * centered f x)) / s ^ 2 -
        (avg f Y - s * avg f (fun x => Y x * centered f x)) *
          ((avg f (width f s) - 1) / s ^ 2)) * (avg f (width f s))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hnum.sub (hlin.mul hden_err)).mul (hden1.inv₀ one_ne_zero)
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_avg_width_pos hf hmean hpoly] with
    s (hs : 0 < s) (hw : 0 < avg f (width f s))
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs)
  have hw0 : avg f (width f s) ≠ 0 := ne_of_gt hw
  field_simp
  ring

/-- Normalized centered-width expansion
`(avg f (centered f * width f s) / avg f (width f s) + s * v) / s ^ 2 → 0` as `s → 0⁺`. -/
theorem tendsto_normalized_avg_centered_mul_width_add_div_sq {f : Density n} (hf : Law f)
    (hmean : avg f (centered f) = 0)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) :
    Tendsto
      (fun s => (avg f (fun x => centered f x * width f s x) / avg f (width f s) +
        s * avg f (fun x => centered f x ^ 2)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hY : Integrable (fun x => centered f x * f x) := integrable_centered_mul hf hpoly
  have hmix : ∀ k : ℕ, Integrable (fun x => |centered f x| * |centered f x| ^ k * f x) := by
    intro k
    have heq : (fun x => |centered f x| * |centered f x| ^ k * f x) =
        fun x => |centered f x| ^ (k + 1) * f x := by
      ext x; ring
    rw [heq]
    exact hpoly (k + 1)
  have h := tendsto_normalized_avg_mul_width_sub_div_sq hf hmean hpoly hY hmix
  have hsq : avg f (fun x => centered f x * centered f x) =
      avg f (fun x => centered f x ^ 2) := by
    congr 1; ext x; ring
  simpa only [hmean, sub_zero, hsq] using h

/-- Combined Section 5 scalar contribution to `Φ(g_s) - Φ(f)`:
`((log E[b_s^3] - 3 log E[b_s] - 2 E[W b_s] / E[b_s]) - 2 s v) / s^2 → 3 v` as `s → 0⁺`. -/
theorem tendsto_scalar_phi_diff_div_sq {f : Density n} (hf : Law f)
    (hmean : avg f (centered f) = 0)
    (hpoly : ∀ k : ℕ, Integrable (fun x => |centered f x| ^ k * f x)) :
    Tendsto
      (fun s => ((Real.log (avg f (fun x => width f s x ^ 3)) -
          3 * Real.log (avg f (width f s)) -
          2 * (avg f (fun x => centered f x * width f s x) / avg f (width f s))) -
        2 * s * avg f (fun x => centered f x ^ 2)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (3 * avg f (fun x => centered f x ^ 2))) := by
  let v := avg f (fun x => centered f x ^ 2)
  have h1 := tendsto_log_avg_width_pow_three_div_sq hf hmean hpoly
  have h2 := (tendsto_log_avg_width_div_sq hf hmean hpoly).const_mul 3
  have h3 := (tendsto_normalized_avg_centered_mul_width_add_div_sq hf hmean hpoly).const_mul 2
  have hcomb : Tendsto
      (fun s => Real.log (avg f (fun x => width f s x ^ 3)) / s ^ 2 -
        3 * (Real.log (avg f (width f s)) / s ^ 2) -
        2 * ((avg f (fun x => centered f x * width f s x) / avg f (width f s) + s * v) / s ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (3 * v)) := by
    simpa using (h1.sub h2).sub h3
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs)
  field_simp
  ring

end SharpSlicing.Weighted

end
