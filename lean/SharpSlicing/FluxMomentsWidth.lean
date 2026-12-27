-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FluxMomentsScore

@[expose] public section
noncomputable section

namespace SharpSlicing.FluxMoments

open MeasureTheory Filter Set Observation WidthMoments
open scoped Topology Matrix.Norms.Elementwise

variable {n k : ℕ} {f : Density n} {t a : ℝ}

/-! Eliminate the potential and inverse residual in the score and flux
using the normalized width. All identities with an inverse residual are
justified on the positive set of the conditional law. -/

private theorem avg_scale (g : Density n) (c : ℝ) (v : Vec n → ℝ) :
    avg g (fun x => c * v x) = c * avg g v := by
  simp only [avg, mul_assoc, integral_const_mul]

private theorem avg_sub {g : Density n} {u v : Vec n → ℝ}
    (hu : Integrable (fun x => u x * g x)) (hv : Integrable (fun x => v x * g x)) :
    avg g (fun x => u x - v x) = avg g u - avg g v := by
  simp only [avg, sub_mul, integral_sub hu hv]

private theorem avg_const {g : Density n} (hg : Law g) (c : ℝ) :
    avg g (fun _ => c) = c := by rw [avg, integral_const_mul, hg.mass, mul_one]

private theorem avg_affine {g : Density n} {v : Vec n → ℝ} (hg : Law g)
    (hv : Integrable (fun x => v x * g x)) (c d : ℝ) :
    avg g (fun x => c - d * v x) = c - d * avg g v := by
  rw [avg_sub (u := fun _ => c) (v := fun x => d * v x) (hg.int.const_mul c)
    (by simpa only [mul_assoc] using hv.const_mul d), avg_const hg, avg_scale]

theorem widthMean_eq (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    widthMean f k t a = a - t * avg (Observation.cond f k t a) (potential f) :=
  avg_affine (cond_law hf hk ht ht' ha) (integrable_regular hf hk ht ha (regular_potential f)) a t

theorem residual_eq_mean_mul (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) (x : Vec n) :
    residual f t a x = widthMean f k t a * normWidth f k t a x :=
  (mul_div_cancel₀ _ (widthMean_pos hf hk ht ha).ne').symm

private theorem int_w (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    Integrable (fun x => normWidth f k t a x * Observation.cond f k t a x) :=
  integrable_normWidth_test hf hk ht ha (fun w => w) (fun w => w * w^2)
    (by fun_prop) (fun _ _ => rfl)

private theorem int_inv (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ha : 0 < a) :
    Integrable (fun x => (residual f t a x)⁻¹ * Observation.cond f k t a x) := by
  simpa only [one_mul] using integrable_test_inv hf hk ht ha (Regular.const f 1)

theorem avg_u (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    avg (Observation.cond f k t a) (fun x => normWidth f k t a x - 1) = 0 := by
  have hg := cond_law hf hk ht ht' ha
  rw [avg_sub (v := fun _ => 1) (int_w hf hk ht ha) (hg.int.const_mul 1),
    avg_const hg, avg_normWidth hf hk ht ha, sub_self]

private theorem inv_w (f : Density n) (k : ℕ) (t a : ℝ) (x : Vec n) :
    (normWidth f k t a x)⁻¹ = widthMean f k t a * (residual f t a x)⁻¹ := by
  rw [normWidth, inv_div, div_eq_mul_inv]

theorem avg_y (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    avg (Observation.cond f k t a) (fun x => 1 - (normWidth f k t a x)⁻¹) =
      1 - widthMean f k t a * avg (Observation.cond f k t a)
        (fun x => (residual f t a x)⁻¹) := by
  simpa only [inv_w] using
    avg_affine (cond_law hf hk ht ht' ha) (int_inv hf hk ht ha) 1 (widthMean f k t a)

theorem mean_mul_avg_inv (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    widthMean f k t a * avg (Observation.cond f k t a) (fun x => (residual f t a x)⁻¹) =
      1 + zValue (Observation.cond f k t a) (normWidth f k t a) := by
  have hg := cond_law hf hk ht ht' ha
  have hu : Integrable (fun x => (normWidth f k t a x - 1) * Observation.cond f k t a x) := by
    simpa only [sub_mul, one_mul, Pi.sub_def] using (int_w hf hk ht ha).sub hg.int
  have hy : Integrable (fun x => (1 - (normWidth f k t a x)⁻¹) * Observation.cond f k t a x) := by
    simpa only [inv_w, sub_mul, one_mul, mul_assoc, Pi.sub_def] using
      hg.int.sub ((int_inv hf hk ht ha).const_mul (widthMean f k t a))
  rw [zValue, avg_sub (u := fun x => normWidth f k t a x - 1)
    (v := fun x => 1 - (normWidth f k t a x)⁻¹) hu hy, avg_u hf hk ht ht' ha,
    avg_y hf hk ht ht' ha]
  ring

theorem widthSecond_eq (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    widthSecond f k t a = widthMean f k t a ^ 2 *
      (1 + dValue (Observation.cond f k t a) (normWidth f k t a)) := by
  let g := Observation.cond f k t a
  let w := normWidth f k t a
  let r := widthMean f k t a
  have hg := cond_law hf hk ht ht' ha
  have h : avg g (fun x => w x ^ 2) = 1 + dValue g w := by
    have he : (fun x => w x ^ 2) = fun x => (w x - 1)^2 - (1 - 2 * w x) := by
      funext x
      ring
    have hi : Integrable (fun x => (1 - 2 * w x) * g x) := by
      simpa only [sub_mul, one_mul, mul_assoc, w, g, Pi.sub_def] using
        hg.int.sub ((int_w hf hk ht ha).const_mul 2)
    rw [he, avg_sub (u := fun x => (w x - 1)^2) (v := fun x => 1 - 2 * w x)
      (integrable_dValue hf hk ht ha) hi,
      avg_affine hg (int_w hf hk ht ha) 1 2, avg_normWidth hf hk ht ha]
    unfold dValue
    ring
  change avg g (fun x => residual f t a x ^ 2) = r^2 * (1 + dValue g w)
  rw [← h, ← avg_scale]
  congr 1
  funext x
  rw [residual_eq_mean_mul hf hk ht ha, mul_pow]

private theorem t_avg_U_inv (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    t * avg (Observation.cond f k t a) (fun x => potential f x * (residual f t a x)⁻¹) =
      a * avg (Observation.cond f k t a) (fun x => (residual f t a x)⁻¹) - 1 := by
  have hg := cond_law hf hk ht ht' ha
  rw [← avg_scale]
  calc
    _ = avg (Observation.cond f k t a) (fun x => -1 - -a * (residual f t a x)⁻¹) := by
      apply integral_congr_ae
      filter_upwards with x
      rcases (hg.nonneg x).eq_or_lt with hx | hx
      · simp [← hx]
      have hr := ((cond_pos_iff hf hk ht ha x).mp hx).2.ne'
      have he : t * potential f x = a - residual f t a x := by
        unfold Observation.residual
        ring
      rw [← mul_assoc t, he, sub_mul, mul_inv_cancel₀ hr]
      ring
    _ = _ := by rw [avg_affine hg (int_inv hf hk ht ha)]; ring

theorem t_mul_score_M (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    t * scalarMoment (Observation.cond f k t a) (potential f)
      (fun x => (residual f t a x)⁻¹) =
      zValue (Observation.cond f k t a) (normWidth f k t a) := by
  rw [scalarMoment_eq (integrable_regular hf hk ht ha (regular_potential f))
    (integrable_test_inv hf hk ht ha (regular_potential f)), mul_sub,
    t_avg_U_inv hf hk ht ht' ha]
  have he := mean_mul_avg_inv hf hk ht ht' ha
  rw [widthMean_eq hf hk ht ht' ha] at he
  linarith

theorem hasDerivAt_M_z (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    HasDerivAt (fun d => avg (Observation.cond f k t d) (potential f))
      (k * zValue (Observation.cond f k t a) (normWidth f k t a) / t) a := by
  rw [← t_mul_score_M hf hk ht ht' ha, mul_left_comm, mul_div_cancel_left₀ _ ht.ne']
  exact hasDerivAt_M_a hf hk ht ha

theorem hasDerivAt_P_w (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    HasDerivAt (widthSecond f k t)
      (widthMean f k t a * (2 - k * ((1 + dValue (Observation.cond f k t a) (normWidth f k t a)) *
        (1 + zValue (Observation.cond f k t a) (normWidth f k t a)) - 1))) a := by
  convert hasDerivAt_P_a_explicit hf hk ht ha using 1
  rw [widthSecond_eq hf hk ht ht' ha, ← mean_mul_avg_inv hf hk ht ht' ha]
  ring

private theorem scalarMoment_scale {g : Density n} {b u v : Vec n → ℝ} {c d : ℝ}
    (h : ∀ x, c * (u x - avg g u) = d * (v x - avg g v)) :
    c * scalarMoment g b u = d * scalarMoment g b v := by
  unfold scalarMoment
  rw [← avg_scale, ← avg_scale]
  congr 1
  funext x
  rw [mul_left_comm c, h x, mul_left_comm d]

theorem hasDerivAt_C_y (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    HasDerivAt (fun d => cov (Observation.cond f k t d))
      ((-(k : ℝ) / widthMean f k t a) • moment (Observation.cond f k t a)
        (fun x => 1 - (normWidth f k t a x)⁻¹)) a := by
  convert hasDerivAt_C_a hf hk ht ha using 1
  ext i j
  apply scalarMoment_scale (b := fun x => x i * x j) (g := Observation.cond f k t a)
    (u := fun x => 1 - (normWidth f k t a x)⁻¹) (v := fun x => (residual f t a x)⁻¹)
    (c := -(k : ℝ) / widthMean f k t a) (d := k)
  intro x
  rw [avg_y hf hk ht ht' ha, inv_w]
  have hr := (widthMean_pos hf hk ht ha).ne'
  field_simp
  ring

private theorem centered_potential_eq (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t)
    (ht' : t ≤ 1) (ha : 0 < a) (x : Vec n) :
    t * (potential f x - avg (Observation.cond f k t a) (potential f)) =
      -widthMean f k t a * (normWidth f k t a x - 1) := by
  rw [neg_mul, mul_sub (widthMean f k t a), ← residual_eq_mean_mul hf hk ht ha,
    widthMean_eq hf hk ht ht' ha, Observation.residual]
  ring

/-- The centered horizontal flux in the variables of the bracket. -/
theorem t_smul_B_C (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    t • moment (Observation.cond f k t a) (potential f) =
      (-widthMean f k t a) • moment (Observation.cond f k t a)
        (fun x => normWidth f k t a x - 1) := by
  ext i j
  apply scalarMoment_scale (b := fun x => x i * x j) (g := Observation.cond f k t a)
    (u := potential f) (v := fun x => normWidth f k t a x - 1)
    (c := t) (d := -widthMean f k t a)
  intro x
  rw [avg_u hf hk ht ht' ha, sub_zero]
  exact centered_potential_eq hf hk ht ht' ha x

/-- The centered vertical flux in the variables of the bracket. -/
theorem t_mul_B_P (hf : Law f) (hk : 3 ≤ k) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) :
    t * scalarMoment (Observation.cond f k t a) (fun x => residual f t a x ^ 2) (potential f) =
      -(widthMean f k t a ^ 3) * cross (Observation.cond f k t a) (normWidth f k t a) := by
  unfold scalarMoment cross
  rw [← avg_scale, ← avg_scale]
  congr 1
  funext x
  dsimp only
  rw [mul_left_comm t, centered_potential_eq hf hk ht ht' ha, residual_eq_mean_mul hf hk ht ha]
  ring

end SharpSlicing.FluxMoments

end
