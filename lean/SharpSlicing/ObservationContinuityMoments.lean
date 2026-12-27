-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationContinuityDirection

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open SharpSlicing.Observation
open scoped Topology

namespace SharpSlicing.ObservationContinuity

variable {n k : ℕ} {f : Density n} {a t : ℝ}

/-! Measurability in the observation and continuity in time. These statements
use the same unnormalized moments at both endpoints and in the interior. -/

theorem N_meas (hf : Law f) (k : ℕ) (t : ℝ) {b : Vec n → ℝ} (hb : Measurable b) :
    Measurable (fun a => N f k t a b) := by
  have hV : Measurable (fun p : Vec n × ℝ => potential f p.1) :=
    (ObservationEnd.potential_meas hf).comp measurable_fst
  have hr : Measurable (fun p : Vec n × ℝ => residual f t p.2 p.1) :=
    measurable_snd.sub (measurable_const.mul hV)
  have hw : Measurable (fun p : Vec n × ℝ => weight f k t p.2 p.1) :=
    Measurable.ite (measurableSet_lt measurable_const (hf.upper.measurable.comp measurable_fst))
      ((measurable_const.mul hV).exp.mul ((hr.max measurable_const).pow_const k)) measurable_const
  have hm : Measurable (fun p : Vec n × ℝ => b p.1 * weight f k t p.2 p.1) :=
    (hb.comp measurable_fst).mul hw
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem density_meas (hf : Law f) (hk : 1 ≤ k) (t : ℝ) :
    Measurable (observation f k t) := by
  rw [funext (density_eq hf hk t)]
  exact Measurable.mul (by unfold prefactor; fun_prop) (N_meas hf k t measurable_const)

theorem avg_meas (hf : Law f) (hk : 1 ≤ k) (t : ℝ) {b : Vec n → ℝ} (hb : Measurable b) :
    Measurable (fun a => avg (cond f k t a) b) := by
  simp_rw [avg_eq hf hk]
  exact (N_meas hf k t hb).div (N_meas hf k t measurable_const)

theorem widthSecond_meas (hf : Law f) (hk : 1 ≤ k) (t : ℝ) :
    Measurable (widthSecond f k t) := by
  rw [funext (second_eq hf hk t)]
  exact (N_meas hf (k+2) t measurable_const).div (N_meas hf k t measurable_const)

theorem det_continuous (n : ℕ) :
    Continuous (fun M : Fin n → Fin n → ℝ => (Matrix.of M).det) :=
  (continuous_matrix (fun i j => (continuous_apply j).comp (continuous_apply i))).matrix_det

theorem cov_det_meas (hf : Law f) (hk : 1 ≤ k) (t : ℝ) :
    Measurable (fun a => (cov (cond f k t a)).det) := by
  have hm : Measurable (fun a i j => cov (cond f k t a) i j) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      avg_meas hf hk t (b := fun x => x i * x j) (by fun_prop)
  exact (det_continuous n).measurable.comp hm

theorem continuousOn_density (hf : Law f) (hk : 1 ≤ k) (a : ℝ) :
    ContinuousOn (fun t => observation f k t a) (Icc (0:ℝ) 1) := by
  simp_rw [density_eq hf hk]
  exact continuousOn_const.mul ((one_test hf).continuousOn_N hf hk a)

theorem Test.continuousOn_avg {m : ℕ} {b : Vec n → ℝ} (hb : Test f b m)
    (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    ContinuousOn (fun t => avg (cond f k t a) b) (Icc (0:ℝ) 1) := by
  simp_rw [avg_eq hf hk]
  exact (hb.continuousOn_N hf hk a).div ((one_test hf).continuousOn_N hf hk a)
    (fun _ ht => (N_pos hf hk ht ha).ne')

theorem continuousOn_residual_pow (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) (p : ℕ) :
    ContinuousOn (fun t => avg (cond f k t a) (fun x => residual f t a x ^ p))
      (Icc (0:ℝ) 1) := by
  simp_rw [avg_residual_pow hf hk]
  exact ((one_test hf).continuousOn_N hf (by omega) a).div
    ((one_test hf).continuousOn_N hf hk a) (fun _ ht => (N_pos hf hk ht ha).ne')

theorem continuousOn_widthMean (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    ContinuousOn (fun t => widthMean f k t a) (Icc (0:ℝ) 1) := by
  simpa only [pow_one, widthMean] using continuousOn_residual_pow hf hk ha 1

theorem continuousOn_widthSecond (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    ContinuousOn (fun t => widthSecond f k t a) (Icc (0:ℝ) 1) :=
  continuousOn_residual_pow hf hk ha 2

theorem continuousOn_cov_det (hf : Law f) (hk : 1 ≤ k) (ha : 0 < a) :
    ContinuousOn (fun t => (cov (cond f k t a)).det) (Icc (0:ℝ) 1) := by
  have h : ContinuousOn (fun t i j => cov (cond f k t a) i j) (Icc (0:ℝ) 1) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      (coord_test hf i j).continuousOn_avg hf hk ha
  exact (det_continuous n).comp_continuousOn h

theorem mixed_avg_eq (hf : Law f) (hk : 1 ≤ k) {p j : ℕ} (hj : j < k+p)
    (t a : ℝ) (b : Vec n → ℝ) :
    avg (cond f k t a) (fun x => b x * residual f t a x ^ p / residual f t a x ^ j) =
      N f (k+p-j) t a b / N f k t a (fun _ => 1) := by
  rw [avg_eq hf hk]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← weight_div_pow hj, ← weight_mul_pow hk]
  ring

/-- Joint continuity also holds for mixed tests involving positive or
inverse residual powers. The spatial test can include the potential. -/
theorem continuousOn_mixed_avg (hf : Law f) (hk : 1 ≤ k) {p j : ℕ} (hj : j < k+p)
    {b : Vec n → ℝ} (hi : Integrable (fun x => b x * f x)) :
    ContinuousOn (fun z : ℝ × ℝ => avg (cond f k z.1 z.2)
      (fun x => b x * residual f z.1 z.2 x ^ p / residual f z.1 z.2 x ^ j))
      (Icc (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) := by
  simp_rw [mixed_avg_eq hf hk hj]
  exact (continuous_N hf (by omega) hi).continuousOn.div
    (continuous_N hf hk (one_test hf).int).continuousOn
    (fun z hz => (N_pos hf hk hz.1 hz.2).ne')

end SharpSlicing.ObservationContinuity

end
