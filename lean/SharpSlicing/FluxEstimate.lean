-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.HorizontalFlux

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Observation
open ObservationContinuity WidthMoments
open scoped Matrix.Norms.Elementwise

variable {n k : ℕ} {f : Density n} {t a : ℝ}

def scaleC (n k : ℕ) (l : ℝ) :=
  (2:ℝ)^(n+k+2) * n / l

theorem scaleC_nonneg (n k : ℕ) {l : ℝ} (hl : 0 < l) : 0 ≤ scaleC n k l := by
  unfold scaleC
  positivity

theorem trace_constants (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) {l : ℝ} (hl : 0 < l) (hlt : l ≤ t) :
    let C := cov (Observation.cond f k t a)
    |(C⁻¹ * cov (Uweight f k t a 0)).trace| ≤ scaleC n k l * (1+a) ∧
    |(C⁻¹ * cov (Uweight f k t a 1)).trace| ≤ scaleC n k l * (1+a) := by
  have hD := (scaleC_nonneg n k hl)
  have ht0 := ht.1
  have hC : scaleC n k t ≤ scaleC n k l := by
    unfold scaleC
    gcongr
  constructor
  · refine (Uweight_trace hf hk ht ha (show 0 ≤ (1:ℕ) by decide)).trans ?_
    rw [pow_zero,div_one]
    calc
      _ = scaleC n k t * a := by unfold scaleC; ring
      _ ≤ scaleC n k l * (1+a) := by gcongr; linarith
  · refine (Uweight_trace hf hk ht ha (le_refl 1)).trans ?_
    rw [pow_one]
    calc
      _ = scaleC n k t := by unfold scaleC; field_simp
      _ ≤ scaleC n k l * (1+a) := hC.trans (le_mul_of_one_le_right hD (by linarith))

theorem trace_time_bound (hf : Law f) (hk : 3 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1) (ha : 0 < a)
    {l D : ℝ} (hl : 0 < l) (hlt : l ≤ t)
    (hd : |deriv (fun s => observation f k s a) t| ≤ D * (1+a) * observation f k t a) :
    let p := observation f k t a
    let C := cov (Observation.cond f k t a)
    let Ct := deriv (fun s => cov (Observation.cond f k s a)) t
    |p * (C⁻¹ * Ct).trace| ≤ ((1+k:ℝ) * scaleC n k l + D * n) * ((1+a)*p) := by
  dsimp only
  obtain ⟨h0,h1⟩ := trace_constants hf hk ht ha hl hlt
  have hp := observation_pos hf hk ht.1 ha
  rw [trace_C_time hf hk ht ha]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  simp only [abs_mul,abs_of_pos hp,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  let p := observation f k t a
  calc
    _ ≤ p * (scaleC n k l * (1+a)) + k * p * (scaleC n k l * (1+a)) +
        D * (1+a) * p * n := by unfold p; gcongr
    _ = _ := by unfold p; ring

def fluxConstant (k : ℕ) (L D E : ℝ) :=
  (2-1/100) * (D*L) + (D*L+E) + k * (D*L+D)

theorem flux_abs {x y z r b c L D E s m : ℝ} (k : ℕ)
    (hs : 1 ≤ s) (hm : 0 ≤ m) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hx : |x| ≤ D*m) (hy : |y| ≤ L*s) (hz : |z| ≤ L*s) (hr : |r| ≤ L*s)
    (hb : |b| ≤ E*m) (hc : |c| ≤ D*m) :
    |(2-1/100)*(-(x*y)) + (x*z+b) + k*(x*r+c)| ≤ fluxConstant k L D E * (m*s) := by
  have H (u : ℝ) (hu : |u| ≤ L*s) : |x*u| ≤ D*L*(m*s) := by
    rw [abs_mul]
    exact (mul_le_mul hx hu (abs_nonneg _) (mul_nonneg hD hm)).trans_eq (by ring)
  have H1 := H _ hy
  have H2 := (abs_add_le (x*z) b).trans (add_le_add (H z hz)
    (hb.trans (le_mul_of_one_le_right (mul_nonneg hE hm) hs)))
  have H3 := (abs_add_le (x*r) c).trans (add_le_add (H r hr)
    (hc.trans (le_mul_of_one_le_right (mul_nonneg hD hm) hs)))
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_neg,abs_of_nonneg (show (0:ℝ) ≤ 2-1/100 by norm_num),
    abs_mul (k:ℝ),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left H1 (by norm_num)) H2)
    (mul_le_mul_of_nonneg_left H3 (Nat.cast_nonneg _))).trans_eq ?_
  unfold fluxConstant
  ring

end Observation

end SharpSlicing

end
