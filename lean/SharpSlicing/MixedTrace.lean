-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Derivatives
public import SharpSlicing.VarianceCauchy
public import SharpSlicing.Approximation

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ} {f : Density n}

namespace Law

theorem int_norm_mixed (hf : Law f) (p q : ℕ) :
    Integrable (fun x => ‖x‖^p * |centered f x|^q * f x) := by
  obtain ⟨C,hC,hb⟩ := hf.norm_control
  have hv := hf.mean_nonneg
  refine hf.int_polynomial (Y := fun x => ‖x‖^p * |centered f x|^q)
    ((measurable_id.norm.pow_const p).mul ((measurable_centered hf).abs.pow_const q))
    (C^p * (1+meanV f)^q) (p+q) ?_
  intro x hx
  have h := hf.potential_nonneg hx
  have hc : |centered f x| ≤ (1+meanV f)*(1+potential f x) := by
    rw [hf.centered_eq,abs_le]
    constructor <;> nlinarith
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖x‖^p * |centered f x|^q),pow_add,
    mul_mul_mul_comm,← mul_pow,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hb x hx) p)
    (pow_le_pow_left₀ (abs_nonneg _) hc q) (by positivity) (by positivity)

theorem int_coord_centered (hf : Law f) (i j : Fin n) :
    Integrable (fun x => x i*x j*centered f x*f x) :=
  ((Tilt.pg_coord hf i j).mul (Tilt.pg_centered hf)).int hf

theorem int_quad_centered (hf : Law f) (M : Mat n) :
    Integrable (fun x => quad M x*centered f x*f x) := by
  simp only [quad,Finset.sum_mul]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  convert (hf.int_coord_centered i j).const_mul (M i j) using 1
  funext x
  ring

theorem int_quad_variance (hf : Law f) (M : Mat n) :
    Integrable (fun x => (quad M x - avg f (quad M))^2 * f x) := by
  let c := avg f (quad M)
  have h1 : Integrable (fun x => quad M x * f x) := by
    simpa only [pow_one] using Variance.int_quad_pow hf M 1
  have h2 := Variance.int_quad_pow hf M 2
  refine ((h2.sub (h1.const_mul (2*c))).add (hf.int.const_mul (c^2))).congr ?_
  refine ae_of_all _ fun x => ?_
  simp only [Pi.add_apply,Pi.sub_apply,c]
  ring

end Law

namespace Tilt

theorem quad_trace (hf : Law f) (M : Mat n) :
    avg f (fun x => quad M x * centered f x) = (M * mixed f).trace := by
  have hi (i j : Fin n) :
      Integrable (fun x => M i j * x i * x j * centered f x * f x) := by
    convert (hf.int_coord_centered i j).const_mul (M i j) using 1
    funext x
    ring
  simp only [avg,quad,Finset.sum_mul, Matrix.trace, Matrix.diag_apply,Matrix.mul_apply]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [(mixed_symm f).apply i j]
  simp only [mixed,Matrix.of_apply,avg,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

theorem trace_bound (hvar : VarianceBound) (hn : 1 ≤ n) (hf : Law f) (hi : cov f = 1) :
    ((mixed f * mixed f).trace)^2 ≤ 549/100 * varV f * (mixed f * mixed f).trace := by
  have hc := centered_cauchy hf (quad (mixed f)) (hf.int_quad_variance _)
    (by simpa only [sq_abs] using hf.int_centered_pow 2) (hf.int_quad_centered _)
    hf.int_centered hf.centered_mean
  rw [quad_trace hf, hf.centered_second] at hc
  have hv := hvar hn f hf hi (mixed f) (mixed_symm f)
  linarith only [hc, mul_le_mul_of_nonneg_right hv hf.var_nonneg]

end Tilt

end SharpSlicing

end
