-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.TestAverages

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Tests
open scoped Matrix

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

theorem sum_integral_cauchy [Fintype ι] (U V : X → ι → ℝ)
    (hu : ∀ i, MemLp (fun x => U x i) 2 μ) (hv : ∀ i, MemLp (fun x => V x i) 2 μ) :
    (∫ x, ∑ i, U x i * V x i ∂μ)^2 ≤
      (∫ x, ∑ i, (U x i)^2 ∂μ) * (∫ x, ∑ i, (V x i)^2 ∂μ) := by
  have h1 : Integrable (fun x => ∑ i, U x i ^ 2) μ :=
    integrable_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq (hu i).aestronglyMeasurable).mp (hu i)
  have h2 : Integrable (fun x => ∑ i, U x i * V x i) μ :=
    integrable_finsetSum _ fun i _ => (hu i).integrable_mul (hv i)
  have h3 : Integrable (fun x => ∑ i, V x i ^ 2) μ :=
    integrable_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq (hv i).aestronglyMeasurable).mp (hv i)
  have hd : discrim (∫ x, ∑ i, U x i ^ 2 ∂μ)
      (2 * ∫ x, ∑ i, U x i * V x i ∂μ) (∫ x, ∑ i, V x i ^ 2 ∂μ) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have h12 : Integrable (fun x => (t*t)*(∑ i, U x i ^ 2) +
        (2*t)*(∑ i, U x i * V x i)) μ := (h1.const_mul _).add (h2.const_mul _)
    have hn : 0 ≤ ∫ x, (t*t)*(∑ i, U x i ^ 2) +
        (2*t)*(∑ i, U x i * V x i) + ∑ i, V x i ^ 2 ∂μ := by
      apply integral_nonneg
      intro x
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_nonneg
      intro i _
      nlinarith only [sq_nonneg (t * U x i + V x i)]
    rw [integral_add h12 h3,integral_add (h1.const_mul _) (h2.const_mul _),
      integral_const_mul,integral_const_mul] at hn
    linarith only [hn]
  unfold discrim at hd
  linarith only [hd]

variable {n : ℕ} {ν : Measure (Vec n)} {U V : Tests.Field n}

theorem trace_cauchy (hu : Entries ν 2 U) (hv : Entries ν 2 V) :
    (∫ x, (U x * V x).trace ∂ν) ≤
      Real.sqrt ((∫ x, frobSq (U x) ∂ν) * (∫ x, frobSq (V x) ∂ν)) := by
  have h := sum_integral_cauchy (μ := ν)
    (fun x (p : Fin n × Fin n) => U x p.1 p.2)
    (fun x (p : Fin n × Fin n) => V x p.2 p.1)
    (fun p => hu p.1 p.2) (fun p => hv p.2 p.1)
  have he (x : Vec n) : (∑ i, ∑ j, V x j i ^ 2) = frobSq (V x) := Finset.sum_comm
  simp only [Fintype.sum_prod_type,he] at h
  apply Real.le_sqrt_of_sq_le
  simpa only [frobSq,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply] using h

theorem Entries.transpose {p : ENNReal} (h : Entries ν p U) :
    Entries ν p (fun x => (U x)ᵀ) := fun i j => h j i

theorem trace_center [IsProbabilityMeasure ν]
    (hu : Entries ν ⊤ U) (hv : Entries ν ⊤ V) :
    (∫ x, ((U x - mean ν U) * (V x - mean ν V)).trace ∂ν) =
      (∫ x, (U x * V x).trace ∂ν) - (mean ν U * mean ν V).trace := by
  let A := mean ν U
  let B := mean ν V
  have ha : Entries ν ⊤ (fun _ => A) := Entries.const _
  have hb : Entries ν ⊤ (fun _ => B) := Entries.const _
  have h1 := (hu.mul hv ⊤).trace.integrable le_top
  have h2 := (hb.mul hu ⊤).trace.integrable le_top
  have h3 := (ha.mul hv ⊤).trace.integrable le_top
  have he (x : Vec n) : ((U x - A) * (V x - B)).trace =
      (U x * V x).trace - (B * U x).trace - ((A * V x).trace - (A*B).trace) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,
      Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_mul_comm (U x) B]
  change (∫ x, ((U x - A) * (V x - B)).trace ∂ν) = _ - (A * B).trace
  simp_rw [he]
  have h12 : Integrable (fun x => (U x * V x).trace - (B * U x).trace) ν := h1.sub h2
  have h34 : Integrable (fun x => (A * V x).trace - (A*B).trace) ν :=
    h3.sub (integrable_const _)
  rw [integral_sub h12 h34,integral_sub h1 h2,
    integral_sub h3 (integrable_const _),trace_of_mean hu,trace_of_mean hv,
    integral_const,probReal_univ,one_smul,Matrix.trace_mul_comm B]
  simp [A,B]

theorem trace_upper [IsProbabilityMeasure ν] (hu : Entries ν ⊤ U) (hv : Entries ν ⊤ V) :
    (∫ x, (U x * V x).trace ∂ν) ≤ (mean ν U * mean ν V).trace +
      Real.sqrt (centeredSq ν U * centeredSq ν V) := by
  have h := trace_cauchy ((hu.sub (Entries.const (mean ν U))).mono le_top)
    ((hv.sub (Entries.const (mean ν V))).mono le_top)
  rw [trace_center hu hv] at h
  exact sub_le_iff_le_add'.mp h

end Tests

end SharpSlicing

end
