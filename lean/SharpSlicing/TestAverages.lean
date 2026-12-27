-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ProductTests

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Tests

variable {n : ℕ} {μ : Measure (Vec n)} {J W : Field n}

def mean (μ : Measure (Vec n)) (W : Field n) : Mat n :=
  Matrix.of fun i j => ∫ x, W x i j ∂μ

def centeredSq (μ : Measure (Vec n)) (W : Field n) : ℝ :=
  ∫ x, frobSq (W x - mean μ W) ∂μ

theorem frob_trace (M : Mat n) : frobSq M = (M * M.transpose).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    frobSq, sq]

theorem trace_of_mean [IsFiniteMeasure μ] (hW : Entries μ ⊤ W) (B : Mat n) :
    (∫ x, (B * W x).trace ∂μ) = (B * mean μ W).trace := by
  have hi (i j : Fin n) : Integrable (fun x => B i j * W x j i) μ :=
    ((hW j i).integrable le_top).const_mul _
  simp only [Matrix.trace,Matrix.diag_apply, Matrix.mul_apply,mean,Matrix.of_apply]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    simp only [integral_const_mul]

theorem mean_symm (μ : Measure (Vec n)) (hs : ∀ x, (W x).IsSymm) :
    (mean μ W).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [mean,Matrix.of_apply,fun x => (hs x).apply i j]

theorem center_identity [IsProbabilityMeasure μ]
    (hW : Entries μ ⊤ W) (hs : ∀ x, (W x).IsSymm) :
    (∫ x, (W x * W x).trace ∂μ) =
      (mean μ W * mean μ W).trace + centeredSq μ W := by
  let B := mean μ W
  have hb : B.IsSymm := mean_symm μ hs
  have hpoint (x : Vec n) : frobSq (W x - B) =
      (W x * W x).trace - (B*W x).trace - (B*W x).trace + (B*B).trace := by
    rw [frob_trace,(Matrix.IsSymm.sub (hs x) hb).eq,Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
      Matrix.trace_mul_comm (W x) B]
    ring
  have h1 : Integrable (fun x => (W x * W x).trace) μ := hW.square.trace.integrable le_top
  have h2 : Integrable (fun x => (B*W x).trace) μ :=
    ((Entries.const (p := ⊤) B).mul hW ⊤).trace.integrable le_top
  have h3 : Integrable (fun x => (W x * W x).trace - (B*W x).trace) μ := h1.sub h2
  have h4 : Integrable (fun x => (W x * W x).trace - (B*W x).trace - (B*W x).trace) μ :=
    h3.sub h2
  change _ = (B*B).trace + ∫ x, frobSq (W x-B) ∂μ
  simp_rw [hpoint]
  rw [integral_add h4 (integrable_const _),integral_sub h3 h2, integral_sub h1 h2,
    trace_of_mean hW,integral_const]
  simp only [B,probReal_univ,one_smul]
  ring

theorem centeredSq_nonneg (μ : Measure (Vec n)) (W : Field n) : 0 ≤ centeredSq μ W :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_int (hJ : Entries μ ⊤ J) (hH : GradL2 μ J) :
    Integrable (fun x => energy (J x) (slots J x)) μ := by
  unfold energy
  apply integrable_finsetSum
  intro i _
  have he : Entries μ 2 (fun x => diff2 (J x) (slots J x i)) :=
    ((hH i).mul hJ 2).add (hJ.mul (hH i) 2)
  exact memLp_one_iff_integrable.mp (he.mul he 1).trace

theorem z_int [IsFiniteMeasure μ] (A : Mat n) (hH : GradL2 μ J) :
    Integrable (fun x => z A (slots J x)) μ := by
  unfold z
  apply integrable_finsetSum
  intro i _
  have hA : Entries μ ⊤ (fun _ => A) := Entries.const A
  exact memLp_one_iff_integrable.mp ((hA.mul (hH i) 2).mul (hH i) 1).trace

end Tests

end SharpSlicing

end
