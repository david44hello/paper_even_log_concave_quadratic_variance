-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Weak

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Tests

variable {n : ℕ} {μ : Measure (Vec n)} {p q r : ENNReal} {U V : Field n}

/-- Integrability is entrywise, with no choice of matrix norm. -/
def Entries (μ : Measure (Vec n)) (p : ENNReal) (U : Field n) : Prop :=
  ∀ i j, MemLp (fun x => U x i j) p μ

theorem Entries.const [IsFiniteMeasure μ] (B : Mat n) :
    Entries μ p (fun _ => B) :=
  fun i j => memLp_const (B i j)

theorem Entries.add (h : Entries μ p U) (h' : Entries μ p V) :
    Entries μ p (fun x => U x + V x) :=
  fun i j => (h i j).add (h' i j)

theorem Entries.sub (h : Entries μ p U) (h' : Entries μ p V) :
    Entries μ p (fun x => U x - V x) :=
  fun i j => (h i j).sub (h' i j)

theorem Entries.mul (h : Entries μ p U) (h' : Entries μ q V) (r : ENNReal)
    [ENNReal.HolderTriple p q r] : Entries μ r (fun x => U x * V x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact memLp_finsetSum _ fun k _ => (h i k).fun_mul (h' k j)

theorem Entries.trace (h : Entries μ p U) : MemLp (fun x => (U x).trace) p μ := by
  simp only [Matrix.trace,Matrix.diag_apply]
  exact memLp_finsetSum _ fun i _ => h i i

theorem Entries.mono [IsFiniteMeasure μ] (h : Entries μ p U) (hq : q ≤ p) :
    Entries μ q U := fun i j => (h i j).mono_exponent hq

theorem Entries.square (h : Entries μ ⊤ U) : Entries μ ⊤ (fun x => U x * U x) :=
  h.mul h ⊤

def GradL2 (μ : Measure (Vec n)) (J : Field n) : Prop :=
  ∀ i, Entries μ 2 (fun x => slots J x i)

variable {J W P : Field n}

/-- Square integrable derivative slots follow from the integrated Jacobian
bound, with no assumption on third derivatives of the potential at infinity. -/
theorem gradL2_of_integrable (hJ : Smooth J)
    (h : Integrable (fun x => ∑ i, frobSq (jacSlot J i x)) μ) : GradL2 μ J := by
  intro i j k
  have hc : Continuous (fun x => slots J x i j k) := continuous_partial (hJ j k) i
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  refine h.mono' (hc.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  unfold frobSq
  refine le_trans ?_ (Finset.single_le_sum (f := fun l => ∑ a, ∑ b, jacSlot J l x a b ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, jacSlot J i x a b ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun b => jacSlot J i x j b ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ k)

theorem gram_L1 (hR : Entries μ ⊤ (fun x => (J x)⁻¹)) (hH : GradL2 μ J) :
    Entries μ 1 (fun x => gram (J x)⁻¹ (slots J x)) := by
  intro i j
  exact (((hR.mul (hH i) 2).mul hR 2).mul (hH j) 1).trace

theorem dir_int (hR : Entries μ ⊤ (fun x => (J x)⁻¹)) (hH : GradL2 μ J)
    (hd : GradL2 μ W) : Integrable (dir J W) μ := by
  apply memLp_one_iff_integrable.mp
  unfold dir dirichlet
  exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
    (hR i j).fun_mul ((hd i).mul (hH j) 1).trace

theorem boundary_int [IsFiniteMeasure μ] (hR : Entries μ ⊤ (fun x => (J x)⁻¹))
    (hH : GradL2 μ J) (hW : Entries μ ⊤ W) (i : Fin n) :
    Integrable (boundary J W i) μ := by
  unfold boundary
  apply integrable_finsetSum
  intro j _
  have h : MemLp (fun x => (J x)⁻¹ i j * (W x * slots J x j).trace) 2 μ :=
    (hR i j).fun_mul (hW.mul (hH j) 2).trace
  exact h.integrable (by norm_num)

theorem fieldPair_int [IsFiniteMeasure μ] (hR : Entries μ ⊤ (fun x => (J x)⁻¹))
    (hH : GradL2 μ J) (hP : Entries μ ⊤ P) (hW : Entries μ ⊤ W) (hd : GradL2 μ W) :
    Integrable (fieldPair J P W) μ := by
  have hg := (hP.mono (show (1:ENNReal) ≤ ⊤ from le_top)).add (gram_L1 hR hH)
  exact (memLp_one_iff_integrable.mp (hW.mul hg 1).trace).add (dir_int hR hH hd)

theorem test_identity [IsFiniteMeasure (normal n)]
    (he : ∀ x, operator J J x = 1 - (P x + gram (J x)⁻¹ (slots J x)))
    (hw : CompactIBP J)
    (hR : Entries (normal n) ⊤ (fun x => (J x)⁻¹))
    (hH : GradL2 (normal n) J) (hP : Entries (normal n) ⊤ P)
    (hW : Smooth W) (hB : Entries (normal n) ⊤ W) (hd : GradL2 (normal n) W) :
    (∫ x, fieldPair J P W x ∂normal n) = ∫ x, (W x).trace ∂normal n :=
  global_test J P W hW he hw (hB.trace.integrable le_top)
    (fieldPair_int hR hH hP hB hd) (dir_int hR hH hd) (boundary_int hR hH hB)

end Tests

end SharpSlicing

end
