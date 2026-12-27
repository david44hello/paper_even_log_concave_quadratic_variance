-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.IntegratedTests
public import SharpSlicing.Cutoff

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff Matrix.Norms.Elementwise

namespace Tests

variable {n : ℕ}

def boundary (J W : Field n) (i : Fin n) (x : Vec n) :=
  ∑ j, (J x)⁻¹ i j * (W x * slots J x j).trace

def fieldPair (J P W : Field n) (x : Vec n) :=
  (W x * (P x + gram (J x)⁻¹ (slots J x))).trace + dir J W x

theorem slots_smul (W : Field n) (hW : Smooth W)
    (ψ : Vec n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (x : Vec n) (i : Fin n) :
    slots (fun z => ψ z • W z) x i =
    ψ x • slots W x i + partialD ψ i x • W x := by
  ext a b
  have hab : ContDiff ℝ ∞ (fun y => W y a b) := hW a b
  simp only [slots, jacSlot, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, partialD, fderiv_fun_mul (hψ.differentiable (by simp) x)
      (hab.differentiable (by simp) x)]
  exact congrArg (fun t => ψ x * partialD (fun y => W y a b) i x + t)
    (mul_comm (W x a b) (partialD ψ i x))

theorem dir_smul (J W : Field n) (hW : Smooth W)
    (ψ : Vec n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (x : Vec n) :
    dir J (fun z => ψ z • W z) x = ψ x * dir J W x +
      ∑ i, partialD ψ i x * boundary J W i x := by
  unfold dir dirichlet boundary
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [slots_smul W hW ψ hψ,Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem operator_eq {V : Vec n → ℝ} {T : Vec n → Vec n}
    (h : TransportEquation V T) (x : Vec n) :
    operator (jac T) (jac T) x =
      1 - (curvature V T x + gram (jac T x)⁻¹ (slots (jac T) x)) := by
  ext i j
  have h' : (1:Mat n) i j - operator (jac T) (jac T) x i j =
      curvature V T x i j + gram (jac T x)⁻¹ (slots (jac T) x) i j := h x i j
  rw [Matrix.sub_apply, Matrix.add_apply]
  linarith

/-- Extend a compact matrix test to W. The hypotheses concern ordinary
integrability of functions in the weighted integration by parts identity. -/
theorem global_test (J P W : Field n) (hW : Smooth W)
    (he : ∀ x, operator J J x = 1 - (P x + gram (J x)⁻¹ (slots J x)))
    (hw : CompactIBP J)
    (ht : Integrable (fun x => (W x).trace) (normal n))
    (hi : Integrable (fieldPair J P W) (normal n))
    (hd : Integrable (dir J W) (normal n))
    (hb : ∀ i, Integrable (boundary J W i) (normal n)) :
    (∫ x, fieldPair J P W x ∂normal n) = ∫ x, (W x).trace ∂normal n := by
  have hc : Integrable (fun x => (W x).trace - fieldPair J P W x) (normal n) := ht.sub hi
  apply Eq.symm
  rw [← sub_eq_zero, ← integral_sub ht hi]
  apply remove_cutoff (normal n) hc hb
  intro ψ hψ hs
  have htest := hw (fun x => ψ x • W x) (fun a b => hψ.mul (hW a b)) hs.smul_right
  have hbd (i : Fin n) : Integrable (fun x => partialD ψ i x * boundary J W i x) (normal n) := by
    obtain ⟨C,hC⟩ := (continuous_partial hψ i).bounded_above_of_compact_support
      (hs.fderiv_apply ℝ (Pi.single i 1))
    exact (hb i).bdd_mul (continuous_partial hψ i).aestronglyMeasurable
      (ae_of_all _ hC)
  have hp {g : Vec n → ℝ} (hg : Integrable g (normal n)) :
      Integrable (fun x => ψ x * g x) (normal n) := by
    obtain ⟨C,hC⟩ := hψ.continuous.bounded_above_of_compact_support hs
    exact hg.bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hleft (x : Vec n) : (ψ x • W x * operator J J x).trace =
      ψ x * ((W x).trace - fieldPair J P W x) + ψ x * dir J W x := by
    rw [he, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_smul,
      Matrix.trace_sub, smul_eq_mul, fieldPair]
    ring
  simp_rw [hleft,dir_smul J W hW ψ hψ] at htest
  rw [integral_add (hp hc) (hp hd), integral_add (hp hd)
    (integrable_finsetSum _ fun i _ => hbd i),integral_finsetSum _ fun i _ => hbd i] at htest
  linarith only [htest]

end Tests

end SharpSlicing

end
