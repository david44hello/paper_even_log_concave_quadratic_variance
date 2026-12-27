-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Mehler

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Gaussian

open Tests
variable {n : ℕ} {J W : Tests.Field n} {P : ℕ → Scalar n → Scalar n}

local instance normal_matrix_prob (n : ℕ) : IsProbabilityMeasure (normal n) := by
  unfold normal
  infer_instance

theorem trace_integral (hj : Entries (normal n) 2 J) (hw : Entries (normal n) 2 W) :
    (∫ x, (J x * W x).trace ∂normal n) =
      ∑ i, ∑ j, inner (fun x => J x i j) (fun x => W x j i) := by
  have hint (i j : Fin n) : Integrable (fun x => J x i j * W x j i) (normal n) :=
    (hj i j).integrable_mul (hw j i)
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint i j

theorem weak_matrix (hp : Hermite P) (hJ : Entries (normal n) ⊤ J)
    (hG : Smooth (resolvent J)) (hb : Entries (normal n) ⊤ (resolvent J))
    (hd : GradL2 (normal n) (resolvent J))
    (hW : Smooth W) (hwb : Entries (normal n) ⊤ W) (hwd : GradL2 (normal n) W) :
    (∫ x, ((J x - resolvent J x) * W x).trace ∂normal n) =
      ∫ x, ∑ k, (slots (resolvent J) x k * slots W x k).trace ∂normal n := by
  have hint (k : Fin n) : Integrable
      (fun x => (slots (resolvent J) x k * slots W x k).trace) (normal n) :=
    memLp_one_iff_integrable.mp ((hd k).mul (hwd k) 1).trace
  rw [trace_integral ((hJ.sub hb).mono le_top) (hwb.mono le_top),
    integral_finsetSum _ (fun k _ => hint k)]
  simp_rw [fun k => trace_integral (hd k) (hwd k)]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k j => inner (fun x => slots (resolvent J) x k i j)
      (fun x => slots W x k j i))]
  apply Finset.sum_congr rfl
  intro j _
  exact weak_equation hp ((hJ i j).mono_exponent le_top)
    ⟨hG i j,(hb i j).mono_exponent le_top,fun k => hd k i j⟩
    ⟨hW j i,(hwb j i).mono_exponent le_top,fun k => hwd k j i⟩

def cubicDerivative (G H : Mat n) := diff2 G H * G + G * G * H

def cubicEnergy (G : Mat n) (H : Tensor n) :=
  ∑ i, (H i * cubicDerivative G (H i)).trace

theorem weak_cubic (hp : Hermite P) (hJ : Entries (normal n) ⊤ J)
    (hG : Smooth (resolvent J)) (hb : Entries (normal n) ⊤ (resolvent J))
    (hd : GradL2 (normal n) (resolvent J)) :
    let G := resolvent J
    (∫ x, ((J x - G x) * (G x)^3).trace ∂normal n) =
      ∫ x, cubicEnergy (G x) (slots G x) ∂normal n := by
  have hd2 := hd.mul hd hG hG hb hb
  have hd3 := hd2.mul hd (hG.mul hG) hG hb.square hb
  have h := weak_matrix hp hJ hG hb hd ((hG.mul hG).mul hG) (hb.square.mul hb ⊤) hd3
  simp_rw [slots_mul (hG.mul hG) hG, slots_sq hG] at h
  dsimp only
  simp_rw [pow_succ _ 2, sq]
  exact h

end Gaussian

end SharpSlicing

end
