-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.WeakMatrix

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Gaussian
open Tests
open scoped Matrix
variable {n : ℕ} {P : ℕ → Scalar n → Scalar n} {J G : Tests.Field n}

/-- The slack in the derivative estimate is the squared commutator divided by four. -/
theorem commutator_identity {G H : Mat n} (hG : G.IsSymm) (hH : H.IsSymm) :
    (H * cubicDerivative G H).trace =
      3/4 * (diff2 G H * diff2 G H).trace + 1/4 * frobSq (G*H-H*G) := by
  rw [cubicDerivative,diff2,Matrix.add_mul,frob_trace,
    Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul,hG.eq,hH.eq]
  have e1 : H * (H * G * G + G * H * G + G * G * H) =
      H * H * G * G + H * G * H * G + H * G * G * H := by noncomm_ring
  have e2 : (H * G + G * H) * (H * G + G * H) =
      G * H * G * H + G * H * H * G + H * G * G * H + H * G * H * G := by noncomm_ring
  have e3 : (G * H - H * G) * (H * G - G * H) =
      H * G * G * H - H * G * H * G - G * H * G * H + G * H * H * G := by noncomm_ring
  rw [e1, e2, e3]
  simp only [Matrix.trace_add, Matrix.trace_sub]
  have c1 : (H * H * G * G).trace = (G * G * H * H).trace := by
    calc
      (H * H * G * G).trace = ((H * H) * (G * G)).trace := by rw [Matrix.mul_assoc]
      _ = ((G * G) * (H * H)).trace := Matrix.trace_mul_comm (H * H) (G * G)
      _ = (G * G * H * H).trace := by rw [← Matrix.mul_assoc]
  have c3 : (G * H * H * G).trace = (G * G * H * H).trace := by
    calc
      (G * H * H * G).trace = (G * (G * H * H)).trace := Matrix.trace_mul_comm (G * H * H) G
      _ = (G * G * H * H).trace := by simp only [Matrix.mul_assoc]
  have c4 : (H * G * H * G).trace = (G * H * G * H).trace := by
    calc
      (H * G * H * G).trace = (H * (G * H * G)).trace := by simp only [Matrix.mul_assoc]
      _ = (G * H * G * H).trace := Matrix.trace_mul_comm H (G * H * G)
  linear_combination c1 - c3 + c4 / 2

theorem cubicEnergy_ge (hg : ∀ x, (G x).IsSymm) (x : Vec n) :
    3/4 * Tests.energy (G x) (slots G x) ≤ cubicEnergy (G x) (slots G x) := by
  unfold Tests.energy cubicEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hh : (slots G x k).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    have he : (fun z => G z j i) = fun z => G z i j := funext fun z => (hg z).apply i j
    change partialD (fun z => G z j i) k x = partialD (fun z => G z i j) k x
    rw [he]
  rw [commutator_identity (hg x) hh]
  apply le_add_of_nonneg_right
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem cubicEnergy_int (hb : Entries (normal n) ⊤ G) (hd : GradL2 (normal n) G) :
    Integrable (fun x => cubicEnergy (G x) (slots G x)) (normal n) := by
  apply integrable_finsetSum
  intro i _
  have h2 : Entries (normal n) 2 (fun x => diff2 (G x) (slots G x i)) :=
    ((hd i).mul hb 2).add (hb.mul (hd i) 2)
  have h3 := (h2.mul hb 2).add (hb.square.mul (hd i) 2)
  exact memLp_one_iff_integrable.mp ((hd i).mul h3 1).trace

theorem cubic_bound (hp : Hermite P) (hgap : Published.EvenGaussianGap) (hn : 1 ≤ n)
    (hJ : Entries (normal n) ⊤ J) (hj : ∀ x, (J x).IsSymm) (he : ∀ x, J (-x) = J x)
    (hG : Smooth (resolvent J)) (hb : Entries (normal n) ⊤ (resolvent J))
    (hd : GradL2 (normal n) (resolvent J)) :
    let G := resolvent J
    3 * fluct G / 2 ≤ ∫ x, ((J x - G x) * (G x)^3).trace ∂normal n := by
  have hGe (x : Vec n) : resolvent J (-x) = resolvent J x := by
    ext i j
    exact R_even (u := fun y => J y i j) (by intro y; rw [he]) x
  have hs := symmetric_resolvent hj
  have hgap' := square_gap hgap hn hG hGe hs hb hd
  have hle := integral_mono ((energy_int hb hd).const_mul (3/4:ℝ))
    (cubicEnergy_int hb hd) (cubicEnergy_ge hs)
  rw [integral_const_mul] at hle
  dsimp only
  rw [weak_cubic hp hJ hG hb hd]
  linarith only [hgap',hle]

end Gaussian

end SharpSlicing

end
