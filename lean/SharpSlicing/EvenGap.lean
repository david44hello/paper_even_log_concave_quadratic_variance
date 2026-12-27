-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.MeanPositive
public import SharpSlicing.Diagonal
public import SharpSlicing.Rotation

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff
open Tests

namespace Published

/-- The scalar even Gaussian Poincaré inequality. This is the standard Gaussian
specialization of Cordero-Erausquin, Fradelizi and Maurey, Remark 1 (14).
Subtracting the mean leaves the gradient unchanged. -/
def EvenGaussianGap : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ u : Vec n → ℝ, ContDiff ℝ ∞ u → (∀ x, u (-x) = u x) →
    MemLp u 2 (normal n) → (∀ i, MemLp (partialD u i) 2 (normal n)) →
    2 * (∫ x, (u x - (∫ y, u y ∂normal n))^2 ∂normal n) ≤
      ∑ i, ∫ x, (partialD u i x)^2 ∂normal n

end Published

namespace Tests

variable {n : ℕ}

local instance normal_prob (n : ℕ) : IsProbabilityMeasure (normal n) := by
  unfold normal
  infer_instance

theorem integral_frob {F : Tests.Field n} (h : Entries (normal n) 2 F) :
    (∫ x, frobSq (F x) ∂normal n) =
      ∑ i, ∑ j, ∫ x, F x i j ^ 2 ∂normal n := by
  have hi (i j : Fin n) : Integrable (fun x => F x i j ^ 2) (normal n) :=
    (memLp_two_iff_integrable_sq (h i j).aestronglyMeasurable).mp (h i j)
  unfold frobSq
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j

theorem field_gap (hp : Published.EvenGaussianGap) (hn : 1 ≤ n)
    {W : Tests.Field n} (hs : Smooth W) (he : ∀ x, W (-x) = W x)
    (hw : Entries (normal n) ⊤ W) (hd : GradL2 (normal n) W) :
    2*centeredSq (normal n) W ≤ ∑ i, ∫ x, frobSq (slots W x i) ∂normal n := by
  have hc : Entries (normal n) 2 (fun x => W x - mean (normal n) W) :=
    (hw.sub (Entries.const _)).mono le_top
  rw [centeredSq,integral_frob hc]
  simp_rw [fun i => integral_frob (hd i)]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  exact hp hn (fun x => W x i j) (hs i j) (by intro x; rw [he])
    ((hw i j).mono_exponent le_top) (fun k => hd k i j)

theorem square_gap (hp : Published.EvenGaussianGap) (hn : 1 ≤ n)
    {J : Tests.Field n} (hs : Smooth J) (he : ∀ x, J (-x) = J x)
    (hsym : ∀ x, (J x).IsSymm) (hw : Entries (normal n) ⊤ J)
    (hd : GradL2 (normal n) J) :
    2*fluct J ≤ ∫ x, energy (J x) (slots J x) ∂normal n := by
  let W := fun x => J x * J x
  have hW : Smooth W := hs.mul hs
  have hWsym (x) : (W x).IsSymm := by
    simp [W,Matrix.IsSymm,Matrix.transpose_mul,(hsym x).eq]
  have hslot (x : Vec n) (i : Fin n) : (slots W x i).IsSymm := by
    apply Matrix.IsSymm.ext
    intro j k
    have hfun : (fun z => W z k j) = fun z => W z j k :=
      funext fun z => (hWsym z).apply j k
    change partialD (fun z => W z k j) i x = partialD (fun z => W z j k) i x
    rw [hfun]
  have hid (x : Vec n) (i : Fin n) :
      frobSq (slots W x i) = (diff2 (J x) (slots J x i)*diff2 (J x) (slots J x i)).trace := by
    rw [frob_trace,(hslot x i).eq]
    unfold W
    rw [slots_sq hs]
  have hdw : GradL2 (normal n) W := hd.mul hd hs hs hw hw
  have hi (i : Fin n) : Integrable (fun x => frobSq (slots W x i)) (normal n) := by
    have h := memLp_one_iff_integrable.mp ((hdw i).mul (hdw i) 1).trace
    simpa only [frob_trace,fun x => (hslot x i).eq] using h
  have h := field_gap hp hn hW (by intro x; simp only [W,he]) hw.square hdw
  rw [← integral_finsetSum _ (fun i _ => hi i)] at h
  simp_rw [hid] at h
  exact h

end Tests

end SharpSlicing

end
