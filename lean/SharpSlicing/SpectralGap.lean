-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Mehler

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Gaussian

variable {n : ℕ} {P : ℕ → Scalar n → Scalar n}

local instance normal_gap_prob (n : ℕ) : IsProbabilityMeasure (normal n) := by
  unfold normal
  infer_instance

theorem variance_identity {u : Scalar n} (hu : MemLp u 2 (normal n)) :
    (∫ x, (u x - (∫ y, u y ∂normal n))^2 ∂normal n) =
      inner u u - (∫ y, u y ∂normal n)^2 := by
  let m := ∫ y, u y ∂normal n
  have hi := hu.integrable (by norm_num)
  have h2 : Integrable (fun x => u x*u x) (normal n) := hu.integrable_mul hu
  have h3 : Integrable (fun x => u x*u x-2*m*u x) (normal n) := h2.sub (hi.const_mul _)
  have he (x : Vec n) : (u x-m)^2 = u x*u x-2*m*u x + m^2 := by ring
  change (∫ x, (u x-m)^2 ∂normal n) = inner u u - m^2
  simp_rw [he]
  rw [integral_add h3 (integrable_const _),integral_sub h2 (hi.const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold inner m
  ring

theorem even_gap (h : Hermite P) {u : Scalar n} (hu : H1 u)
    (he : ∀ x, u (-x) = u x) :
    2 * (∫ x, (u x - (∫ y, u y ∂normal n))^2 ∂normal n) ≤
      ∑ i, ∫ x, (partialD u i x)^2 ∂normal n := by
  let b := fun k => inner (P k u) (P k u)
  have hb0 : b 0 = (∫ x, u x ∂normal n)^2 := by
    simp [b,h.zero u hu.square,inner,sq]
  have hb1 : b 1 = 0 := by
    simp [b,h.even u hu.square he 1 odd_one,inner]
  have hs : HasSum b (inner u u) := h.parseval u u hu.square hu.square
  have ht : HasSum (fun k : ℕ => (k:ℝ)*b k) (energy u u) := h.gradient u u hu hu
  rw [← hasSum_nat_add_iff' 1] at hs ht
  simp only [Finset.sum_range_one, hb0, Nat.cast_zero,zero_mul,sub_zero] at hs ht
  rw [variance_identity hu.square]
  suffices hle : 2 * (inner u u - (∫ x, u x ∂normal n)^2) ≤ energy u u by
    simpa only [energy,inner,sq] using hle
  apply hasSum_le _ (hs.mul_left 2) ht
  intro k
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp [hb1]
  · have hb : 0 ≤ b (k+1) := integral_nonneg fun _ => mul_self_nonneg _
    apply mul_le_mul_of_nonneg_right _ hb
    exact_mod_cast (show 2 ≤ k+1 by omega)

theorem even_gaussian_gap (spec : ∀ n : ℕ, 1 ≤ n →
    ∃ P : ℕ → Scalar n → Scalar n, Hermite P) : Published.EvenGaussianGap := by
  intro n hn u hs he hu hg
  obtain ⟨P,h⟩ := spec n hn
  exact even_gap h (u := u) ⟨hs,hu,hg⟩ he

end Gaussian

end SharpSlicing

end
