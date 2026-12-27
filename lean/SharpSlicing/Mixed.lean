-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Mixed

def mid (b c : ℝ) := (b+c)/2

def fourth (a b c : ℝ) := a^4/(b*c) + (a^3+a^2*b+a*b^2+b^3)/c

def coeff (a b c : ℝ) := 5/2*b*c - a^2 - a*mid b c

def residual (a b c : ℝ) :=
  fourth a b c - coeff a b c ^ 2 / (b*c) - 19/4 * mid b c ^ 2

def cleared (a b c : ℝ) :=
  a * (a^4 + b * (a^3+a^2*b+a*b^2+b^3) - coeff a b c ^ 2) -
  19/4 * (a*b*c) * mid b c ^ 2

theorem clear (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    a*b*c*residual a b c = cleared a b c := by
  unfold residual fourth cleared
  field_simp

def six (f : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) :=
  f a b c + f b c a + f c a b + f a c b + f c b a + f b a c

/-- Exact polynomial identity, including triples with repeated entries. -/
theorem permutation_identity (a b c : ℝ) :
    six cleared a b c =
      3/2 * (a^3*(b-c)^2+b^3*(c-a)^2+c^3*(a-b)^2) +
      29/8 * (a*b*c) * ((a-b)^2+(b-c)^2+(c-a)^2) := by
  unfold six cleared coeff mid
  ring

theorem six_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 ≤ six residual a b c := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < a*b*c by positivity)
  calc
    0 ≤ six cleared a b c := by rw [permutation_identity]; positivity
    _ = a*b*c * six residual a b c := by
      unfold six
      rw [← clear _ _ _ hb hc, ← clear _ _ _ hc ha, ← clear _ _ _ ha hb,
        ← clear _ _ _ hc hb, ← clear _ _ _ hb ha, ← clear _ _ _ ha hc]
      ring

/-- Sum over all ordered triples without assuming that their indices differ. -/
theorem symmetric_sum {ι : Type*} [Fintype ι] (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (θ : ι → ι → ι → ℝ) (h₁ : ∀ i j k, θ i j k = θ j i k)
    (h₂ : ∀ i j k, θ i j k = θ i k j) :
    0 ≤ ∑ i, ∑ j, ∑ k, residual (d i) (d j) (d k) * θ i j k ^ 2 := by
  let S (f : ι → ι → ι → ℝ) := ∑ i, ∑ j, ∑ k, f i j k
  have swap₁ (f : ι → ι → ι → ℝ) : S (fun i j k => f j i k) = S f := by
    unfold S
    rw [Finset.sum_comm]
  have swap₂ (f : ι → ι → ι → ℝ) : S (fun i j k => f i k j) = S f := by
    unfold S
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  let f := fun i j k => residual (d i) (d j) (d k) * θ i j k ^ 2
  have hcyc : S (fun i j k => f j k i) = S f :=
    (swap₁ (fun i j k => f i k j)).trans (swap₂ f)
  have hcyc' : S (fun i j k => f k i j) = S f :=
    (swap₂ (fun i j k => f j i k)).trans (swap₁ f)
  have hrev : S (fun i j k => f k j i) = S f :=
    (swap₁ (fun i j k => f k i j)).trans hcyc'
  have hsum : 0 ≤ S f + S (fun i j k => f j k i) + S (fun i j k => f k i j) +
      S (fun i j k => f i k j) + S (fun i j k => f k j i) + S (fun i j k => f j i k) := by
    unfold S
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => ?_
    have h := mul_nonneg (six_nonneg (hd i) (hd j) (hd k)) (sq_nonneg (θ i j k))
    have ha := (h₁ i j k).trans (h₂ j i k)
    have hb := (h₂ i j k).trans (h₁ i k j)
    have hc := hb.trans (h₂ k i j)
    dsimp only [f]
    rw [← ha, ← hb, ← h₂ i j k, ← hc, ← h₁ i j k]
    simpa only [six, add_mul] using h
  rw [hcyc, hcyc', swap₂ f, hrev, swap₁ f] at hsum
  change 0 ≤ S f
  linarith

/-- Final inference in Lemma 2.2. The two curvature pairings retain opposite signs. -/
theorem test_bound {u z F du xi dPair xiPair : ℝ}
    (hu : 0 ≤ u) (hmixed : 7/2*z ≤ 1 + dPair - xiPair)
    (hcs : (dPair - xiPair)^2 ≤ du + xi)
    (hfourth : du + xi ≤ 1 + u - 19/4*F)
    (hpoincare : 2*u ≤ 4*F) :
    (0 ≤ u ∧ u ≤ 8/11) ∧ 7/2*z ≤ 1 + Real.sqrt (1-11*u/8) := by
  have h : (dPair - xiPair)^2 ≤ 1-11*u/8 := by linarith
  have hroot := (Real.le_sqrt_of_sq_le h)
  exact ⟨⟨hu, by linarith [sq_nonneg (dPair - xiPair)]⟩, by linarith⟩

end Mixed

end SharpSlicing

end
