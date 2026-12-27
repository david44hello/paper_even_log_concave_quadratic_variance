-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Tests
public import SharpSlicing.Mixed

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Tests

open scoped Matrix
open SharpSlicing.Mixed

/-- The last term may have either sign for a single triple. Summation over i
with j and k fixed is essential before using positivity of A. -/
theorem triple_completion (a b c u h t : ℝ) (hb : 0 < b) (hc : 0 < c) :
    fourth a b c*h^2 + t^2*(u^2/(b*c)) +
      2*t*(u*h*(a^2+a*mid b c+(b^2+c^2)/2)/(b*c)) -
      19/16*((b+c)^2*h^2) - 7*t*(u*h) =
    Mixed.residual a b c*h^2 + (coeff a b c*h-t*u)^2/(b*c) +
      t*(b-c)^2/(b*c)*(u*h) := by
  unfold Mixed.residual coeff mid
  field_simp
  ring

variable {n : ℕ}

theorem contraction_nonneg {A : Mat n} (ha : A.PosSemidef)
    (H : Tensor n) (j k : Fin n) :
    0 ≤ ∑ i, (A * H k) i j * H k i j := by
  let x : Vec n := fun i => H k i j
  have h := ha.dotProduct_mulVec_nonneg x
  rw [star_trivial, dotProduct_comm] at h
  exact h

theorem error_nonneg (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    {A : Mat n} (ha : A.PosSemidef) (H : Tensor n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∑ i, ∑ j, ∑ k, t*(d j-d k)^2/(d j*d k)*((A*H k) i j*H k i j) := by
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro k _
  rw [← Finset.mul_sum]
  exact mul_nonneg (div_nonneg (mul_nonneg ht (sq_nonneg _))
    (mul_pos (hd j) (hd k)).le) (contraction_nonneg ha H j k)

/-- The full diagonal third-derivative contribution after subtracting the
Dirichlet energy and the mixed contraction. All index triples are included. -/
theorem diagonal_tensor_estimate (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    {A : Mat n} (ha : A.PosSemidef) {H : Tensor n} (hH : Symmetric H)
    (t : ℝ) (ht : 0 ≤ t) :
    19/16 * (∑ i, ∑ j, ∑ k, (d j+d k)^2*H k i j^2) +
      7*t*(∑ i, ∑ j, ∑ k, (A*H k) i j*H k i j) ≤
    (∑ i, ∑ j, ∑ k, fourth (d i) (d j) (d k)*H k i j^2) +
      t^2*(∑ i, ∑ j, ∑ k, (A*H k) i j^2/(d j*d k)) +
      2*t*(∑ i, ∑ j, ∑ k, (A*H k) i j*H k i j*
        (d i^2+d i*mid (d j) (d k)+(d j^2+d k^2)/2)/(d j*d k)) := by
  have hres := symmetric_sum d hd (fun i j k => H k i j) hH.1 hH.2
  have herror := error_nonneg d hd ha H ht
  have hsquare : 0 ≤ ∑ i, ∑ j, ∑ k,
      (coeff (d i) (d j) (d k)*H k i j - t*(A*H k) i j)^2/(d j*d k) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      div_nonneg (sq_nonneg _) (mul_pos (hd j) (hd k)).le
  rw [← sub_nonneg, ← sub_sub]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  have hiden (i j k : Fin n) :=
    triple_completion (d i) (d j) (d k) ((A*H k) i j) (H k i j) t (hd j) (hd k)
  simp_rw [hiden]
  simp only [Finset.sum_add_distrib]
  exact add_nonneg (add_nonneg hres hsquare) herror

end Tests

end SharpSlicing

end
