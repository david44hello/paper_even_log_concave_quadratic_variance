-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SteinReduction

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff

namespace Gaussian

variable {n : ℕ}

theorem inner_comm (u v : Scalar n) : inner u v = inner v u := by
  unfold inner
  simp only [mul_comm]

theorem right_multiple (u v : Scalar n) (a : ℝ) :
    inner u (fun x => a*v x) = a * inner u v := by
  unfold inner
  simp only [mul_left_comm (u _) a,integral_const_mul]

theorem left_multiple (u v : Scalar n) (a : ℝ) :
    inner (fun x => a*u x) v = a * inner u v := by
  rw [inner_comm,right_multiple,inner_comm v]

variable {P : ℕ → Scalar n → Scalar n}

theorem cross_series (h : Hermite P) {u v : Scalar n}
    (hu : MemLp u 2 (normal n)) (hv : MemLp v 2 (normal n)) :
    HasSum (fun k : ℕ => ((k:ℝ)+1)⁻¹ * inner (P k u) (P k v)) (inner u (R v)) := by
  have hs := h.parseval u (R v) hu (h.resolvent_L2 _ hv)
  simpa only [h.mehler _ hv,right_multiple] using hs

theorem double_series (h : Hermite P) {u v : Scalar n}
    (hu : MemLp u 2 (normal n)) (hv : MemLp v 2 (normal n)) :
    HasSum (fun k : ℕ => (((k:ℝ)+1)^2)⁻¹ * inner (P k u) (P k v)) (inner (R u) (R v)) := by
  have hs := h.parseval (R u) (R v) (h.resolvent_L2 _ hu) (h.resolvent_L2 _ hv)
  simpa only [h.mehler _ hu,h.mehler _ hv,left_multiple,right_multiple,
    ← mul_assoc,← sq,inv_pow] using hs

theorem adjoint (h : Hermite P) {u v : Scalar n}
    (hu : MemLp u 2 (normal n)) (hv : MemLp v 2 (normal n)) :
    inner (R u) v = inner u (R v) := by
  rw [inner_comm]
  have hs := cross_series h hv hu
  simp_rw [fun k => inner_comm (P k v) (P k u)] at hs
  exact hs.unique (cross_series h hu hv)

theorem covariance (h : Hermite P) {u v : Scalar n} (hu : H1 u) (hv : H1 v)
    (hz : (∫ x, u x ∂normal n) = 0) :
    ∑ i, inner (partialD u i) (R (partialD v i)) = inner u v := by
  have hsum := hasSum_sum (s := Finset.univ) (fun i _ => cross_series h (hu.grad i) (hv.grad i))
  have htail : HasSum (fun k : ℕ => inner (P (k+1) u) (P (k+1) v)) (inner u v) := by
    have hs := h.parseval u v hu.square hv.square
    rw [← hasSum_nat_add_iff' 1] at hs
    simpa [h.zero u hu.square,hz,inner] using hs
  have he (k : ℕ) :
      (∑ i, ((k:ℝ)+1)⁻¹ * inner (P k (partialD u i)) (P k (partialD v i))) =
      inner (P (k+1) u) (P (k+1) v) := by
    rw [← Finset.mul_sum,h.shift _ _ hu hv,inv_mul_cancel_left₀ (by positivity)]
  apply HasSum.unique _ htail
  simpa only [he] using hsum

end Gaussian

end SharpSlicing

end
