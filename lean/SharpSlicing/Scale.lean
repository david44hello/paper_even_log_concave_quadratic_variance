-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ResolventBound

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

/-- Unnormalized form of the scalar comparison.
a=tr(A²), c=tr(C²), w=K-c. All six energy quantities have the same units. -/
theorem scale_comparison {a u z p q c v K : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hu : 0 ≤ u/a) (hu' : u/a ≤ 8/11)
    (hz : 7/2*(z/a) ≤ 1 + Real.sqrt (1-11*(u/a)/8))
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hcauchy : (a-p)^2 ≤ a*c)
    (hzp : 3*p ≤ z) (hpq : p^2 ≤ q*z)
    (hK : K ≤ a-p-q+u/6+3*v/2)
    (hv : 5*v/2 ≤ (K-c)/4+v+q-4*q^2/a) :
    K ≤ (549/400) * c := by
  have hc' : 0 ≤ c/a := div_nonneg hc ha.le
  have hcp : 1-p/a ≤ Real.sqrt (c/a) := by
    apply Real.le_sqrt_of_sq_le
    rw [show 1-p/a = (a-p)/a by field_simp, div_pow, div_le_div_iff₀ (pow_pos ha 2) ha]
    linarith only [mul_le_mul_of_nonneg_right hcauchy ha.le]
  have h1 : 3*(p/a) ≤ z/a := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hzp ha.le
  have h2 : (p/a)^2 ≤ (q/a)*(z/a) := by
    rw [div_pow,div_mul_div_comm,← sq]
    exact div_le_div_of_nonneg_right hpq (sq_nonneg _)
  have h3 : K/a ≤ 1 - p/a - q/a + u/a/6 + 3*(v/a)/2 := by
    convert div_le_div_of_nonneg_right hK ha.le using 1
    field_simp
  have h4 : 5*(v/a)/2 ≤ (K/a-Real.sqrt (c/a)^2)/4+v/a+q/a-4*(q/a)^2 := by
    rw [Real.sq_sqrt hc']
    convert div_le_div_of_nonneg_right hv ha.le using 1 <;> field_simp
  have h := resolvent_bound hu hu' (div_nonneg hp ha.le) (div_nonneg hq ha.le)
    hz h1 h2 hcp h3 h4
  rw [Real.sq_sqrt hc',← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right ha).mp h

/-- The upper centered product estimates in a form suited to the scale comparison. -/
theorem combine_centered {a c p q K u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : c ≤ K)
    (hK : K ≤ a-p-q+Real.sqrt (u*v))
    (hG : 5*v/2 ≤ Real.sqrt ((K-c)*v)+q-4*q^2/a) :
    K ≤ a-p-q+u/6+3*v/2 ∧ 5*v/2 ≤ (K-c)/4+v+q-4*q^2/a := by
  have hs : Real.sqrt (u*v) ≤ u/6 + 3*v/2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith,by nlinarith only [sq_nonneg (u-9*v)]⟩
  have ht : Real.sqrt ((K-c)*v) ≤ (K-c)/4+v := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith,by nlinarith only [sq_nonneg (K-c-4*v)]⟩
  exact ⟨by linarith only [hs,hK],by linarith only [ht,hG]⟩

end SharpSlicing

end
