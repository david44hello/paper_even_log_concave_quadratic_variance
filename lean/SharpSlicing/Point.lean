-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.PointSmall
public import SharpSlicing.PointLarge

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Bracket

/-- Width fluctuation and reciprocal fluctuation control the variance ratio. -/
theorem ranges {k d z x A : ℝ} (hk : 11 ≤ k) (hz : 0 < z)
    (hx : d = z*x) (hd : 0 ≤ d) (hkz : k*z ≤ 1) (hkd : (k+1)*d ≤ 1)
    (hcs : (d-z)^2 ≤ A*z*d) (hvar : k*A*z ≤ 4*z + A*z + z^2) :
    (1-x)^2 ≤ A*x ∧ A ≤ 9/22 ∧ 1/2 < x ∧ 1+d ≤ 13/12 ∧ k*z*(1+d+x) ≤ 2 := by
  have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_right (hx ▸ hd) hz
  have hz1 : z ≤ 1/11 := by nlinarith
  have hS : 1+d ≤ 13/12 := by nlinarith
  have hAx : (1-x)^2 ≤ A*x := by
    apply le_of_mul_le_mul_left _ (pow_pos hz 2)
    rw [hx] at hcs
    linarith only [hcs]
  have hA : A ≤ 9/22 := by
    have h := le_of_mul_le_mul_left (show z*((k-1)*A) ≤ z*(4+z) by linarith only [hvar]) hz
    by_contra! hbad
    nlinarith
  have hx2 : 1/2 < x := by
    by_contra! hsmall
    nlinarith [mul_le_mul_of_nonneg_right hA hx0, sq_nonneg (x-1/2)]
  refine ⟨hAx,hA,hx2,hS,?_⟩
  have hdx : k*z*x = k*d := by rw [hx]; ring
  nlinarith only [hdx, hkd, mul_le_mul_of_nonneg_right hkz (show 0 ≤ 1+d by linarith)]

theorem absorb_width {x d S p : ℝ} (hx : 1/2 < x) (hxt : x ≤ 9/8)
    (hd : 0 ≤ d) (hS : S = 1+d) (hSu : S ≤ 13/12)
    (hp : 0 ≤ p) (hpx : 11*d ≤ p*x) :
    2*x*(1+x) ≤ 2*x*(1+x)/S^2 + p*(1+x)^2/S*(549/400-x) := by
  have hSp : 0 < S := by linarith
  have hdiv : 1 - 2*d ≤ 1/S^2 := by
    rw [le_div_iff₀ (by positivity)]
    rw [hS]
    nlinarith [sq_nonneg d, pow_nonneg hd 3]
  have hq : 2*x*(1+x) * (1-2*d) ≤ 2*x*(1+x)/S^2 := by
    rw [div_eq_mul_one_div]
    have hx0 : 0 < x := by linarith
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  have h44 : 44*d ≤ p*(1+x)^2 :=
    by nlinarith [mul_nonneg hp (sq_nonneg (x-1))]
  have hlow : 10*d ≤ p*(1+x)^2/S*(549/400-x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hSp]
    nlinarith only [mul_le_mul h44 (show 99/400 ≤ 549/400-x by linarith)
      (by norm_num) (by positivity), mul_le_mul_of_nonneg_left hSu hd,hd]
  have h10 : 4*x*(1+x) ≤ 10 := by nlinarith
  linarith only [hlow,hq,mul_le_mul_of_nonneg_right h10 hd]

/-- Numerical part of Proposition 9.1, all three ranges and both signs. -/
theorem numerical {x d S p A b : ℝ} (hx : 1/2 < x)
    (hd : 0 ≤ d) (hS : S = 1+d) (hSu : S ≤ 13/12)
    (hp : 0 ≤ p) (hpx : 11*d ≤ p*x) (hpx' : p*x ≤ 1)
    (hAl : (1-x)^2 ≤ A*x) (hAu : A ≤ 9/22)
    (hb : ∀ l : ℝ, 0 ≤ l → l ≤ 1/6 →
      2-549/100 + 2*x*(1+x)/S^2 + p*(1+x)^2/S*(549/400-x)
      + 549/100 * (11*l*(2*(1-x)+A-l*(4+A))-A/4) ≤ b) :
    1/100 ≤ b := by
  rcases le_total x (9/8) with hsmall | hlarge
  · apply point_small hx hsmall hAl
    intro l hl hu
    linarith only [hb l hl hu, absorb_width hx hsmall hd hS hSu hp hpx]
  · apply point_large hlarge hAu (by linarith : 1 ≤ S) hSu hp hpx'
    linarith only [hb 0 le_rfl (by norm_num)]

end Bracket

end SharpSlicing

end
