-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Point

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Bracket

def Jtest (k z x A S d l : ℝ) :=
  k*z*(1+x)^2/(4*S) +
    11*l*(2*(1-x)+A+d*(1+x)/S-(11/k*l)*(4+A+z))

theorem Jtest_lower {k z x A S d l : ℝ} (hk : 11 ≤ k) (hz : 0 < z)
    (hx : 1/2 < x) (hd : d = z*x) (hs : 1 ≤ S) (hs' : S ≤ 13/12)
    (hA : (1-x)^2 ≤ A*x) (hl : 0 ≤ l) (hl' : l ≤ 1/6) :
    k*z*(1+x)^2/(4*S) + 11*l*(2*(1-x)+A-l*(4+A)) ≤ Jtest k z x A S d l := by
  have hxp : 0 < x := by linarith
  have hAp : 0 ≤ A := nonneg_of_mul_nonneg_left (le_trans (sq_nonneg _) hA) hxp
  have hbeta : 11/k*l ≤ l :=
    mul_le_of_le_one_left hl ((div_le_one (by linarith : 0 < k)).mpr hk)
  have h1 : l*z ≤ d*(1+x)/S := by
    rw [le_div_iff₀ (by linarith : 0 < S),hd]
    have hls : l*S ≤ x*(1+x) := by
      nlinarith [mul_le_mul hl' hs' (by linarith : 0 ≤ S) (by norm_num : (0:ℝ) ≤ 1/6)]
    linarith only [mul_le_mul_of_nonneg_left hls hz.le]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 11*l)
  linarith only [h1, mul_le_mul_of_nonneg_right hbeta (show 0 ≤ 4+A+z by linarith)]

theorem width_term {p x S s : ℝ} (hs : 1 ≤ S) (hx : 0 < x) (hp : 0 ≤ p)
    (hpx : p*(S+x) ≤ 2) (hcov : x*(1+x)/S^2 ≤ s) :
    2*x*(1+x)/S^2 - p*(1+x)^2/S*x ≤ (2-p*(S+x))*s := by
  have hS : 0 < S := by linarith
  have hSx : S+x ≤ S*(1+x) := by nlinarith
  calc
    _ = (2-p*(S*(1+x)))*(x*(1+x)/S^2) := by field_simp
    _ ≤ (2-p*(S+x))*(x*(1+x)/S^2) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left hSx hp) _)
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hcov (sub_nonneg.mpr hpx)

/-- The normalized pointwise estimate derived from the width moments and
the family of mixed variance dual tests. The z = 0 case does not use ratios. -/
theorem positive_width {k d z x A s b pair : ℝ} (hk : 11 ≤ k) (hz : 0 < z)
    (hx : d = z*x) (hd : 0 ≤ d) (hkz : k*z ≤ 1) (hkd : (k+1)*d ≤ 1)
    (hcs : (d-z)^2 ≤ A*z*d) (hvar : k*A*z ≤ 4*z + A*z + z^2)
    (hcov : x*(1+x)/(1+d)^2 ≤ s)
    (hb : b/z = 2 - pair/z + (2-k*z*(1+d+x))*s)
    (htest : ∀ l : ℝ, 0 ≤ l → l ≤ 1/6 →
      pair/z ≤ 549/100 * (1 + A/4 - Jtest k z x A (1+d) d l)) :
    z/100 ≤ b := by
  obtain ⟨hAx,hA,hx2,hS,h2⟩ := ranges hk hz hx hd hkz hkd hcs hvar
  have hk' : 0 < k := by linarith
  have hpx : k*z*x = k*d := by rw [hx]; ring
  have hw := width_term (by linarith : 1 ≤ 1+d) (by linarith : 0 < x)
    (by positivity : 0 ≤ k*z) h2 hcov
  have goal : 1/100 ≤ b/z := by
    apply numerical hx2 hd (rfl : 1+d = 1+d) hS (by positivity : 0 ≤ k*z)
      (by nlinarith only [hpx, mul_le_mul_of_nonneg_right hk hd])
      (by linarith only [hpx, hkd,hd]) hAx hA
    intro l hl hl'
    have hJ := Jtest_lower hk hz hx2 hx (by linarith : 1 ≤ 1+d) hS hAx hl hl'
    have ht := htest l hl hl'
    have he : k*z*(1+x)^2/(4*(1+d)) = k*z*(1+x)^2/(1+d)/4 := by
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [he] at hJ
    linarith only [hb,hw,hJ,ht]
  linarith only [(le_div_iff₀ hz).mp goal]

end Bracket

end SharpSlicing

end
