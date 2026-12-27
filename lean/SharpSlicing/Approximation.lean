-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Growth
public import SharpSlicing.Variance

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Variance

variable {n : ℕ}

theorem radial_integrable (n k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Vec n => ‖x‖^k * Real.exp (-b * ‖x‖)) := by
  rcases subsingleton_or_nontrivial (Vec n) with h | h
  · have : CompactSpace (Vec n) := Finite.compactSpace
    exact (show Continuous (fun x : Vec n => ‖x‖^k * Real.exp (-b * ‖x‖)) by
      fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · rw [MeasureTheory.integrable_fun_norm_addHaar volume
      (f := fun t : ℝ => t^k * Real.exp (-b*t))]
    let m := Module.finrank ℝ (Vec n) - 1
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1:ℝ)) (s := ((m+k:ℕ):ℝ))
      (b := b) (by have h0 := Nat.cast_nonneg (α := ℝ) (m+k); linarith) zero_lt_one hb
    simpa only [m, Real.rpow_one, Real.rpow_natCast, pow_add, mul_assoc, neg_mul, smul_eq_mul]
      using h

def quadSize (D : Mat n) : ℝ := ∑ i, ∑ j, |D i j|

theorem quad_le (D : Mat n) (x : Vec n) :
    |quad D x| ≤ quadSize D * ‖x‖^2 := by
  unfold quad quadSize
  simp only [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_mul,sq,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _))
    (norm_le_pi_norm x j) (abs_nonneg _) (by positivity)

theorem avg_limit {f : Density n} (p : ℕ → Density n) {a b : ℝ} (_ha : 0 < a) (hb : 0 < b)
    (hp : ∀ j, Law (p j))
    (hae : ∀ᵐ x ∂volume, Tendsto (fun j => p j x) atTop (𝓝 (f x)))
    (hdom : ∀ j x, p j x ≤ a * Real.exp (-b * ‖x‖))
    (Y : Vec n → ℝ) (hY : Measurable Y) (C : ℝ) (k : ℕ)
    (hbound : ∀ x, |Y x| ≤ C * ‖x‖^k) :
    Tendsto (fun j => avg (p j) Y) atTop (𝓝 (avg f Y)) := by
  apply tendsto_integral_of_dominated_convergence (fun x : Vec n =>
    C*a * (‖x‖^k * Real.exp (-b * ‖x‖)))
  · exact fun j => (hY.mul (hp j).upper.measurable).aestronglyMeasurable
  · exact (radial_integrable n k hb).const_mul _
  · intro j
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((hp j).nonneg x)]
    convert mul_le_mul (hbound x) (hdom j x) ((hp j).nonneg x)
      ((abs_nonneg _).trans (hbound x)) using 1
    ring
  · filter_upwards [hae] with x hx using tendsto_const_nhds.mul hx

theorem var_eq_sub {f : Density n} (hf : Law f) (Y : Vec n → ℝ)
    (h1 : Integrable (fun x => Y x * f x)) (h2 : Integrable (fun x => Y x ^ 2 * f x)) :
    var f Y = avg f (fun x => Y x^2) - (avg f Y)^2 := by
  let c := avg f Y
  have he (x : Vec n) : (Y x-c)^2 * f x =
      (Y x^2 * f x - (2*c)*(Y x*f x)) + c^2*f x := by ring
  change (∫ x, (Y x-c)^2 * f x) = _ - c^2
  simp_rw [he]
  have hsub : Integrable (fun x => Y x^2 * f x - 2*c*(Y x*f x)) := h2.sub (h1.const_mul _)
  rw [integral_add hsub (hf.int.const_mul (c^2)),
    integral_sub h2 (h1.const_mul _),integral_const_mul,integral_const_mul,hf.mass]
  unfold c avg
  ring

theorem int_quad_pow {f : Density n} (hf : Law f) (D : Mat n) (k : ℕ) :
    Integrable (fun x => quad D x ^ k * f x) := by
  obtain ⟨R,hp,hR⟩ := hf.norm_control
  refine hf.int_polynomial (Y := fun x => quad D x ^ k)
    (by unfold quad; fun_prop) ((quadSize D * R^2)^k) (2*k) ?_
  intro x hx
  have hq : 0 ≤ quadSize D := by unfold quadSize; positivity
  have hu := hf.potential_nonneg hx
  rw [abs_pow, pow_mul, ← mul_pow, mul_assoc, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((quad_le D x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR x hx) 2) hq)) k

theorem approximation_limit {f : Density n} (hf : Law f)
    (p : ℕ → Density n) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hreg : ∀ j, RegularLaw (p j))
    (hae : ∀ᵐ x ∂volume, Tendsto (fun j => p j x) atTop (𝓝 (f x)))
    (hdom : ∀ j x, p j x ≤ a * Real.exp (-b * ‖x‖)) :
    Tendsto (fun j => (cov (p j) * cov (p j)).trace) atTop (𝓝 (cov f * cov f).trace) ∧
      ∀ D : Mat n, Tendsto (fun j => var (p j) (quad D)) atTop (𝓝 (var f (quad D))) := by
  have hp (j : ℕ) : Law (p j) := by
    obtain ⟨_,_,_,h⟩ := hreg j
    exact h.1
  have ht (i j : Fin n) : Tendsto (fun r => cov (p r) i j) atTop (𝓝 (cov f i j)) := by
    refine avg_limit p ha hb hp hae hdom (fun x => x i*x j) (by fun_prop) 1 2 ?_
    intro x
    rw [one_mul,sq,abs_mul]
    exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm x j) (abs_nonneg _) (norm_nonneg _)
  constructor
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (ht i j).mul (ht j i)
  · intro D
    have hq : Measurable (quad D) := by unfold quad; fun_prop
    have h1 := avg_limit p ha hb hp hae hdom (quad D) hq _ _ (quad_le D)
    have h2 := avg_limit p ha hb hp hae hdom (fun x => quad D x ^ 2)
      (hq.pow_const 2) (quadSize D ^ 2) 4 (by
        intro x
        rw [abs_pow]
        have h := pow_le_pow_left₀ (abs_nonneg _) (quad_le D x) 2
        rwa [mul_pow,← pow_mul] at h)
    have he {g : Density n} (hg : Law g) :
        var g (quad D) = avg g (fun x => quad D x^2) - avg g (quad D)^2 :=
      var_eq_sub hg _ (by simpa only [pow_one] using int_quad_pow hg D 1) (int_quad_pow hg D 2)
    simp_rw [he hf, he (hp _)]
    exact h2.sub (h1.pow 2)

end Variance

end SharpSlicing

end
