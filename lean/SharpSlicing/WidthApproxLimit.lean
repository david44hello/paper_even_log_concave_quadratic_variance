-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.WidthApproxSmooth
public import SharpSlicing.Approximation

@[expose] public section
noncomputable section

namespace SharpSlicing.WidthApprox

open MeasureTheory Filter Set
open scoped Topology ContDiff

section

/- Each observable below has at most a simple pole at zero width.
It is convenient to work with the unnormalized width s, keeping the
target mean r fixed even on the smooth approximants. -/

variable {n : ℕ} {Y : Vec n → ℝ → ℝ} {F : ℝ → ℝ} {r : ℝ}

def Test (Y : Vec n → ℝ → ℝ) : Prop :=
  ∃ (Q : Density n) (P : ℝ → ℝ) (D : ℝ), Continuous Q ∧ Continuous P ∧
    (∀ x, |Q x| ≤ D * ‖x‖ ^ 2) ∧
    (∀ x s, 0 < s → Y x s * s = Q x * s + P s)

theorem Test.one : Test (fun (_ : Vec n) (_ : ℝ) => 1) := by
  refine ⟨fun _ => 0, id, 0, continuous_const, continuous_id, ?_, ?_⟩ <;> simp

theorem Test.coord (i j : Fin n) : Test (fun (x : Vec n) (_ : ℝ) => x i * x j) := by
  refine ⟨fun x => x i * x j, fun _ => 0, 1, by fun_prop, continuous_const, ?_, by simp⟩
  intro x
  rw [one_mul, sq, abs_mul]
  exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm x j)
    (abs_nonneg _) (norm_nonneg _)

theorem Test.mixed (A : Mat n) (hF : WidthDual.IsTest F) (hr : 0 < r) :
    Test (fun x s => quad A x + F (s / r)) := by
  obtain ⟨c,d,e,he⟩ := hF
  refine ⟨quad A, fun s => (c + d * (s / r)) * s + e * r, Variance.quadSize A,
    by unfold quad; fun_prop, by fun_prop, Variance.quad_le A, ?_⟩
  intro x s hs
  dsimp only
  rw [he]
  field_simp

theorem Test.energy (hF : WidthDual.IsTest F) (hr : 0 < r) :
    Test (fun (_ : Vec n) s => s / r * deriv F (s / r)) := by
  obtain ⟨c,d,e,he⟩ := hF
  refine ⟨fun _ => 0, fun s => d * (s / r) * s - e * r, 0, continuous_const,
    by fun_prop, by simp, ?_⟩
  intro x s hs
  dsimp only
  have hp := div_pos hs hr
  have hd := (((hasDerivAt_id' (s / r)).const_mul d).const_add c).fun_add
    ((hasDerivAt_inv hp.ne').const_mul e)
  rw [show F = _ from funext he, hd.deriv]
  field_simp
  ring

theorem Test.bound (hY : Test Y) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x s, 0 < s → s ≤ B →
      |Y x s| * s ≤ D * (1 + ‖x‖ ^ 2) := by
  obtain ⟨Q,P,D,_,hP,hQ,he⟩ := hY
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := B)).exists_bound_of_continuousOn
    hP.continuousOn
  refine ⟨|D * B| + |M|, by positivity, fun x s hs hsB => ?_⟩
  have hD := (abs_nonneg _).trans (hQ x)
  have hP' : |P s| ≤ M := hM s ⟨hs.le, hsB⟩
  calc
    _ = |Y x s * s| := by rw [abs_mul, abs_of_pos hs]
    _ ≤ |Q x * s| + |P s| := by rw [he x s hs]; exact abs_add_le _ _
    _ ≤ D * ‖x‖ ^ 2 * B + M := by
      rw [abs_mul, abs_of_pos hs]
      exact add_le_add (mul_le_mul (hQ x) hsB hs.le hD) hP'
    _ = M + D * B * ‖x‖ ^ 2 := by ring
    _ ≤ _ := by
      rw [mul_add, mul_one]
      exact add_le_add ((le_abs_self M).trans (le_add_of_nonneg_left (abs_nonneg _)))
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
          (le_add_of_nonneg_right (abs_nonneg _))) (sq_nonneg _))

theorem Test.continuous (hY : Test Y) {w : Density n} (hw : Continuous w) (hp : ∀ x, 0 < w x) :
    Continuous (fun x => Y x (w x)) := by
  obtain ⟨Q,P,_,hQ,hP,_,he⟩ := hY
  have h (x : Vec n) : Y x (w x) = (Q x * w x + P (w x)) / w x :=
    (eq_div_iff (hp x).ne').mpr (he x _ (hp x))
  simp_rw [h]
  exact ((hQ.mul hw).add (hP.comp hw)).div hw (fun x => (hp x).ne')

theorem Test.tendsto (hY : Test Y) (x : Vec n) {w : ℕ → ℝ} {s : ℝ}
    (hw : Tendsto w atTop (𝓝 s)) (hs : 0 < s) (hp : ∀ i, 0 < w i) :
    Tendsto (fun i => Y x (w i)) atTop (𝓝 (Y x s)) := by
  obtain ⟨Q,P,_,_,hP,_,he⟩ := hY
  have h (u : ℝ) (hu : 0 < u) : Y x u = (Q x * u + P u) / u :=
    (eq_div_iff hu.ne').mpr (he x u hu)
  simp_rw [fun i => h (w i) (hp i), h s hs]
  exact ((hw.const_mul _).add ((hP.tendsto s).comp hw)).div hw hs.ne'

end

/- A common envelope for unnormalized densities and their widths.
The second case of the limit covers both the boundary of the slice
and points outside the effective domain of the original potential. -/

variable {n k : ℕ} {g w : Density n} {q h : ℕ → Density n}
  {A B b r : ℝ} {Y Z : Vec n → ℝ → ℝ}

structure Approx (g w : Density n) (k : ℕ) (q h : ℕ → Density n) (A B b : ℝ) : Prop where
  order : 3 ≤ k
  factor : 0 < A
  rate : 0 < b
  pos : ∀ j x, 0 < q j x
  width : ∀ j x, 0 < h j x ∧ h j x ≤ B
  cont : ∀ j, Continuous (q j)
  width_cont : ∀ j, Continuous (h j)
  bound : ∀ j x, q j x ≤ A * Real.exp (-b * ‖x‖) * h j x ^ k
  limit : ∀ᵐ x ∂volume,
    (0 < w x ∧ Tendsto (fun j => h j x) atTop (𝓝 (w x)) ∧
      Tendsto (fun j => q j x) atTop (𝓝 (g x))) ∨
    (g x = 0 ∧ Tendsto (fun j => h j x) atTop (𝓝 0))

private theorem polynomial_integrable (n : ℕ) (hb : 0 < b) (D : ℝ) :
    Integrable (fun x : Vec n => D * (1 + ‖x‖ ^ 2) ^ 2 * Real.exp (-b * ‖x‖)) := by
  have h := ((Variance.radial_integrable n 0 hb).add
    ((Variance.radial_integrable n 2 hb).const_mul 2)).add (Variance.radial_integrable n 4 hb)
  refine (h.const_mul D).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply]
  ring

private theorem product_bound (ha : Approx g w k q h A B b) (hY : Test Y) (hZ : Test Z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j x,
      ‖Y x (h j x) * Z x (h j x) * q j x‖ ≤
        D * (1 + ‖x‖ ^ 2) ^ 2 * Real.exp (-b * ‖x‖) * h j x ^ (k - 2) := by
  obtain ⟨E,hE,hY'⟩ := hY.bound B
  obtain ⟨F,hF,hZ'⟩ := hZ.bound B
  have hA := ha.factor
  refine ⟨E * F * A, by positivity, fun j x => ?_⟩
  obtain ⟨hp,hB⟩ := ha.width j x
  have hy := hY' x _ hp hB
  have hz := hZ' x _ hp hB
  have hk := ha.order
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (ha.pos j x)]
  calc
    _ ≤ |Y x (h j x)| * |Z x (h j x)| * (A * Real.exp (-b * ‖x‖) * h j x ^ k) :=
      mul_le_mul_of_nonneg_left (ha.bound j x) (by positivity)
    _ = (|Y x (h j x)| * h j x) * (|Z x (h j x)| * h j x) *
          (A * Real.exp (-b * ‖x‖) * h j x ^ (k - 2)) := by
      rw [show h j x ^ k = h j x ^ (k - 2) * h j x ^ 2 by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]]
      ring
    _ ≤ (E * (1 + ‖x‖ ^ 2)) * (F * (1 + ‖x‖ ^ 2)) *
          (A * Real.exp (-b * ‖x‖) * h j x ^ (k - 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hy hz (by positivity) (by positivity))
        (by positivity)
    _ = _ := by ring

private theorem dominated {f : ℕ → Density n} {g M : Density n}
    (hm : ∀ j, Continuous (f j)) (hi : Integrable M)
    (hb : ∀ j x, ‖f j x‖ ≤ M x)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    (∀ j, Integrable (f j)) ∧ Integrable g ∧
      Tendsto (fun j => ∫ x, f j x) atTop (𝓝 (∫ x, g x)) := by
  have hmeas (j : ℕ) : AEStronglyMeasurable (f j) volume :=
    (hm j).aestronglyMeasurable
  refine ⟨fun j => hi.mono' (hmeas j) (ae_of_all _ (hb j)),
    hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas hl) ?_,
    tendsto_integral_of_dominated_convergence M hmeas hi (fun j => ae_of_all _ (hb j)) hl⟩
  filter_upwards [hl] with x hx
  exact le_of_tendsto hx.norm (Eventually.of_forall fun j => hb j x)

/-- The product estimate retains a factor of width to the power k - 2.
It vanishes on the limiting boundary even for k = 3. -/
theorem Approx.products (ha : Approx g w k q h A B b) (hY : Test Y) (hZ : Test Z) :
    (∀ j, Integrable (fun x => Y x (h j x) * Z x (h j x) * q j x)) ∧
    Integrable (fun x => Y x (w x) * Z x (w x) * g x) ∧
    Tendsto (fun j => avg (q j) (fun x => Y x (h j x) * Z x (h j x))) atTop
      (𝓝 (avg g (fun x => Y x (w x) * Z x (w x)))) := by
  obtain ⟨D,hD,hd⟩ := product_bound ha hY hZ
  have hp (j : ℕ) (x : Vec n) := (ha.width j x).1
  refine dominated (f := fun j x => Y x (h j x) * Z x (h j x) * q j x)
    (fun j => ((hY.continuous (ha.width_cont j) (hp j)).mul
      (hZ.continuous (ha.width_cont j) (hp j))).mul (ha.cont j))
    (polynomial_integrable n ha.rate (D * B ^ (k - 2))) ?_ ?_
  · intro j x
    refine (hd j x).trans ?_
    have hu := pow_le_pow_left₀ (hp j x).le (ha.width j x).2 (k - 2)
    exact (mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ D * (1 + ‖x‖ ^ 2) ^ 2 * Real.exp (-b * ‖x‖))).trans_eq (by ring)
  · filter_upwards [ha.limit] with x hx
    rcases hx with ⟨hw,hh,hq⟩ | ⟨hg,hh⟩
    · exact ((hY.tendsto x hh hw (fun j => hp j x)).mul
        (hZ.tendsto x hh hw (fun j => hp j x))).mul hq
    · rw [hg, mul_zero, tendsto_zero_iff_norm_tendsto_zero]
      have hk := ha.order
      have ht := (hh.pow (k - 2)).const_mul (D * (1 + ‖x‖ ^ 2) ^ 2 * Real.exp (-b * ‖x‖))
      rw [zero_pow (by omega : k - 2 ≠ 0), mul_zero] at ht
      exact tendsto_const_nhds.squeeze ht (fun _ => norm_nonneg _) (fun j => hd j x)

theorem Approx.mass (ha : Approx g w k q h A B b) (hg : Law g) :
    (∀ j, Integrable (q j)) ∧ Tendsto (fun j => ∫ x, q j x) atTop (𝓝 1) := by
  have ht := ha.products Test.one Test.one
  simp only [avg, mul_one, one_mul, hg.mass] at ht
  exact ⟨ht.1, ht.2.2⟩

theorem Approx.normalized (ha : Approx g w k q h A B b) (hg : Law g)
    (hY : Test Y) (hZ : Test Z) :
    (∀ j, Integrable (fun x => Y x (h j x) * Z x (h j x) * normalize (q j) x)) ∧
    Integrable (fun x => Y x (w x) * Z x (w x) * g x) ∧
    Tendsto (fun j => avg (normalize (q j)) (fun x => Y x (h j x) * Z x (h j x))) atTop
      (𝓝 (avg g (fun x => Y x (w x) * Z x (w x)))) := by
  obtain ⟨hi,hi',ht⟩ := ha.products hY hZ
  refine ⟨fun j => ?_, hi', ?_⟩
  · simp only [normalize, ← mul_div_assoc]
    exact (hi j).div_const _
  · have hdiv := ht.div (ha.mass hg).2 one_ne_zero
    rw [div_one] at hdiv
    simp only [avg, normalize, ← mul_div_assoc, integral_div]
    exact hdiv

theorem Approx.expectation (ha : Approx g w k q h A B b) (hg : Law g) (hY : Test Y) :
    (∀ j, Integrable (fun x => Y x (h j x) * normalize (q j) x)) ∧
    Integrable (fun x => Y x (w x) * g x) ∧
    Tendsto (fun j => avg (normalize (q j)) (fun x => Y x (h j x))) atTop
      (𝓝 (avg g (fun x => Y x (w x)))) := by
  simpa only [mul_one] using ha.normalized hg hY Test.one

theorem Approx.square (ha : Approx g w k q h A B b) (hg : Law g) (hY : Test Y) :
    (∀ j, Integrable (fun x => Y x (h j x) ^ 2 * normalize (q j) x)) ∧
    Integrable (fun x => Y x (w x) ^ 2 * g x) ∧
    Tendsto (fun j => avg (normalize (q j)) (fun x => Y x (h j x) ^ 2)) atTop
      (𝓝 (avg g (fun x => Y x (w x) ^ 2))) := by
  simpa only [sq] using ha.normalized hg hY hY

theorem Approx.variance (ha : Approx g w k q h A B b) (hg : Law g)
    (hn : ∀ j, Law (normalize (q j))) (hY : Test Y) :
    Tendsto (fun j => var (normalize (q j)) (fun x => Y x (h j x))) atTop
      (𝓝 (var g (fun x => Y x (w x)))) := by
  obtain ⟨hi,hi',ht⟩ := ha.expectation hg hY
  obtain ⟨hi₂,hi₂',ht₂⟩ := ha.square hg hY
  simp_rw [Variance.var_eq_sub hg _ hi' hi₂',
    fun j => Variance.var_eq_sub (hn j) _ (hi j) (hi₂ j)]
  exact ht₂.sub (ht.pow 2)

theorem Approx.trace (ha : Approx g w k q h A B b) (hg : Law g) (D : Mat n) :
    Tendsto (fun j => (D * cov (normalize (q j)) * D * cov (normalize (q j))).trace) atTop
      (𝓝 (D * cov g * D * cov g).trace) := by
  have hc (i l : Fin n) :
      Tendsto (fun j => cov (normalize (q j)) i l) atTop (𝓝 (cov g i l)) :=
    (ha.expectation hg (Test.coord i l)).2.2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => Tendsto.mul ?_ (hc j i)
  refine tendsto_finsetSum _ fun l _ => Tendsto.mul ?_ tendsto_const_nhds
  exact tendsto_finsetSum _ fun m _ => tendsto_const_nhds.mul (hc m l)

/-- A fixed mean r is used for the width in every approximant. All moments
in the inequality converge in the original coordinates. -/
theorem Approx.transfer (ha : Approx g w k q h A B b) (hg : Law g) (hr : 0 < r)
    (hm : ∀ j, Law (normalize (q j)) ∧
      WidthDual.MixedVariance (normalize (q j)) (fun x => h j x / r) k) :
    WidthDual.MixedVariance g (fun x => w x / r) k := by
  intro D hD F hF
  have hv := ha.variance hg (fun j => (hm j).1) (Test.mixed D hF hr)
  have htr := ha.trace hg D
  have he := (ha.square hg (Test.energy hF hr)).2.2
  exact le_of_tendsto_of_tendsto hv ((htr.const_mul (549/100)).add (he.div_const (k : ℝ)))
    (Eventually.of_forall fun j => (hm j).2 D hD F hF)

end SharpSlicing.WidthApprox

end
