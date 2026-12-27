-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ} {f : Density n}

theorem covariance_positive (hf : Law f) (hzero : (0 : Vec n) ∈ interior {x | 0 < f x})
    (hint : ∀ i j : Fin n, Integrable (fun x => x i * x j * f x)) :
    (cov f).PosDef := by
  have hH : (cov f).IsHermitian := by
    show (cov f).conjTranspose = cov f
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, cov, Matrix.of_apply, avg]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v hv => ?_⟩
  have hstar : star v = v := funext fun i => star_trivial (v i)
  rw [hstar]
  have hj_exists : ∃ j : Fin n, v j ≠ 0 := by
    by_contra h
    exact hv (funext fun j => by_contra fun hne => h ⟨j, hne⟩)
  obtain ⟨j, hj⟩ := hj_exists
  have h0_int : Integrable (fun _ : Vec n => (0 : ℝ)) :=
    ((hint j j).sub (hint j j)).congr (Eventually.of_forall fun x => sub_self (x j * x j * f x))
  have integrable_sum : ∀ (s : Finset (Fin n)) (h : Fin n → Vec n → ℝ),
      (∀ i ∈ s, Integrable (h i)) → Integrable (fun x => ∑ i ∈ s, h i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro h _
      simp
    | @insert a s ha ih =>
      intro h hh
      have h1 : Integrable (h a) := hh a (Finset.mem_insert_self a s)
      have h2 : Integrable (fun x => ∑ i ∈ s, h i x) :=
        ih h fun i hi => hh i (Finset.mem_insert_of_mem hi)
      refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
      simp [Finset.sum_insert ha]
  have integral_sum : ∀ (s : Finset (Fin n)) (h : Fin n → Vec n → ℝ),
      (∀ i ∈ s, Integrable (h i)) → (∫ x, ∑ i ∈ s, h i x) = ∑ i ∈ s, ∫ x, h i x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro h _
      simp
    | @insert a s ha ih =>
      intro h hh
      have h1 : Integrable (h a) := hh a (Finset.mem_insert_self a s)
      have h2 : Integrable (fun x => ∑ i ∈ s, h i x) :=
        integrable_sum s h fun i hi => hh i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [integral_add h1 h2, ih h fun i hi => hh i (Finset.mem_insert_of_mem hi)]
  let g : Vec n → ℝ := fun x => (∑ i : Fin n, v i * x i) ^ 2 * f x
  have hpt : ∀ x : Vec n,
      (∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (x i * x j * f x)) = g x := by
    intro x
    dsimp only [g]
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hquad : dotProduct v ((cov f).mulVec v) = ∫ x, g x := by
    have hstep1 : dotProduct v ((cov f).mulVec v) =
        ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * ∫ x, x i * x j * f x := by
      simp only [dotProduct, Matrix.mulVec, cov, Matrix.of_apply, avg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hstep2 : (∑ i : Fin n, ∑ j : Fin n, (v i * v j) * ∫ x, x i * x j * f x) =
        ∑ i : Fin n, ∑ j : Fin n, ∫ x, (v i * v j) * (x i * x j * f x) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_const_mul]
    have hstep3 : (∑ i : Fin n, ∑ j : Fin n, ∫ x, (v i * v j) * (x i * x j * f x)) =
        ∫ x, ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (x i * x j * f x) := by
      have hinner : ∀ i : Fin n,
          (∑ j : Fin n, ∫ x, (v i * v j) * (x i * x j * f x)) =
            ∫ x, ∑ j : Fin n, (v i * v j) * (x i * x j * f x) := fun i =>
        (integral_sum Finset.univ (fun j x => (v i * v j) * (x i * x j * f x))
          fun j _ => (hint i j).const_mul (v i * v j)).symm
      simp_rw [hinner]
      exact (integral_sum Finset.univ
        (fun i x => ∑ j : Fin n, (v i * v j) * (x i * x j * f x))
        fun i _ => integrable_sum Finset.univ (fun j x => (v i * v j) * (x i * x j * f x))
          fun j _ => (hint i j).const_mul (v i * v j)).symm
    rw [hstep1, hstep2, hstep3]
    exact integral_congr_ae (Eventually.of_forall hpt)
  have hquad_int : Integrable g := by
    have hsum_int : Integrable (fun x : Vec n =>
        ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (x i * x j * f x)) :=
      integrable_sum Finset.univ
        (fun i x => ∑ j : Fin n, (v i * v j) * (x i * x j * f x))
        fun i _ => integrable_sum Finset.univ (fun j x => (v i * v j) * (x i * x j * f x))
          fun j _ => (hint i j).const_mul (v i * v j)
    exact hsum_int.congr (Eventually.of_forall hpt)
  have continuous_sum : ∀ (s : Finset (Fin n)) (h : Fin n → Vec n → ℝ),
      (∀ i ∈ s, Continuous (h i)) → Continuous (fun x => ∑ i ∈ s, h i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro h _
      have h0 : (fun x : Vec n => ∑ i ∈ (∅ : Finset (Fin n)), h i x) = fun _ => (0 : ℝ) :=
        funext fun x => Finset.sum_empty
      rw [h0]
      exact continuous_const
    | @insert a s ha ih =>
      intro h hh
      have h1 : Continuous (h a) := hh a (Finset.mem_insert_self a s)
      have h2 : Continuous (fun x => ∑ i ∈ s, h i x) :=
        ih h fun i hi => hh i (Finset.mem_insert_of_mem hi)
      have heq : (fun x : Vec n => ∑ i ∈ insert a s, h i x) =
          fun x => h a x + ∑ i ∈ s, h i x :=
        funext fun x => Finset.sum_insert ha
      rw [heq]
      exact h1.add h2
  let L : Vec n → ℝ := fun x => ∑ i : Fin n, v i * x i
  have hL_cont : Continuous L :=
    continuous_sum Finset.univ (fun i x => v i * x i) fun i _ =>
      Continuous.mul continuous_const (continuous_apply i)
  have h0_open : IsOpen ({0} : Set ℝ)ᶜ := isClosed_singleton.isOpen_compl
  have hL_open : IsOpen {x : Vec n | L x ≠ 0} := h0_open.preimage hL_cont
  let U : Set (Vec n) := interior {x | 0 < f x} ∩ {x : Vec n | L x ≠ 0}
  have hU_open : IsOpen U := isOpen_interior.inter hL_open
  let γ : ℝ → Vec n := fun t i => if i = j then t else 0
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun i => ?_
    by_cases hij : i = j
    · have hfun : (fun t : ℝ => γ t i) = id := funext fun t => by
        show (if i = j then t else 0) = t
        exact ite_eq_left hij
      rw [hfun]
      exact continuous_id
    · have hfun : (fun t : ℝ => γ t i) = fun _ => (0 : ℝ) := funext fun t => by
        show (if i = j then t else 0) = (0 : ℝ)
        exact ite_eq_right hij
      rw [hfun]
      exact continuous_const
  have hγ_zero : γ 0 = 0 := by
    ext i
    simp [γ]
  have hγ0 : (0 : ℝ) ∈ γ ⁻¹' interior {x | 0 < f x} := by
    show γ 0 ∈ interior {x | 0 < f x}
    rw [hγ_zero]
    exact hzero
  have hγ_open : IsOpen (γ ⁻¹' interior {x | 0 < f x}) :=
    isOpen_interior.preimage hγ_cont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hγ_open 0 hγ0
  let t : ℝ := ε / 2
  have ht : 0 < t := half_pos hε
  have hp_int : γ t ∈ interior {x | 0 < f x} := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact half_lt_self hε
  have hp_lin : L (γ t) = v j * t := by
    dsimp only [L]
    rw [Finset.sum_eq_single j]
    · simp [γ]
    · intro i _ hij
      simp [γ, hij]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hp_ne : L (γ t) ≠ 0 := by
    rw [hp_lin]
    exact mul_ne_zero hj (ne_of_gt ht)
  have hU_ne : U.Nonempty := ⟨γ t, hp_int, hp_ne⟩
  have hU_sub : U ⊆ Function.support g := by
    intro x hx
    have hfx : 0 < f x := interior_subset hx.1
    have hLx : L x ≠ 0 := hx.2
    exact mul_ne_zero (pow_ne_zero 2 hLx) (ne_of_gt hfx)
  have hsupp_pos : 0 < volume (Function.support g) :=
    lt_of_lt_of_le (hU_open.measure_pos volume hU_ne) (measure_mono hU_sub)
  have hg_nonneg : 0 ≤ g := fun x => mul_nonneg (sq_nonneg _) (hf.nonneg x)
  rw [hquad]
  exact (integral_pos_iff_support_of_nonneg hg_nonneg hquad_int).mpr hsupp_pos

end SharpSlicing

end
