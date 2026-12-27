-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ}

/-! ### Measurability and basic properties of `centered`, `width`, and `intervalLaw` -/

theorem Law.measurable {f : Density n} (hf : Law f) : Measurable f :=
  hf.upper.measurable

theorem measurable_centered {f : Density n} (hf : Law f) : Measurable (centered f) :=
  hf.measurable.log.neg.sub measurable_const

theorem measurable_width {f : Density n} (hf : Law f) (s : ℝ) : Measurable (width f s) :=
  (measurable_const.sub ((measurable_centered hf).const_mul s)).max measurable_const

theorem width_nonneg (f : Density n) (s : ℝ) (x : Vec n) : 0 ≤ width f s x :=
  le_max_right _ _

theorem width_le_one_add (f : Density n) (s : ℝ) (x : Vec n) :
    width f s x ≤ 1 + |s| * |centered f x| := by
  refine max_le ?_ (by positivity)
  have h1 : -(s * centered f x) ≤ |s * centered f x| := neg_le_abs _
  rw [abs_mul] at h1
  linarith

theorem measurable_intervalLaw {f : Density n} (hf : Law f) (s : ℝ) :
    Measurable (intervalLaw f s) := by
  unfold intervalLaw
  have hx : Measurable (fun z : Vec (n + 1) => fun i : Fin n => z i.castSucc) :=
    (continuous_pi fun i : Fin n => continuous_apply i.castSucc).measurable
  have hcond : MeasurableSet
      {z : Vec (n + 1) |
        |z (Fin.last n)| + s * centered f (fun i : Fin n => z i.castSucc) ≤ 1} := by
    have hlhs : Measurable (fun z : Vec (n + 1) =>
        |z (Fin.last n)| + s * centered f (fun i : Fin n => z i.castSucc)) :=
      (measurable_pi_apply (Fin.last n)).abs.add (((measurable_centered hf).comp hx).const_mul s)
    exact measurableSet_le hlhs measurable_const
  exact Measurable.ite hcond ((hf.measurable.comp hx).div_const _) measurable_const

theorem intervalLaw_nonneg {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 ≤ avg f (width f s)) (z : Vec (n + 1)) :
    0 ≤ intervalLaw f s z := by
  unfold intervalLaw
  dsimp only
  split_ifs
  · exact div_nonneg (hf.nonneg _) (mul_nonneg zero_le_two hZ)
  · exact le_rfl

/-! ### `Fin.snoc`, indicator of `Icc`, reflections, and 1D fiber integrals -/

theorem intervalLaw_snoc (f : Density n) (s : ℝ) (x : Vec n) (y : ℝ) :
    intervalLaw f s (Fin.snoc x y) =
      (Icc (-(1 - s * centered f x)) (1 - s * centered f x)).indicator
        (fun _ => f x / (2 * avg f (width f s))) y := by
  unfold intervalLaw
  dsimp only
  have hx : (fun i : Fin n => (Fin.snoc x y : Vec (n + 1)) i.castSucc) = x := by
    ext i
    simp
  have hy : (Fin.snoc x y : Vec (n + 1)) (Fin.last n) = y := by simp
  rw [hx, hy, indicator_apply]
  have hiff : (|y| + s * centered f x ≤ 1) ↔
      y ∈ Icc (-(1 - s * centered f x)) (1 - s * centered f x) := by
    rw [mem_Icc, ← abs_le]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  simp only [hiff]

theorem intervalLaw_snoc_neg (f : Density n) (s : ℝ) (x : Vec n) (y : ℝ) :
    intervalLaw f s (Fin.snoc x (-y)) = intervalLaw f s (Fin.snoc x y) := by
  rw [intervalLaw_snoc, intervalLaw_snoc]
  have hiff : -y ∈ Icc (-(1 - s * centered f x)) (1 - s * centered f x) ↔
      y ∈ Icc (-(1 - s * centered f x)) (1 - s * centered f x) := by
    simp only [mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  simp only [indicator_apply, hiff]

theorem integrable_continuous_mul_indicator_Icc {φ : ℝ → ℝ} (hφ : Continuous φ) (a c : ℝ) :
    Integrable (fun y : ℝ => φ y * (Icc (-a) a).indicator (fun _ => c) y) := by
  have heq : (fun y : ℝ => φ y * (Icc (-a) a).indicator (fun _ => c) y) =
      (Icc (-a) a).indicator (fun y => φ y * c) := by
    ext y
    by_cases hy : y ∈ Icc (-a) a <;> simp [indicator, hy]
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  exact (hφ.mul continuous_const).integrableOn_Icc

theorem integrable_intervalLaw_snoc (f : Density n) (s : ℝ) (x : Vec n) :
    Integrable (fun y : ℝ => intervalLaw f s (Fin.snoc x y)) := by
  simpa only [intervalLaw_snoc, one_mul] using
    integrable_continuous_mul_indicator_Icc (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
      (1 - s * centered f x) (f x / (2 * avg f (width f s)))

theorem integral_indicator_Icc_const (a c : ℝ) :
    (∫ y : ℝ, (Icc (-a) a).indicator (fun _ => c) y) = 2 * max a 0 * c := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
  by_cases ha : 0 ≤ a
  · rw [Real.volume_real_Icc_of_le (by linarith), max_eq_left ha]
    ring
  · have ha' : a < 0 := lt_of_not_ge ha
    rw [Icc_eq_empty (by linarith), measureReal_empty, max_eq_right ha'.le]
    ring

theorem integral_mul_indicator_Icc_const (a c : ℝ) :
    (∫ y : ℝ, y * (Icc (-a) a).indicator (fun _ => c) y) = 0 := by
  set h : ℝ → ℝ := fun y => y * (Icc (-a) a).indicator (fun _ => c) y
  have hodd : ∀ y : ℝ, h (-y) = -h y := by
    intro y
    dsimp only [h]
    by_cases hy : y ∈ Icc (-a) a
    · have hny : -y ∈ Icc (-a) a := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      simp [indicator, hy, hny]
    · have hny : -y ∉ Icc (-a) a := fun h' => hy ⟨by linarith [h'.2], by linarith [h'.1]⟩
      simp [indicator, hy, hny]
  have hrefl : (∫ y : ℝ, h (-y)) = ∫ y : ℝ, h y :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding h
  have hneg : (∫ y : ℝ, h (-y)) = -(∫ y : ℝ, h y) := by
    simp_rw [hodd, integral_neg]
  linarith

theorem integral_sq_mul_indicator_Icc_const (a c : ℝ) :
    (∫ y : ℝ, (y * y) * (Icc (-a) a).indicator (fun _ => c) y) =
      (2 * (max a 0) ^ 3 / 3) * c := by
  have heq : (fun y : ℝ => (y * y) * (Icc (-a) a).indicator (fun _ => c) y) =
      (Icc (-a) a).indicator (fun y => y ^ 2 * c) := by
    ext y
    by_cases hy : y ∈ Icc (-a) a <;> simp [indicator, hy, sq]
  rw [heq, integral_indicator measurableSet_Icc]
  by_cases ha : 0 ≤ a
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_mul_const, integral_pow, max_eq_left ha]
    ring
  · have ha' : a < 0 := lt_of_not_ge ha
    rw [Icc_eq_empty (by linarith), setIntegral_empty, max_eq_right ha'.le]
    ring

/-- Pointwise marginal identity for `intervalLaw f s` using `Fin.snoc`. -/
theorem integral_intervalLaw_snoc (f : Density n) (s : ℝ) (x : Vec n) :
    (∫ y : ℝ, intervalLaw f s (Fin.snoc x y)) =
      f x * width f s x / avg f (width f s) := by
  rw [funext (intervalLaw_snoc f s x), integral_indicator_Icc_const]
  change 2 * width f s x * (f x / (2 * avg f (width f s))) =
    f x * width f s x / avg f (width f s)
  rw [mul_div_assoc', show 2 * width f s x * f x = 2 * (f x * width f s x) by ring,
    mul_div_mul_left _ _ two_ne_zero]

theorem hasMarginal_intervalLaw (f : Density n) (s : ℝ) : HasMarginal f s :=
  integral_intervalLaw_snoc f s

theorem integral_mul_intervalLaw_snoc (f : Density n) (s : ℝ) (x : Vec n) :
    (∫ y : ℝ, y * intervalLaw f s (Fin.snoc x y)) = 0 := by
  simp_rw [intervalLaw_snoc, integral_mul_indicator_Icc_const]

theorem integral_sq_mul_intervalLaw_snoc (f : Density n) (s : ℝ) (x : Vec n) :
    (∫ y : ℝ, (y * y) * intervalLaw f s (Fin.snoc x y)) =
      width f s x ^ 3 * f x / (3 * avg f (width f s)) := by
  simp_rw [intervalLaw_snoc, integral_sq_mul_indicator_Icc_const]
  change (2 * width f s x ^ 3 / 3) * (f x / (2 * avg f (width f s))) =
    width f s x ^ 3 * f x / (3 * avg f (width f s))
  rw [div_mul_div_comm,
    show 2 * width f s x ^ 3 * f x = 2 * (width f s x ^ 3 * f x) by ring,
    show 3 * (2 * avg f (width f s)) = 2 * (3 * avg f (width f s)) by ring,
    mul_div_mul_left _ _ two_ne_zero]

theorem intervalLaw_snoc_mul_log (f : Density n) (s : ℝ) (x : Vec n) (y : ℝ) :
    intervalLaw f s (Fin.snoc x y) * Real.log (intervalLaw f s (Fin.snoc x y)) =
      intervalLaw f s (Fin.snoc x y) * Real.log (f x / (2 * avg f (width f s))) := by
  have hx : (fun i : Fin n => (Fin.snoc x y : Vec (n + 1)) i.castSucc) = x := by
    ext i
    simp
  unfold intervalLaw
  dsimp only
  rw [hx]
  split_ifs <;> simp

theorem integral_intervalLaw_snoc_mul_log (f : Density n) (s : ℝ) (x : Vec n) :
    (∫ y : ℝ, intervalLaw f s (Fin.snoc x y) * Real.log (intervalLaw f s (Fin.snoc x y))) =
      (f x * width f s x / avg f (width f s)) * Real.log (f x / (2 * avg f (width f s))) := by
  simp_rw [intervalLaw_snoc_mul_log, integral_mul_const, integral_intervalLaw_snoc]

/-! ### Fubini on `Vec (n + 1)` via `volume_preserving_piFinSuccAbove` -/

theorem piFinSuccAbove_last_symm_apply (p : ℝ × Vec n) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm p =
      Fin.snoc p.2 p.1 := by
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
  simp

theorem integral_comp_snoc_prod (F : Vec (n + 1) → ℝ) :
    (∫ z : Vec (n + 1), F z) = ∫ p : ℝ × Vec n, F (Fin.snoc p.2 p.1) := by
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm _
  rw [← he.integral_comp' F]
  simp_rw [e, piFinSuccAbove_last_symm_apply]

theorem integral_snoc_fubini {F : Vec (n + 1) → ℝ} (hFm : Measurable F)
    (hy : ∀ x : Vec n, Integrable (fun y : ℝ => F (Fin.snoc x y)))
    (hx : Integrable (fun x : Vec n => ∫ y : ℝ, ‖F (Fin.snoc x y)‖)) :
    Integrable F ∧ (∫ z : Vec (n + 1), F z) = ∫ x : Vec n, ∫ y : ℝ, F (Fin.snoc x y) := by
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm _
  have hmeas_prod : Measurable (fun p : ℝ × Vec n => F (Fin.snoc p.2 p.1)) := by
    have hcomp : (fun p : ℝ × Vec n => F (Fin.snoc p.2 p.1)) = F ∘ e := by
      ext p
      simp [e]
    rw [hcomp]
    exact hFm.comp e.measurable
  have hint_prod : Integrable (fun p : ℝ × Vec n => F (Fin.snoc p.2 p.1))
      ((volume : Measure ℝ).prod (volume : Measure (Vec n))) := by
    rw [integrable_prod_iff' hmeas_prod.aestronglyMeasurable]
    exact ⟨Eventually.of_forall hy, hx⟩
  have hint_F : Integrable F := by
    rw [← he.integrable_comp_emb e.measurableEmbedding]
    have hcomp : F ∘ e = (fun p : ℝ × Vec n => F (Fin.snoc p.2 p.1)) := by
      ext p
      simp [e]
    rw [hcomp, Measure.volume_eq_prod]
    exact hint_prod
  refine ⟨hint_F, ?_⟩
  rw [integral_comp_snoc_prod, Measure.volume_eq_prod, integral_prod_symm _ hint_prod]

/-! ### Block determinant for `(n + 1) × (n + 1)` matrices with zero last-coordinate cross terms -/

theorem det_eq_last_mul_det_castSucc (M : Mat (n + 1))
    (h₁ : ∀ i : Fin n, M i.castSucc (Fin.last n) = 0)
    (h₂ : ∀ i : Fin n, M (Fin.last n) i.castSucc = 0) :
    M.det = M (Fin.last n) (Fin.last n) *
      (Matrix.of fun i j : Fin n => M i.castSucc j.castSucc).det := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let A : Mat n := Matrix.of fun i j : Fin n => M i.castSucc j.castSucc
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => M (Fin.last n) (Fin.last n)
  have hcast : ∀ i : Fin n, e (Sum.inl i) = i.castSucc := by
    intro i
    rw [finSumFinEquiv_apply_left]
    ext
    rfl
  have hlast : ∀ i : Fin 1, e (Sum.inr i) = Fin.last n := by
    intro i
    rw [finSumFinEquiv_apply_right]
    ext
    simp [Fin.eq_zero i]
  have hblock : Matrix.reindex e.symm e.symm M = Matrix.fromBlocks A 0 0 D := by
    ext (i | i) (j | j)
    · simp [Matrix.reindex_apply, A, hcast]
    · simp [Matrix.reindex_apply, hcast, hlast, h₁]
    · simp [Matrix.reindex_apply, hcast, hlast, h₂]
    · simp [Matrix.reindex_apply, D, hlast]
  rw [← Matrix.det_reindex_self e.symm M, hblock, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fin_one, mul_comm]
  rfl

/-! ### Polynomial mixed moment equivalences and `width` moment integrability -/

/-- Equivalence between finiteness of all coordinate monomial mixed moments in `x` and
`|centered f x|` and finiteness of all norm-power mixed moments in `‖x‖` and `|centered f x|`. -/
theorem integrable_prod_pow_iff_integrable_norm_pow {f : Density n} (hf : Law f) :
    (∀ (a : Fin n → ℕ) (k : ℕ),
      Integrable (fun x => (∏ i, x i ^ a i) * |centered f x| ^ k * f x)) ↔
    (∀ (p q : ℕ), Integrable (fun x => ‖x‖ ^ p * |centered f x| ^ q * f x)) := by
  constructor
  · intro hpoly p q
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa using hpoly 0 q
    · have hsum : Integrable (fun x : Vec n =>
          ∑ i : Fin n, |x i| ^ p * |centered f x| ^ q * f x) := by
        refine integrable_finsetSum _ fun i _ => ?_
        have hi := (hpoly (Pi.single i p) q).norm
        refine hi.congr (Eventually.of_forall fun x => ?_)
        have hprod : (∏ j : Fin n, x j ^ (Pi.single i p : Fin n → ℕ) j) = x i ^ p := by
          rw [Finset.prod_eq_single i]
          · simp
          · intro j _ hji
            simp [Pi.single_eq_of_ne hji]
          · intro hi'
            exact absurd (Finset.mem_univ i) hi'
        dsimp only
        rw [hprod]
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs,
          abs_of_nonneg (hf.nonneg x)]
      have hmeas : Measurable (fun x : Vec n => ‖x‖ ^ p * |centered f x| ^ q * f x) :=
        ((measurable_id.norm.pow_const p).mul
          ((measurable_centered hf).abs.pow_const q)).mul hf.measurable
      refine hsum.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      have hnn : 0 ≤ ‖x‖ ^ p * |centered f x| ^ q * f x :=
        mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) p)
          (pow_nonneg (abs_nonneg _) q)) (hf.nonneg x)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hnorm_pow : ‖x‖ ^ p ≤ ∑ i : Fin n, |x i| ^ p := by
        by_cases hne : Nonempty (Fin n)
        · obtain ⟨i₀, _, hi₀⟩ :=
            Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i : Fin n => ‖x i‖₊)
          have hx0 : ‖x‖ = |x i₀| := by
            rw [Pi.norm_def, hi₀, coe_nnNorm, Real.norm_eq_abs]
          rw [hx0]
          exact Finset.single_le_sum (fun i _ => pow_nonneg (abs_nonneg (x i)) p)
            (Finset.mem_univ i₀)
        · have : IsEmpty (Fin n) := not_nonempty_iff.mp hne
          have hx0 : ‖x‖ = 0 := by simp [Pi.norm_def]
          simp [hx0, Nat.ne_of_gt hp]
      calc ‖x‖ ^ p * |centered f x| ^ q * f x
          ≤ (∑ i : Fin n, |x i| ^ p) * (|centered f x| ^ q * f x) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hnorm_pow
              (mul_nonneg (pow_nonneg (abs_nonneg _) q) (hf.nonneg x))
        _ = ∑ i : Fin n, |x i| ^ p * |centered f x| ^ q * f x := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
  · intro hnorm a k
    have hmeas : Measurable (fun x : Vec n =>
        (∏ i, x i ^ a i) * |centered f x| ^ k * f x) :=
      (((Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const (a i))).mul
        ((measurable_centered hf).abs.pow_const k)).mul hf.measurable
    refine (hnorm (∑ i, a i) k).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod,
      abs_of_nonneg (pow_nonneg (abs_nonneg _) k), abs_of_nonneg (hf.nonneg x)]
    have hprod : (∏ i : Fin n, |x i ^ a i|) ≤ ‖x‖ ^ (∑ i : Fin n, a i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      gcongr with i
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) (a i)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprod (pow_nonneg (abs_nonneg _) k)) (hf.nonneg x)

theorem integrable_prod_abs_pow_iff_integrable_norm_pow {f : Density n} (hf : Law f) :
    (∀ (a : Fin n → ℕ) (k : ℕ),
      Integrable (fun x => (∏ i, |x i| ^ a i) * |centered f x| ^ k * f x)) ↔
    (∀ (p q : ℕ), Integrable (fun x => ‖x‖ ^ p * |centered f x| ^ q * f x)) := by
  rw [← integrable_prod_pow_iff_integrable_norm_pow hf]
  constructor
  · intro habs a k
    have hmeas : Measurable (fun x : Vec n =>
        (∏ i, x i ^ a i) * |centered f x| ^ k * f x) :=
      (((Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const (a i))).mul
        ((measurable_centered hf).abs.pow_const k)).mul hf.measurable
    refine (habs a k).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod,
      abs_of_nonneg (pow_nonneg (abs_nonneg _) k), abs_of_nonneg (hf.nonneg x)]
    simp_rw [abs_pow]
    exact le_rfl
  · intro hpoly a k
    refine (hpoly a k).norm.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod,
      abs_of_nonneg (pow_nonneg (abs_nonneg _) k), abs_of_nonneg (hf.nonneg x)]
    simp_rw [abs_pow]

theorem integrable_norm_pow_abs_centered_pow_width_pow {f : Density n} (hf : Law f) (s : ℝ)
    (hmom : ∀ p q : ℕ, Integrable (fun x => ‖x‖ ^ p * |centered f x| ^ q * f x)) :
    ∀ m p q : ℕ,
      Integrable (fun x => ‖x‖ ^ p * |centered f x| ^ q * width f s x ^ m * f x)
  | 0, p, q => by
      simpa only [pow_zero, mul_one] using hmom p q
  | m + 1, p, q => by
      have ih1 := integrable_norm_pow_abs_centered_pow_width_pow hf s hmom m p q
      have ih2 := integrable_norm_pow_abs_centered_pow_width_pow hf s hmom m p (q + 1)
      have hdom : Integrable (fun x : Vec n =>
          (‖x‖ ^ p * |centered f x| ^ q * width f s x ^ m * f x) +
            |s| * (‖x‖ ^ p * |centered f x| ^ (q + 1) * width f s x ^ m * f x)) :=
        ih1.add (ih2.const_mul |s|)
      have hmeas : Measurable (fun x : Vec n =>
          ‖x‖ ^ p * |centered f x| ^ q * width f s x ^ (m + 1) * f x) :=
        (((measurable_id.norm.pow_const p).mul
          ((measurable_centered hf).abs.pow_const q)).mul
          ((measurable_width hf s).pow_const (m + 1))).mul hf.measurable
      refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      have hbase : 0 ≤ ‖x‖ ^ p * |centered f x| ^ q * width f s x ^ m * f x :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) p)
          (pow_nonneg (abs_nonneg _) q))
          (pow_nonneg (width_nonneg f s x) m)) (hf.nonneg x)
      have hnn : 0 ≤ ‖x‖ ^ p * |centered f x| ^ q * width f s x ^ (m + 1) * f x := by
        rw [pow_succ]
        have : ‖x‖ ^ p * |centered f x| ^ q * (width f s x ^ m * width f s x) * f x =
            (‖x‖ ^ p * |centered f x| ^ q * width f s x ^ m * f x) * width f s x := by ring
        rw [this]
        exact mul_nonneg hbase (width_nonneg f s x)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc ‖x‖ ^ p * |centered f x| ^ q * width f s x ^ (m + 1) * f x
          = (‖x‖ ^ p * |centered f x| ^ q * width f s x ^ m * f x) * width f s x := by
            rw [pow_succ]; ring
        _ ≤ (‖x‖ ^ p * |centered f x| ^ q * width f s x ^ m * f x) *
              (1 + |s| * |centered f x|) :=
            mul_le_mul_of_nonneg_left (width_le_one_add f s x) hbase
        _ = (‖x‖ ^ p * |centered f x| ^ q * width f s x ^ m * f x) +
              |s| * (‖x‖ ^ p * |centered f x| ^ (q + 1) * width f s x ^ m * f x) := by
            rw [pow_succ]; ring

theorem integrable_width_pow_mul {f : Density n} (hf : Law f) (s : ℝ)
    (hmom : ∀ p q : ℕ, Integrable (fun x => ‖x‖ ^ p * |centered f x| ^ q * f x)) (m : ℕ) :
    Integrable (fun x => width f s x ^ m * f x) := by
  simpa using integrable_norm_pow_abs_centered_pow_width_pow hf s hmom m 0 0

theorem integrable_width_mul {f : Density n} (hf : Law f) (s : ℝ)
    (hmom : ∀ p q : ℕ, Integrable (fun x => ‖x‖ ^ p * |centered f x| ^ q * f x)) :
    Integrable (fun x => width f s x * f x) := by
  simpa using integrable_width_pow_mul hf s hmom 1

theorem integrable_centered_mul_width_mul {f : Density n} (hf : Law f) (s : ℝ)
    (hmom : ∀ p q : ℕ, Integrable (fun x => ‖x‖ ^ p * |centered f x| ^ q * f x)) :
    Integrable (fun x => centered f x * width f s x * f x) := by
  have hdom : Integrable (fun x => |centered f x| * width f s x * f x) := by
    simpa using integrable_norm_pow_abs_centered_pow_width_pow hf s hmom 1 0 1
  have hmeas : Measurable (fun x => centered f x * width f s x * f x) :=
    ((measurable_centered hf).mul (measurable_width hf s)).mul hf.measurable
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (width_nonneg f s x), abs_of_nonneg (hf.nonneg x)]

theorem integrable_coord_mul_coord_mul_width_mul {f : Density n} (hf : Law f) (s : ℝ)
    (hmom : ∀ p q : ℕ, Integrable (fun x => ‖x‖ ^ p * |centered f x| ^ q * f x))
    (i j : Fin n) :
    Integrable (fun x => x i * x j * width f s x * f x) := by
  have hdom : Integrable (fun x => ‖x‖ ^ 2 * width f s x * f x) := by
    simpa using integrable_norm_pow_abs_centered_pow_width_pow hf s hmom 1 2 0
  have hmeas : Measurable (fun x => x i * x j * width f s x * f x) :=
    (((measurable_pi_apply i).mul (measurable_pi_apply j)).mul
      (measurable_width hf s)).mul hf.measurable
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (width_nonneg f s x), abs_of_nonneg (hf.nonneg x)]
  have hij : |x i| * |x j| ≤ ‖x‖ ^ 2 := by
    rw [sq]
    exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm x j) (abs_nonneg _) (norm_nonneg x)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hij (width_nonneg f s x)) (hf.nonneg x)

/-! ### Total mass, exact covariance entries, and covariance determinant of `intervalLaw f s` -/

theorem integral_intervalLaw_of_integrable {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s))
    (hw : Integrable (fun x => width f s x * f x)) :
    (∫ z : Vec (n + 1), intervalLaw f s z) = 1 := by
  have hy : ∀ x : Vec n, Integrable (fun y : ℝ => intervalLaw f s (Fin.snoc x y)) :=
    integrable_intervalLaw_snoc f s
  have hx : Integrable (fun x : Vec n => ∫ y : ℝ, ‖intervalLaw f s (Fin.snoc x y)‖) := by
    have hnorm_eq : (fun x : Vec n => ∫ y : ℝ, ‖intervalLaw f s (Fin.snoc x y)‖) =
        (fun x : Vec n => (width f s x * f x) / avg f (width f s)) := by
      ext x
      have hpoint : (fun y : ℝ => ‖intervalLaw f s (Fin.snoc x y)‖) =
          (fun y : ℝ => intervalLaw f s (Fin.snoc x y)) := by
        ext y
        rw [Real.norm_eq_abs, abs_of_nonneg (intervalLaw_nonneg hf hZ.le (Fin.snoc x y))]
      rw [hpoint, integral_intervalLaw_snoc]
      ring
    rw [hnorm_eq]
    exact hw.div_const _
  rw [(integral_snoc_fubini (measurable_intervalLaw hf s) hy hx).2]
  simp_rw [integral_intervalLaw_snoc, mul_comm (f _), integral_div]
  exact div_self (ne_of_gt hZ)

theorem integral_intervalLaw {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s))
    (hmom : ∀ (a : Fin n → ℕ) (k : ℕ),
      Integrable (fun x => (∏ i, x i ^ a i) * |centered f x| ^ k * f x)) :
    (∫ z : Vec (n + 1), intervalLaw f s z) = 1 :=
  integral_intervalLaw_of_integrable hf hZ
    (integrable_width_mul hf s ((integrable_prod_pow_iff_integrable_norm_pow hf).mp hmom))

theorem cov_intervalLaw_castSucc_last (f : Density n) (s : ℝ) (i : Fin n) :
    cov (intervalLaw f s) i.castSucc (Fin.last n) = 0 := by
  change (∫ z : Vec (n + 1), z i.castSucc * z (Fin.last n) * intervalLaw f s z) = 0
  rw [integral_comp_snoc_prod]
  have hsimp : (fun p : ℝ × Vec n =>
      (Fin.snoc p.2 p.1 : Vec (n + 1)) i.castSucc *
        (Fin.snoc p.2 p.1 : Vec (n + 1)) (Fin.last n) *
        intervalLaw f s (Fin.snoc p.2 p.1)) =
      (fun p : ℝ × Vec n => p.2 i * p.1 * intervalLaw f s (Fin.snoc p.2 p.1)) := by
    ext p
    rw [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hsimp]
  set G : ℝ × Vec n → ℝ := fun p => p.2 i * p.1 * intervalLaw f s (Fin.snoc p.2 p.1)
  let R : ℝ × Vec n ≃ᵐ ℝ × Vec n :=
    (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl (Vec n))
  have hrefl_mp : MeasurePreserving R volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure (Vec n)))
  have hrefl : (∫ p : ℝ × Vec n, G (R p)) = ∫ p : ℝ × Vec n, G p :=
    hrefl_mp.integral_comp' G
  have hodd : ∀ p : ℝ × Vec n, G (R p) = -G p := by
    intro p
    change G (-p.1, p.2) = -G p
    dsimp only [G]
    rw [intervalLaw_snoc_neg]
    ring
  have hneg : (∫ p : ℝ × Vec n, G (R p)) = -(∫ p : ℝ × Vec n, G p) := by
    simp_rw [hodd, integral_neg]
  linarith

theorem cov_intervalLaw_last_castSucc (f : Density n) (s : ℝ) (i : Fin n) :
    cov (intervalLaw f s) (Fin.last n) i.castSucc = 0 := by
  have hsymm : cov (intervalLaw f s) (Fin.last n) i.castSucc =
      cov (intervalLaw f s) i.castSucc (Fin.last n) := by
    change (∫ z : Vec (n + 1), z (Fin.last n) * z i.castSucc * intervalLaw f s z) =
      ∫ z : Vec (n + 1), z i.castSucc * z (Fin.last n) * intervalLaw f s z
    congr 1 with z
    ring
  rw [hsymm, cov_intervalLaw_castSucc_last]

theorem cov_intervalLaw_castSucc_castSucc_of_integrable {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s)) {i j : Fin n}
    (hint : Integrable (fun x => x i * x j * width f s x * f x)) :
    cov (intervalLaw f s) i.castSucc j.castSucc =
      avg f (fun x => x i * x j * width f s x) / avg f (width f s) := by
  change (∫ z : Vec (n + 1), z i.castSucc * z j.castSucc * intervalLaw f s z) =
    avg f (fun x => x i * x j * width f s x) / avg f (width f s)
  set F : Vec (n + 1) → ℝ := fun z => z i.castSucc * z j.castSucc * intervalLaw f s z
  have hFm : Measurable F :=
    (((measurable_pi_apply i.castSucc).mul (measurable_pi_apply j.castSucc)).mul
      (measurable_intervalLaw hf s))
  have hy : ∀ x : Vec n, Integrable (fun y : ℝ => F (Fin.snoc x y)) := by
    intro x
    have hFxy : (fun y : ℝ => F (Fin.snoc x y)) =
        (fun y : ℝ => (x i * x j) * intervalLaw f s (Fin.snoc x y)) := by
      ext y
      simp [F, Fin.snoc_castSucc]
    rw [hFxy]
    exact (integrable_intervalLaw_snoc f s x).const_mul (x i * x j)
  have hx : Integrable (fun x : Vec n => ∫ y : ℝ, ‖F (Fin.snoc x y)‖) := by
    have hnorm_eq : (fun x : Vec n => ∫ y : ℝ, ‖F (Fin.snoc x y)‖) =
        (fun x : Vec n => ‖x i * x j * width f s x * f x‖ / avg f (width f s)) := by
      ext x
      have hpoint : (fun y : ℝ => ‖F (Fin.snoc x y)‖) =
          (fun y : ℝ => |x i * x j| * intervalLaw f s (Fin.snoc x y)) := by
        ext y
        simp only [F, Fin.snoc_castSucc, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (intervalLaw_nonneg hf hZ.le (Fin.snoc x y))]
      rw [hpoint, integral_const_mul, integral_intervalLaw_snoc]
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (width_nonneg f s x),
        abs_of_nonneg (hf.nonneg x)]
      ring
    rw [hnorm_eq]
    exact hint.norm.div_const _
  rw [(integral_snoc_fubini hFm hy hx).2]
  have hinner : (fun x : Vec n => ∫ y : ℝ, F (Fin.snoc x y)) =
      (fun x : Vec n => (x i * x j * width f s x * f x) / avg f (width f s)) := by
    ext x
    have hpoint : (fun y : ℝ => F (Fin.snoc x y)) =
        (fun y : ℝ => (x i * x j) * intervalLaw f s (Fin.snoc x y)) := by
      ext y
      simp [F, Fin.snoc_castSucc]
    rw [hpoint, integral_const_mul, integral_intervalLaw_snoc]
    ring
  rw [hinner, integral_div]
  rfl

theorem cov_intervalLaw_castSucc_castSucc {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s))
    (hmom : ∀ (a : Fin n → ℕ) (k : ℕ),
      Integrable (fun x => (∏ i, x i ^ a i) * |centered f x| ^ k * f x))
    (i j : Fin n) :
    cov (intervalLaw f s) i.castSucc j.castSucc =
      avg f (fun x => x i * x j * width f s x) / avg f (width f s) :=
  cov_intervalLaw_castSucc_castSucc_of_integrable hf hZ
    (integrable_coord_mul_coord_mul_width_mul hf s
      ((integrable_prod_pow_iff_integrable_norm_pow hf).mp hmom) i j)

theorem cov_intervalLaw_last_last_of_integrable {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s))
    (hint : Integrable (fun x => width f s x ^ 3 * f x)) :
    cov (intervalLaw f s) (Fin.last n) (Fin.last n) =
      avg f (fun x => width f s x ^ 3) / (3 * avg f (width f s)) := by
  change (∫ z : Vec (n + 1), z (Fin.last n) * z (Fin.last n) * intervalLaw f s z) =
    avg f (fun x => width f s x ^ 3) / (3 * avg f (width f s))
  set F : Vec (n + 1) → ℝ := fun z => z (Fin.last n) * z (Fin.last n) * intervalLaw f s z
  have hFm : Measurable F :=
    (((measurable_pi_apply (Fin.last n)).mul (measurable_pi_apply (Fin.last n))).mul
      (measurable_intervalLaw hf s))
  have hy : ∀ x : Vec n, Integrable (fun y : ℝ => F (Fin.snoc x y)) := by
    intro x
    have hFxy : (fun y : ℝ => F (Fin.snoc x y)) =
        (fun y : ℝ => (y * y) *
          (Icc (-(1 - s * centered f x)) (1 - s * centered f x)).indicator
            (fun _ => f x / (2 * avg f (width f s))) y) := by
      ext y
      simp [F, Fin.snoc_last, intervalLaw_snoc]
    rw [hFxy]
    exact integrable_continuous_mul_indicator_Icc (continuous_id.mul continuous_id) _ _
  have hx : Integrable (fun x : Vec n => ∫ y : ℝ, ‖F (Fin.snoc x y)‖) := by
    have hnorm_eq : (fun x : Vec n => ∫ y : ℝ, ‖F (Fin.snoc x y)‖) =
        (fun x : Vec n => (width f s x ^ 3 * f x) / (3 * avg f (width f s))) := by
      ext x
      have hpoint : (fun y : ℝ => ‖F (Fin.snoc x y)‖) =
          (fun y : ℝ => (y * y) * intervalLaw f s (Fin.snoc x y)) := by
        ext y
        have hnn : 0 ≤ (y * y) * intervalLaw f s (Fin.snoc x y) :=
          mul_nonneg (mul_self_nonneg y) (intervalLaw_nonneg hf hZ.le (Fin.snoc x y))
        simp only [F, Fin.snoc_last, Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [hpoint, integral_sq_mul_intervalLaw_snoc]
    rw [hnorm_eq]
    exact hint.div_const _
  rw [(integral_snoc_fubini hFm hy hx).2]
  have hinner : (fun x : Vec n => ∫ y : ℝ, F (Fin.snoc x y)) =
      (fun x : Vec n => (width f s x ^ 3 * f x) / (3 * avg f (width f s))) := by
    ext x
    have hpoint : (fun y : ℝ => F (Fin.snoc x y)) =
        (fun y : ℝ => (y * y) * intervalLaw f s (Fin.snoc x y)) := by
      ext y
      simp [F, Fin.snoc_last]
    rw [hpoint, integral_sq_mul_intervalLaw_snoc]
  rw [hinner, integral_div]
  rfl

theorem cov_intervalLaw_last_last {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s))
    (hmom : ∀ (a : Fin n → ℕ) (k : ℕ),
      Integrable (fun x => (∏ i, x i ^ a i) * |centered f x| ^ k * f x)) :
    cov (intervalLaw f s) (Fin.last n) (Fin.last n) =
      avg f (fun x => width f s x ^ 3) / (3 * avg f (width f s)) :=
  cov_intervalLaw_last_last_of_integrable hf hZ
    (integrable_width_pow_mul hf s
      ((integrable_prod_pow_iff_integrable_norm_pow hf).mp hmom) 3)

theorem cov_det_intervalLaw_of_integrable {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s))
    (hw3 : Integrable (fun x => width f s x ^ 3 * f x))
    (hxx : ∀ i j : Fin n, Integrable (fun x => x i * x j * width f s x * f x)) :
    (cov (intervalLaw f s)).det =
      (avg f (fun x => width f s x ^ 3) / (3 * avg f (width f s))) *
        (Matrix.of fun i j : Fin n =>
          avg f (fun x => x i * x j * width f s x) / avg f (width f s)).det := by
  rw [det_eq_last_mul_det_castSucc (cov (intervalLaw f s))
    (cov_intervalLaw_castSucc_last f s) (cov_intervalLaw_last_castSucc f s),
    cov_intervalLaw_last_last_of_integrable hf hZ hw3]
  congr 2
  ext i j
  exact cov_intervalLaw_castSucc_castSucc_of_integrable hf hZ (hxx i j)

theorem cov_det_intervalLaw_of_norm {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s))
    (hmom : ∀ p q : ℕ, Integrable (fun x => ‖x‖ ^ p * |centered f x| ^ q * f x)) :
    (cov (intervalLaw f s)).det =
      (avg f (fun x => width f s x ^ 3) / (3 * avg f (width f s))) *
        (Matrix.of fun i j : Fin n =>
          avg f (fun x => x i * x j * width f s x) / avg f (width f s)).det :=
  cov_det_intervalLaw_of_integrable hf hZ
    (integrable_width_pow_mul hf s hmom 3)
    (integrable_coord_mul_coord_mul_width_mul hf s hmom)

/-- Exact covariance determinant formula for `intervalLaw f s` in Section 5. -/
theorem cov_det_intervalLaw {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s))
    (hmom : ∀ (a : Fin n → ℕ) (k : ℕ),
      Integrable (fun x => (∏ i, x i ^ a i) * |centered f x| ^ k * f x)) :
    (cov (intervalLaw f s)).det =
      (avg f (fun x => width f s x ^ 3) / (3 * avg f (width f s))) *
        (Matrix.of fun i j : Fin n =>
          avg f (fun x => x i * x j * width f s x) / avg f (width f s)).det :=
  cov_det_intervalLaw_of_norm hf hZ ((integrable_prod_pow_iff_integrable_norm_pow hf).mp hmom)

/-! ### Exact differential entropy of `intervalLaw f s` -/

theorem mul_log_div_two_normalizer {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s)) (x : Vec n) :
    (f x * width f s x / avg f (width f s)) * Real.log (f x / (2 * avg f (width f s))) =
      -(((Real.log (2 * avg f (width f s)) + entropy f) / avg f (width f s)) *
          (width f s x * f x) +
        (centered f x * width f s x * f x) / avg f (width f s)) := by
  rcases eq_or_lt_of_le (hf.nonneg x) with hfx | hfx
  · simp [← hfx]
  · have h2Z : 2 * avg f (width f s) ≠ 0 := by linarith
    have hlog : Real.log (f x / (2 * avg f (width f s))) =
        -(Real.log (2 * avg f (width f s)) + entropy f + centered f x) := by
      rw [Real.log_div (ne_of_gt hfx) h2Z]
      unfold centered
      ring
    rw [hlog]
    ring

theorem entropy_intervalLaw_of_integrable {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s))
    (hw : Integrable (fun x => width f s x * f x))
    (hcw : Integrable (fun x => centered f x * width f s x * f x)) :
    entropy (intervalLaw f s) =
      Real.log (2 * avg f (width f s)) + entropy f +
        avg f (fun x => centered f x * width f s x) / avg f (width f s) := by
  unfold entropy
  set F : Vec (n + 1) → ℝ := fun z => intervalLaw f s z * Real.log (intervalLaw f s z)
  set G : Vec n → ℝ := fun x =>
    ((Real.log (2 * avg f (width f s)) + entropy f) / avg f (width f s)) * (width f s x * f x) +
      (centered f x * width f s x * f x) / avg f (width f s)
  have hG_int : Integrable G :=
    (hw.const_mul _).add (hcw.div_const _)
  have hFm : Measurable F :=
    (measurable_intervalLaw hf s).mul (measurable_intervalLaw hf s).log
  have hy : ∀ x : Vec n, Integrable (fun y : ℝ => F (Fin.snoc x y)) := by
    intro x
    have hFxy : (fun y : ℝ => F (Fin.snoc x y)) =
        (fun y : ℝ => intervalLaw f s (Fin.snoc x y) *
          Real.log (f x / (2 * avg f (width f s)))) := by
      ext y
      exact intervalLaw_snoc_mul_log f s x y
    rw [hFxy]
    exact (integrable_intervalLaw_snoc f s x).mul_const _
  have hx : Integrable (fun x : Vec n => ∫ y : ℝ, ‖F (Fin.snoc x y)‖) := by
    have hnorm_eq : (fun x : Vec n => ∫ y : ℝ, ‖F (Fin.snoc x y)‖) =
        (fun x : Vec n => ‖G x‖) := by
      ext x
      have hpoint : (fun y : ℝ => ‖F (Fin.snoc x y)‖) =
          (fun y : ℝ => intervalLaw f s (Fin.snoc x y) *
            |Real.log (f x / (2 * avg f (width f s)))|) := by
        ext y
        dsimp only [F]
        rw [intervalLaw_snoc_mul_log, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (intervalLaw_nonneg hf hZ.le (Fin.snoc x y))]
      have hcoef_nn : 0 ≤ f x * width f s x / avg f (width f s) :=
        div_nonneg (mul_nonneg (hf.nonneg x) (width_nonneg f s x)) hZ.le
      rw [hpoint, integral_mul_const, integral_intervalLaw_snoc,
        ← abs_of_nonneg hcoef_nn, ← abs_mul, mul_log_div_two_normalizer hf hZ x,
        abs_neg, ← Real.norm_eq_abs]
    rw [hnorm_eq]
    exact hG_int.norm
  rw [(integral_snoc_fubini hFm hy hx).2]
  have hinner : (fun x : Vec n => ∫ y : ℝ, F (Fin.snoc x y)) = (fun x : Vec n => -G x) := by
    ext x
    dsimp only [F]
    rw [integral_intervalLaw_snoc_mul_log, mul_log_div_two_normalizer hf hZ x]
  rw [hinner, integral_neg, neg_neg]
  dsimp only [G]
  rw [integral_add (hw.const_mul _) (hcw.div_const _), integral_const_mul, integral_div]
  change ((Real.log (2 * avg f (width f s)) + -(∫ x, f x * Real.log (f x))) /
      avg f (width f s)) * avg f (width f s) +
    avg f (fun x => centered f x * width f s x) / avg f (width f s) =
    Real.log (2 * avg f (width f s)) + -(∫ x, f x * Real.log (f x)) +
      avg f (fun x => centered f x * width f s x) / avg f (width f s)
  rw [div_mul_cancel₀ _ (ne_of_gt hZ)]

theorem entropy_intervalLaw_of_norm {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s))
    (hmom : ∀ p q : ℕ, Integrable (fun x => ‖x‖ ^ p * |centered f x| ^ q * f x)) :
    entropy (intervalLaw f s) =
      Real.log (2 * avg f (width f s)) + entropy f +
        avg f (fun x => centered f x * width f s x) / avg f (width f s) :=
  entropy_intervalLaw_of_integrable hf hZ
    (integrable_width_mul hf s hmom)
    (integrable_centered_mul_width_mul hf s hmom)

/-- Exact differential entropy formula for `intervalLaw f s` in Section 5. -/
theorem entropy_intervalLaw {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s))
    (hmom : ∀ (a : Fin n → ℕ) (k : ℕ),
      Integrable (fun x => (∏ i, x i ^ a i) * |centered f x| ^ k * f x)) :
    entropy (intervalLaw f s) =
      Real.log (2 * avg f (width f s)) + entropy f +
        avg f (fun x => centered f x * width f s x) / avg f (width f s) :=
  entropy_intervalLaw_of_norm hf hZ ((integrable_prod_pow_iff_integrable_norm_pow hf).mp hmom)

/-! ### Consequence for the Section 5 entropy functional `phi (intervalLaw f s)` -/

theorem phi_intervalLaw_of_integrable {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s))
    (hw : Integrable (fun x => width f s x * f x))
    (hw3 : Integrable (fun x => width f s x ^ 3 * f x))
    (hcw : Integrable (fun x => centered f x * width f s x * f x))
    (hxx : ∀ i j : Fin n, Integrable (fun x => x i * x j * width f s x * f x))
    (hB3 : 0 < avg f (fun x => width f s x ^ 3))
    (hCdet : 0 < (Matrix.of fun i j : Fin n =>
      avg f (fun x => x i * x j * width f s x) / avg f (width f s)).det) :
    phi (intervalLaw f s) =
      n * Real.log 12 +
        Real.log (Matrix.of fun i j : Fin n =>
          avg f (fun x => x i * x j * width f s x) / avg f (width f s)).det +
        Real.log (avg f (fun x => width f s x ^ 3)) -
        3 * Real.log (avg f (width f s)) -
        2 * entropy f -
        2 * (avg f (fun x => centered f x * width f s x) / avg f (width f s)) := by
  unfold phi
  rw [cov_det_intervalLaw_of_integrable hf hZ hw3 hxx,
    entropy_intervalLaw_of_integrable hf hZ hw hcw]
  have h3Z : 0 < 3 * avg f (width f s) := by positivity
  have hdiv : 0 < avg f (fun x => width f s x ^ 3) / (3 * avg f (width f s)) :=
    div_pos hB3 h3Z
  rw [Real.log_mul (ne_of_gt hdiv) (ne_of_gt hCdet),
    Real.log_div (ne_of_gt hB3) (ne_of_gt h3Z),
    Real.log_mul (by norm_num) (ne_of_gt hZ),
    Real.log_mul (by norm_num) (ne_of_gt hZ)]
  have hlog12 : Real.log 12 = Real.log 3 + 2 * Real.log 2 := by
    have h12 : (12 : ℝ) = 3 * 2 ^ 2 := by norm_num
    rw [h12, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  push_cast
  linarith

theorem phi_intervalLaw_sub_phi_of_integrable {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s))
    (hw : Integrable (fun x => width f s x * f x))
    (hw3 : Integrable (fun x => width f s x ^ 3 * f x))
    (hcw : Integrable (fun x => centered f x * width f s x * f x))
    (hxx : ∀ i j : Fin n, Integrable (fun x => x i * x j * width f s x * f x))
    (hB3 : 0 < avg f (fun x => width f s x ^ 3))
    (hCdet : 0 < (Matrix.of fun i j : Fin n =>
      avg f (fun x => x i * x j * width f s x) / avg f (width f s)).det) :
    phi (intervalLaw f s) - phi f =
      Real.log (Matrix.of fun i j : Fin n =>
        avg f (fun x => x i * x j * width f s x) / avg f (width f s)).det -
        Real.log (cov f).det +
        Real.log (avg f (fun x => width f s x ^ 3)) -
        3 * Real.log (avg f (width f s)) -
        2 * (avg f (fun x => centered f x * width f s x) / avg f (width f s)) := by
  rw [phi_intervalLaw_of_integrable hf hZ hw hw3 hcw hxx hB3 hCdet]
  unfold phi
  ring

theorem phi_intervalLaw_sub_phi {f : Density n} (hf : Law f) {s : ℝ}
    (hZ : 0 < avg f (width f s))
    (hmom : ∀ (a : Fin n → ℕ) (k : ℕ),
      Integrable (fun x => (∏ i, x i ^ a i) * |centered f x| ^ k * f x))
    (hB3 : 0 < avg f (fun x => width f s x ^ 3))
    (hCdet : 0 < (Matrix.of fun i j : Fin n =>
      avg f (fun x => x i * x j * width f s x) / avg f (width f s)).det) :
    phi (intervalLaw f s) - phi f =
      Real.log (Matrix.of fun i j : Fin n =>
        avg f (fun x => x i * x j * width f s x) / avg f (width f s)).det -
        Real.log (cov f).det +
        Real.log (avg f (fun x => width f s x ^ 3)) -
        3 * Real.log (avg f (width f s)) -
        2 * (avg f (fun x => centered f x * width f s x) / avg f (width f s)) := by
  have hnorm := (integrable_prod_pow_iff_integrable_norm_pow hf).mp hmom
  exact phi_intervalLaw_sub_phi_of_integrable hf hZ
    (integrable_width_mul hf s hnorm)
    (integrable_width_pow_mul hf s hnorm 3)
    (integrable_centered_mul_width_mul hf s hnorm)
    (integrable_coord_mul_coord_mul_width_mul hf s hnorm)
    hB3 hCdet

end SharpSlicing

end
