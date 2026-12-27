-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace LogDet

lemma tendsto_s : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

lemma eventually_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s :=
  self_mem_nhdsWithin

lemma eventually_ne_zero : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≠ 0 :=
  eventually_pos.mono fun _ hs => ne_of_gt hs

lemma sign_smul_real {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ℝ) :
    Equiv.Perm.sign σ • x = ((Equiv.Perm.sign σ : ℤ) : ℝ) * x := by
  rw [Units.smul_def, zsmul_eq_mul]

lemma tendsto_entry_div_one {n : ℕ} (M : Mat n) (A : ℝ → Mat n)
    (h : ∀ i j, Tendsto (fun s : ℝ => (A s i j - (1 - s • M : Mat n) i j) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (i j : Fin n) :
    Tendsto (fun s : ℝ => (A s i j - (1 - s • M : Mat n) i j) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmul := tendsto_s.mul (h i j)
  rw [mul_zero] at hmul
  refine hmul.congr' (eventually_ne_zero.mono fun s hs => ?_)
  calc s * ((A s i j - (1 - s • M : Mat n) i j) / s ^ 2)
      = (s * (A s i j - (1 - s • M : Mat n) i j)) / (s * s) := by
          rw [mul_div_assoc, sq]
    _ = (A s i j - (1 - s • M : Mat n) i j) / s :=
          mul_div_mul_left _ _ hs

lemma tendsto_offdiag_div {n : ℕ} (M : Mat n) (A : ℝ → Mat n)
    (h : ∀ i j, Tendsto (fun s : ℝ => (A s i j - (1 - s • M : Mat n) i j) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    {i j : Fin n} (hij : i ≠ j) :
    Tendsto (fun s : ℝ => A s i j / s) (𝓝[>] (0 : ℝ)) (𝓝 (-M i j)) := by
  have h1 := (tendsto_entry_div_one M A h i j).sub (tendsto_const_nhds (x := M i j))
  rw [zero_sub] at h1
  refine h1.congr' (eventually_ne_zero.mono fun s hs => ?_)
  simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, smul_eq_mul, zero_sub,
    sub_neg_eq_add]
  rw [add_div, mul_div_cancel_left₀ _ hs, add_sub_cancel_right]

lemma tendsto_entry {n : ℕ} (M : Mat n) (A : ℝ → Mat n)
    (h : ∀ i j, Tendsto (fun s : ℝ => (A s i j - (1 - s • M : Mat n) i j) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (i j : Fin n) :
    Tendsto (fun s : ℝ => A s i j) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : Mat n) i j)) := by
  have h1 : Tendsto
      (fun s : ℝ => s ^ 2 * ((A s i j - (1 - s • M : Mat n) i j) / s ^ 2) +
        ((1 : Mat n) i j - s * M i j))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 : Mat n) i j)) := by
    have h2 := ((tendsto_s.pow 2).mul (h i j)).add
      ((tendsto_const_nhds (x := (1 : Mat n) i j)).sub
        (tendsto_s.mul (tendsto_const_nhds (x := M i j))))
    simpa using h2
  refine h1.congr' (eventually_ne_zero.mono fun s hs => ?_)
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_div_cancel₀ _ hs2]
  ring

lemma tendsto_finset_prod_taylor_two {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a : ι → ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, Tendsto (fun s : ℝ => (f i s - (1 - s * a i)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s : ℝ => ((∏ i ∈ S, f i s) - (1 - s * ∑ i ∈ S, a i)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (((∑ i ∈ S, a i) ^ 2 - ∑ i ∈ S, a i ^ 2) / 2)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, mul_zero, sub_zero, sub_self, zero_div,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact tendsto_const_nhds
  | insert k S hk ih =>
    have hS : ∀ i ∈ S, Tendsto (fun s : ℝ => (f i s - (1 - s * a i)) / s ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih hS
    have hk' := hf k (Finset.mem_insert_self k S)
    set sumA := ∑ i ∈ S, a i
    set Q := (sumA ^ 2 - ∑ i ∈ S, a i ^ 2) / 2
    set rP : ℝ → ℝ := fun s => ((∏ i ∈ S, f i s) - (1 - s * sumA)) / s ^ 2
    set rk : ℝ → ℝ := fun s => (f k s - (1 - s * a k)) / s ^ 2
    have hlim : Tendsto
        (fun s : ℝ => sumA * a k + rP s + rk s - s * (a k * rP s + sumA * rk s) +
          s ^ 2 * (rP s * rk s))
        (𝓝[>] (0 : ℝ))
        (𝓝 (((∑ i ∈ insert k S, a i) ^ 2 - ∑ i ∈ insert k S, a i ^ 2) / 2)) := by
      have h1 := ((((tendsto_const_nhds (x := sumA * a k)).add ih').add hk').sub
        (tendsto_s.mul (((tendsto_const_nhds (x := a k)).mul ih').add
          ((tendsto_const_nhds (x := sumA)).mul hk')))).add
        ((tendsto_s.pow 2).mul (ih'.mul hk'))
      convert h1 using 2
      simp only [Q, sumA, Finset.sum_insert hk]
      ring
    refine hlim.congr' (eventually_ne_zero.mono fun s hs => ?_)
    dsimp only
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    have hP_eq : (∏ i ∈ S, f i s) = 1 - s * sumA + s ^ 2 * rP s := by
      dsimp only [rP]
      rw [mul_div_cancel₀ _ hs2]
      ring
    have hk_eq : f k s = 1 - s * a k + s ^ 2 * rk s := by
      dsimp only [rk]
      rw [mul_div_cancel₀ _ hs2]
      ring
    rw [Finset.prod_insert hk, Finset.sum_insert hk, hP_eq, hk_eq]
    have h_alg :
        (1 - s * a k + s ^ 2 * rk s) * (1 - s * sumA + s ^ 2 * rP s) - (1 - s * (a k + sumA)) =
          s ^ 2 * (sumA * a k + rP s + rk s - s * (a k * rP s + sumA * rk s) +
            s ^ 2 * (rP s * rk s)) := by ring
    rw [h_alg, mul_div_cancel_left₀ _ hs2]

lemma tendsto_perm_three_le {n : ℕ} (M : Mat n) (A : ℝ → Mat n)
    (h : ∀ i j, Tendsto (fun s : ℝ => (A s i j - (1 - s • M : Mat n) i j) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    {σ : Equiv.Perm (Fin n)} (hσ : 3 ≤ σ.supportFinset.card) :
    Tendsto (fun s : ℝ => (Equiv.Perm.sign σ • ∏ i : Fin n, A s (σ i) i) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hσ
  have h_rest : Tendsto (fun s : ℝ => ∏ i ∈ Finset.univ \ T, A s (σ i) i)
      (𝓝[>] (0 : ℝ)) (𝓝 (∏ i ∈ Finset.univ \ T, (1 : Mat n) (σ i) i)) :=
    tendsto_finsetProd _ fun i _ => tendsto_entry M A h (σ i) i
  have h_T : Tendsto (fun s : ℝ => ∏ i ∈ T, (A s (σ i) i / s))
      (𝓝[>] (0 : ℝ)) (𝓝 (∏ i ∈ T, (-M (σ i) i))) := by
    refine tendsto_finsetProd _ fun i hi => ?_
    have hi_ne : σ i ≠ i := Equiv.Perm.mem_supportFinset_iff.mp (hT_sub hi)
    exact tendsto_offdiag_div M A h hi_ne
  have h_prod : Tendsto (fun s : ℝ => (∏ i : Fin n, A s (σ i) i) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := (tendsto_s.mul h_rest).mul h_T
    rw [zero_mul, zero_mul] at h1
    refine h1.congr' (eventually_ne_zero.mono fun s hs => ?_)
    dsimp only
    have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
    have h_split : (∏ i : Fin n, A s (σ i) i) =
        (∏ i ∈ Finset.univ \ T, A s (σ i) i) * (∏ i ∈ T, A s (σ i) i) :=
      (Finset.prod_sdiff (Finset.subset_univ T)).symm
    have h_div : (∏ i ∈ T, (A s (σ i) i / s)) = (∏ i ∈ T, A s (σ i) i) / s ^ 3 := by
      rw [Finset.prod_div_distrib, Finset.prod_const, hT_card]
    rw [h_div, h_split, eq_div_iff (pow_ne_zero 2 hs)]
    calc s * (∏ i ∈ Finset.univ \ T, A s (σ i) i) * ((∏ i ∈ T, A s (σ i) i) / s ^ 3) * s ^ 2
        = ((∏ i ∈ Finset.univ \ T, A s (σ i) i) * (∏ i ∈ T, A s (σ i) i)) *
            (s ^ 3 / s ^ 3) := by ring
      _ = (∏ i ∈ Finset.univ \ T, A s (σ i) i) * (∏ i ∈ T, A s (σ i) i) := by
          rw [div_self hs3, mul_one]
  have h_signed := h_prod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  rw [mul_zero] at h_signed
  refine h_signed.congr (fun s => ?_)
  rw [sign_smul_real, mul_div_assoc]

lemma tendsto_perm_swap {n : ℕ} (M : Mat n) (A : ℝ → Mat n)
    (h : ∀ i j, Tendsto (fun s : ℝ => (A s i j - (1 - s • M : Mat n) i j) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    {i j : Fin n} (hij : i ≠ j) :
    Tendsto
      (fun s : ℝ => (Equiv.Perm.sign (Equiv.swap i j) •
        ∏ k : Fin n, A s (Equiv.swap i j k) k) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(M i j * M j i))) := by
  let T : Finset (Fin n) := {i, j}
  have h_rest : Tendsto (fun s : ℝ => ∏ k ∈ Finset.univ \ T, A s (Equiv.swap i j k) k)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ => ∏ k ∈ Finset.univ \ T, A s (Equiv.swap i j k) k)
        (𝓝[>] (0 : ℝ)) (𝓝 (∏ _k ∈ Finset.univ \ T, (1 : ℝ))) := by
      refine tendsto_finsetProd _ fun k hk => ?_
      simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hk
      rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
      simpa [Matrix.one_apply_eq] using tendsto_entry M A h k k
    simpa using h1
  have h_prod : Tendsto (fun s : ℝ => (∏ k : Fin n, A s (Equiv.swap i j k) k) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (M i j * M j i)) := by
    have h1 := (h_rest.mul (tendsto_offdiag_div M A h hij.symm)).mul
      (tendsto_offdiag_div M A h hij)
    have hlim_eq : (1 : ℝ) * (-M j i) * (-M i j) = M i j * M j i := by ring
    rw [hlim_eq] at h1
    refine h1.congr' (eventually_ne_zero.mono fun s _ => ?_)
    dsimp only
    have h_split : (∏ k : Fin n, A s (Equiv.swap i j k) k) =
        (∏ k ∈ Finset.univ \ T, A s (Equiv.swap i j k) k) *
          (∏ k ∈ T, A s (Equiv.swap i j k) k) :=
      (Finset.prod_sdiff (Finset.subset_univ T)).symm
    have h_pair : (∏ k ∈ T, A s (Equiv.swap i j k) k) = A s j i * A s i j := by
      simp [T, Finset.prod_pair hij]
    rw [h_split, h_pair]
    ring
  have h_signed := h_prod.const_mul (-1 : ℝ)
  have h_neg : (-1 : ℝ) * (M i j * M j i) = -(M i j * M j i) := by ring
  rw [h_neg] at h_signed
  refine h_signed.congr (fun s => ?_)
  rw [sign_smul_real, Equiv.Perm.sign_swap hij]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  ring

lemma sum_symm_upper_tri {n : ℕ} (g : Fin n → Fin n → ℝ) (hg : ∀ i j, g i j = g j i) :
    (∑ i : Fin n, ∑ j : Fin n, g i j) =
      (∑ i : Fin n, g i i) +
        2 * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          g p.1 p.2 := by
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 = p.2)]
  have h_diag : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2), g p.1 p.2) =
      ∑ i : Fin n, g i i := by
    refine (Finset.sum_bij (fun (i : Fin n) _ => (i, i)) ?_ ?_ ?_ ?_).symm
    · intro i _; simp
    · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp⟩
    · intro i _; rfl
  rw [h_diag]
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 = p.2))
    (fun p : Fin n × Fin n => p.1 < p.2)]
  have h_f1 : (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 = p.2)).filter
      (fun p => p.1 < p.2) =
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact ne_of_lt
  have h_f2 : (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 = p.2)).filter
      (fun p => ¬ p.1 < p.2) =
      Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [h_f1, h_f2]
  have h_lower : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), g p.1 p.2) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), g p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(p.2, p.1), ?_, Prod.eta p⟩
      simp [hp]
    · intro p _
      exact hg p.1 p.2
  rw [h_lower]
  ring

lemma sum_card_supportFinset_eq_two {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) :
    (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => σ.supportFinset.card = 2), F σ) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        F (Equiv.swap p.1 p.2) := by
  refine (Finset.sum_bij (fun (p : Fin n × Fin n) _ => Equiv.swap p.1 p.2) ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact Equiv.Perm.card_supportFinset_swap (ne_of_lt hp)
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h1 : Equiv.swap p₂.1 p₂.2 p₁.1 = p₁.2 := by
      rw [← h, Equiv.swap_apply_left]
    by_cases ha : p₁.1 = p₂.1
    · rw [ha, Equiv.swap_apply_left] at h1
      exact Prod.ext ha h1.symm
    · by_cases hb : p₁.1 = p₂.2
      · rw [hb, Equiv.swap_apply_right] at h1
        exfalso
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb] at h1
        exfalso
        exact (ne_of_lt hp₁) h1
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.Perm.card_supportFinset_eq_two] at hσ
    obtain ⟨x, y, hxy, rfl⟩ := hσ
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨(x, y), by simp [hlt], rfl⟩
    · exact ⟨(y, x), by simp [hgt], Equiv.swap_comm y x⟩
  · intro p _; rfl

/-- Second-order Taylor expansion of the determinant near the identity matrix. -/
theorem det_taylor {n : ℕ} (M : Mat n) (A : ℝ → Mat n)
    (h : ∀ i j, Tendsto (fun s : ℝ => (A s i j - (1 - s • M : Mat n) i j) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s : ℝ => ((A s).det - (1 - s * M.trace)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((M.trace ^ 2 - (M * M).trace) / 2)) := by
  let S₂ : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ => σ.supportFinset.card = 2)
  let S₃ : Finset (Equiv.Perm (Fin n)) :=
    (Finset.univ.erase 1).filter (fun σ => ¬ σ.supportFinset.card = 2)
  have h_id : Tendsto (fun s : ℝ => ((∏ i : Fin n, A s i i) - (1 - s * M.trace)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((M.trace ^ 2 - ∑ i : Fin n, M i i ^ 2) / 2)) := by
    have hdiag : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Tendsto (fun s : ℝ => (A s i i - (1 - s * M i i)) / s ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro i _
      simpa [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul] using h i i
    simpa [Matrix.trace, Matrix.diag_apply] using
      tendsto_finset_prod_taylor_two Finset.univ (fun i => M i i) (fun i s => A s i i) hdiag
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  have h_S₂ : Tendsto
      (fun s : ℝ => ∑ σ ∈ S₂, (Equiv.Perm.sign σ • ∏ i : Fin n, A s (σ i) i) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ p ∈ P, -(M p.1 p.2 * M p.2 p.1))) := by
    have h_pairs : Tendsto
        (fun s : ℝ => ∑ p ∈ P,
          (Equiv.Perm.sign (Equiv.swap p.1 p.2) •
            ∏ k : Fin n, A s (Equiv.swap p.1 p.2 k) k) / s ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ p ∈ P, -(M p.1 p.2 * M p.2 p.1))) := by
      refine tendsto_finsetSum P fun p hp => ?_
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact tendsto_perm_swap M A h (ne_of_lt hp)
    refine h_pairs.congr fun s => ?_
    exact (sum_card_supportFinset_eq_two
      (fun σ => (Equiv.Perm.sign σ • ∏ i : Fin n, A s (σ i) i) / s ^ 2)).symm
  have h_S₃ : Tendsto
      (fun s : ℝ => ∑ σ ∈ S₃, (Equiv.Perm.sign σ • ∏ i : Fin n, A s (σ i) i) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto
        (fun s : ℝ => ∑ σ ∈ S₃, (Equiv.Perm.sign σ • ∏ i : Fin n, A s (σ i) i) / s ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ _σ ∈ S₃, (0 : ℝ))) := by
      refine tendsto_finsetSum S₃ fun σ hσ => ?_
      simp only [S₃, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hσ
      have h2le : 2 ≤ σ.supportFinset.card :=
        Equiv.Perm.two_le_card_supportFinset_of_ne_one hσ.1
      exact tendsto_perm_three_le M A h (by omega)
    simpa using h1
  have h_sum := (h_id.add h_S₂).add h_S₃
  have h_trace_sq : (M * M).trace =
      (∑ i : Fin n, M i i ^ 2) + 2 * ∑ p ∈ P, M p.1 p.2 * M p.2 p.1 := by
    calc (M * M).trace
        = ∑ i : Fin n, ∑ j : Fin n, M i j * M j i := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      _ = (∑ i : Fin n, M i i * M i i) + 2 * ∑ p ∈ P, M p.1 p.2 * M p.2 p.1 :=
            sum_symm_upper_tri (fun i j => M i j * M j i) (fun i j => mul_comm _ _)
      _ = (∑ i : Fin n, M i i ^ 2) + 2 * ∑ p ∈ P, M p.1 p.2 * M p.2 p.1 := by
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have h_lim_eq :
      (M.trace ^ 2 - ∑ i : Fin n, M i i ^ 2) / 2 +
          (∑ p ∈ P, -(M p.1 p.2 * M p.2 p.1)) + 0 =
        (M.trace ^ 2 - (M * M).trace) / 2 := by
    rw [Finset.sum_neg_distrib, h_trace_sq]
    ring
  rw [h_lim_eq] at h_sum
  refine h_sum.congr fun s => ?_
  have h_erase_filter : (Finset.univ.erase (1 : Equiv.Perm (Fin n))).filter
      (fun σ => σ.supportFinset.card = 2) = S₂ := by
    ext σ
    simp only [S₂, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
      and_iff_right_iff_imp]
    rintro h2 rfl
    simp at h2
  have h_det_split : (A s).det =
      (∏ i : Fin n, A s i i) +
        (∑ σ ∈ S₂, Equiv.Perm.sign σ • ∏ i : Fin n, A s (σ i) i) +
        (∑ σ ∈ S₃, Equiv.Perm.sign σ • ∏ i : Fin n, A s (σ i) i) := by
    rw [Matrix.det_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (1 : Equiv.Perm (Fin n)))
      (fun σ => σ.supportFinset.card = 2), h_erase_filter, add_assoc]
  rw [h_det_split, ← Finset.sum_div, ← Finset.sum_div]
  ring

lemma tendsto_one_sub_det_div {n : ℕ} (M : Mat n) (A : ℝ → Mat n)
    (h : ∀ i j, Tendsto (fun s : ℝ => (A s i j - (1 - s • M : Mat n) i j) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s : ℝ => (1 - (A s).det) / s) (𝓝[>] (0 : ℝ)) (𝓝 M.trace) := by
  have h1 := (tendsto_const_nhds (x := M.trace)).sub (tendsto_s.mul (det_taylor M A h))
  have h_eq : M.trace - 0 * ((M.trace ^ 2 - (M * M).trace) / 2) = M.trace := by ring
  rw [h_eq] at h1
  refine h1.congr' (eventually_ne_zero.mono fun s hs => ?_)
  dsimp only
  have h_mul : s * (((A s).det - (1 - s * M.trace)) / s ^ 2) =
      ((A s).det - (1 - s * M.trace)) / s := by
    calc s * (((A s).det - (1 - s * M.trace)) / s ^ 2)
        = (s * ((A s).det - (1 - s * M.trace))) / (s * s) := by rw [mul_div_assoc, sq]
      _ = ((A s).det - (1 - s * M.trace)) / s := mul_div_mul_left _ _ hs
  rw [h_mul, eq_div_iff hs, sub_mul, div_mul_cancel₀ _ hs]
  ring

lemma tendsto_one_sub_det {n : ℕ} (M : Mat n) (A : ℝ → Mat n)
    (h : ∀ i j, Tendsto (fun s : ℝ => (A s i j - (1 - s • M : Mat n) i j) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s : ℝ => 1 - (A s).det) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 := tendsto_s.mul (tendsto_one_sub_det_div M A h)
  rw [zero_mul] at h1
  refine h1.congr' (eventually_ne_zero.mono fun s hs => ?_)
  exact mul_div_cancel₀ _ hs

/-- Under the second-order expansion hypothesis near `1`, `(A s).det → 1` as `s → 0⁺`. -/
theorem tendsto_det_one {n : ℕ} (M : Mat n) (A : ℝ → Mat n)
    (h : ∀ i j, Tendsto (fun s : ℝ => (A s i j - (1 - s • M : Mat n) i j) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s : ℝ => (A s).det) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_sub_det M A h)
  simpa using h1

/-- Under the second-order expansion hypothesis near `1`, `(A s).det` is eventually positive. -/
theorem eventually_det_pos {n : ℕ} (M : Mat n) (A : ℝ → Mat n)
    (h : ∀ i j, Tendsto (fun s : ℝ => (A s i j - (1 - s • M : Mat n) i j) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (A s).det :=
  (tendsto_det_one M A h).eventually (Ioi_mem_nhds zero_lt_one)

/-- Second-order Taylor expansion of `log det (A s)` near the identity matrix, without symmetry. -/
theorem logdet_taylor_any {n : ℕ} (M : Mat n) (A : ℝ → Mat n)
    (h : ∀ i j, Tendsto (fun s : ℝ => (A s i j - (1 - s • M : Mat n) i j) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s : ℝ => (Real.log (A s).det + s * M.trace) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(M * M).trace / 2)) := by
  let u : ℝ → ℝ := fun s => 1 - (A s).det
  have hu0 : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_one_sub_det M A h
  have hu1 : Tendsto (fun s => u s / s) (𝓝[>] (0 : ℝ)) (𝓝 M.trace) :=
    tendsto_one_sub_det_div M A h
  have hu_abs : Tendsto (fun s => |u s|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hu0.abs
  have h_lt_one : ∀ᶠ s in 𝓝[>] (0 : ℝ), |u s| < 1 :=
    hu_abs.eventually (Iio_mem_nhds zero_lt_one)
  have h_log_rem : Tendsto (fun s : ℝ => (u s + u s ^ 2 / 2 + Real.log (A s).det) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun s => (|u s| / (1 - |u s|)) * (u s / s) ^ 2) ?_ ?_
    · refine (eventually_pos.and h_lt_one).mono fun s ⟨hs_pos, hs_lt⟩ => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hs_pos 2)]
      have h_bound := Real.abs_log_sub_add_sum_range_le hs_lt 2
      have h_range : (∑ i ∈ Finset.range 2, u s ^ (i + 1) / ((i : ℝ) + 1)) +
          Real.log (1 - u s) = u s + u s ^ 2 / 2 + Real.log (A s).det := by
        simp only [u, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        norm_num
      rw [h_range] at h_bound
      have hs2_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
      have h_div := div_le_div_of_nonneg_right h_bound hs2_nonneg
      refine h_div.trans_eq ?_
      have h_abs_cube : |u s| ^ 3 = |u s| * u s ^ 2 := by
        calc |u s| ^ 3 = |u s| * |u s| ^ 2 := by ring
          _ = |u s| * u s ^ 2 := by rw [sq_abs]
      rw [h_abs_cube]
      ring
    · have h_denom : Tendsto (fun s => 1 - |u s|) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu_abs
      have h_frac : Tendsto (fun s => |u s| / (1 - |u s|)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hd := hu_abs.div h_denom one_ne_zero
        rw [Pi.div_def, zero_div] at hd
        exact hd
      have h_prod := h_frac.mul (hu1.pow 2)
      simpa using h_prod
  have h_comb := (h_log_rem.add (det_taylor M A h)).sub
    ((hu1.pow 2).const_mul ((1 : ℝ) / 2))
  have h_lim : (0 : ℝ) + (M.trace ^ 2 - (M * M).trace) / 2 - 1 / 2 * M.trace ^ 2 =
      -(M * M).trace / 2 := by ring
  rw [h_lim] at h_comb
  refine h_comb.congr' (eventually_ne_zero.mono fun s _ => ?_)
  dsimp only [u]
  have h_sq_div : ((1 - (A s).det) / s) ^ 2 = (1 - (A s).det) ^ 2 / s ^ 2 := div_pow _ _ 2
  rw [h_sq_div]
  ring

/-- First derivative within a set of the determinant of a matrix curve passing through `1`. -/
theorem hasDerivWithinAt_det_of_eq_one {n : ℕ} (B : ℝ → Mat n) (B' : Mat n) (S : Set ℝ) (t₀ : ℝ)
    (hB : B t₀ = 1) (hB' : ∀ i j, HasDerivWithinAt (fun t => B t i j) (B' i j) S t₀) :
    HasDerivWithinAt (fun t => (B t).det) B'.trace S t₀ := by
  let term : Equiv.Perm (Fin n) → ℝ → ℝ :=
    fun σ t => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, B t (σ i) i
  let term' : Equiv.Perm (Fin n) → ℝ :=
    fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, B t₀ (σ j) j) * B' (σ i) i
  have h_each : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      HasDerivWithinAt (term σ) (term' σ) S t₀ := by
    intro σ _
    have h_prod : HasDerivWithinAt (fun t => ∏ i ∈ (Finset.univ : Finset (Fin n)), B t (σ i) i)
        (∑ i ∈ (Finset.univ : Finset (Fin n)),
          (∏ j ∈ Finset.univ.erase i, B t₀ (σ j) j) • B' (σ i) i) S t₀ :=
      HasDerivWithinAt.fun_finsetProd fun i _ => hB' (σ i) i
    simpa only [term, term', smul_eq_mul] using
      h_prod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have h_sum : HasDerivWithinAt (fun t => ∑ σ : Equiv.Perm (Fin n), term σ t)
      (∑ σ : Equiv.Perm (Fin n), term' σ) S t₀ :=
    HasDerivWithinAt.fun_sum h_each
  have h_det_eq : (fun t => ∑ σ : Equiv.Perm (Fin n), term σ t) = fun t => (B t).det := by
    ext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact (sign_smul_real σ _).symm
  have h_sum_val : (∑ σ : Equiv.Perm (Fin n), term' σ) = B'.trace := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · dsimp only [term', Matrix.trace, Matrix.diag_apply]
      rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h_ones : (∏ j ∈ Finset.univ.erase i, B t₀ ((1 : Equiv.Perm (Fin n)) j) j) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        rw [hB, Equiv.Perm.one_apply, Matrix.one_apply_eq]
      rw [h_ones, one_mul, Equiv.Perm.one_apply]
    · intro σ _ hσ
      have h2 : 2 ≤ σ.supportFinset.card :=
        Equiv.Perm.two_le_card_supportFinset_of_ne_one hσ
      have h_inner : ∀ i : Fin n,
          (∏ j ∈ Finset.univ.erase i, B t₀ (σ j) j) * B' (σ i) i = 0 := by
        intro i
        have h_not_sub : ¬ σ.supportFinset ⊆ {i} := by
          intro hsub
          have hle := Finset.card_le_card hsub
          rw [Finset.card_singleton] at hle
          omega
        obtain ⟨j, hj_supp, hj_ne⟩ := Finset.not_subset.mp h_not_sub
        rw [Finset.mem_singleton] at hj_ne
        have hj_erase : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
          Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩
        have hj_zero : B t₀ (σ j) j = 0 := by
          rw [hB, Matrix.one_apply_ne (Equiv.Perm.mem_supportFinset_iff.mp hj_supp)]
        have h_prod_zero : (∏ k ∈ Finset.univ.erase i, B t₀ (σ k) k) = 0 :=
          Finset.prod_eq_zero (f := fun k => B t₀ (σ k) k) hj_erase hj_zero
        rw [h_prod_zero, zero_mul]
      simp [term', h_inner]
    · intro h1
      exact False.elim (h1 (Finset.mem_univ _))
  rwa [h_det_eq, h_sum_val] at h_sum

/-- First derivative within a set of `Real.log (B t).det` at a point where `B t₀ = 1`. -/
theorem hasDerivWithinAt_logdet_of_eq_one {n : ℕ} (B : ℝ → Mat n) (B' : Mat n)
    (S : Set ℝ) (t₀ : ℝ)
    (hB : B t₀ = 1) (hB' : ∀ i j, HasDerivWithinAt (fun t => B t i j) (B' i j) S t₀) :
    HasDerivWithinAt (fun t => Real.log (B t).det) B'.trace S t₀ := by
  have hdet0 : (B t₀).det = 1 := by rw [hB, Matrix.det_one]
  have hlog := (hasDerivWithinAt_det_of_eq_one B B' S t₀ hB hB').log
    (by rw [hdet0]; exact one_ne_zero)
  rwa [hdet0, div_one] at hlog

/-- Jacobi's formula within a set for `(B t).det` at any invertible matrix `B t₀`. -/
theorem hasDerivWithinAt_det {n : ℕ} (B : ℝ → Mat n) (B' : Mat n) (S : Set ℝ) (t₀ : ℝ)
    (hdet : (B t₀).det ≠ 0) (hB' : ∀ i j, HasDerivWithinAt (fun t => B t i j) (B' i j) S t₀) :
    HasDerivWithinAt (fun t => (B t).det) ((B t₀).det * ((B t₀)⁻¹ * B').trace) S t₀ := by
  have hunit : IsUnit (B t₀).det := isUnit_iff_ne_zero.mpr hdet
  let A : ℝ → Mat n := fun t => (B t₀)⁻¹ * B t
  have hA0 : A t₀ = 1 := Matrix.nonsing_inv_mul (B t₀) hunit
  have hA' : ∀ i j, HasDerivWithinAt (fun t => A t i j) (((B t₀)⁻¹ * B') i j) S t₀ := by
    intro i j
    simp only [A, Matrix.mul_apply]
    exact HasDerivWithinAt.fun_sum fun k _ => (hB' k j).const_mul ((B t₀)⁻¹ i k)
  have hAdet :=
    (hasDerivWithinAt_det_of_eq_one A ((B t₀)⁻¹ * B') S t₀ hA0 hA').const_mul (B t₀).det
  have h_eq : (fun t => (B t₀).det * (A t).det) = fun t => (B t).det := by
    ext t
    dsimp only [A]
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv_cancel_left (B t₀) (B t) hunit]
  rwa [h_eq] at hAdet

/-- Jacobi's formula within a set for `Real.log (B t).det` at any invertible matrix `B t₀`. -/
theorem hasDerivWithinAt_logdet {n : ℕ} (B : ℝ → Mat n) (B' : Mat n) (S : Set ℝ) (t₀ : ℝ)
    (hdet : (B t₀).det ≠ 0) (hB' : ∀ i j, HasDerivWithinAt (fun t => B t i j) (B' i j) S t₀) :
    HasDerivWithinAt (fun t => Real.log (B t).det) ((B t₀)⁻¹ * B').trace S t₀ := by
  have hlog := (hasDerivWithinAt_det B B' S t₀ hdet hB').log hdet
  rwa [mul_div_cancel_left₀ _ hdet] at hlog

/-- First derivative of the determinant of a matrix curve passing through the identity. -/
theorem hasDerivAt_det_of_eq_one {n : ℕ} (B : ℝ → Mat n) (B' : Mat n) (t₀ : ℝ)
    (hB : B t₀ = 1) (hB' : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) t₀) :
    HasDerivAt (fun t => (B t).det) B'.trace t₀ :=
  hasDerivWithinAt_univ.mp <|
    hasDerivWithinAt_det_of_eq_one B B' univ t₀ hB fun i j => (hB' i j).hasDerivWithinAt

/-- First derivative of `log det (B t)` at a point where `B t₀ = 1`. -/
theorem hasDerivAt_logdet_of_eq_one {n : ℕ} (B : ℝ → Mat n) (B' : Mat n) (t₀ : ℝ)
    (hB : B t₀ = 1) (hB' : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) t₀) :
    HasDerivAt (fun t => Real.log (B t).det) B'.trace t₀ :=
  hasDerivWithinAt_univ.mp <|
    hasDerivWithinAt_logdet_of_eq_one B B' univ t₀ hB fun i j => (hB' i j).hasDerivWithinAt

/-- Jacobi's formula for the derivative of `(B t).det` at any invertible matrix `B t₀`. -/
theorem hasDerivAt_det {n : ℕ} (B : ℝ → Mat n) (B' : Mat n) (t₀ : ℝ)
    (hdet : (B t₀).det ≠ 0) (hB' : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) t₀) :
    HasDerivAt (fun t => (B t).det) ((B t₀).det * ((B t₀)⁻¹ * B').trace) t₀ :=
  hasDerivWithinAt_univ.mp <|
    hasDerivWithinAt_det B B' univ t₀ hdet fun i j => (hB' i j).hasDerivWithinAt

/-- Jacobi's formula for the derivative of `Real.log (B t).det` at any invertible matrix `B t₀`. -/
theorem hasDerivAt_logdet {n : ℕ} (B : ℝ → Mat n) (B' : Mat n) (t₀ : ℝ)
    (hdet : (B t₀).det ≠ 0) (hB' : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) t₀) :
    HasDerivAt (fun t => Real.log (B t).det) ((B t₀)⁻¹ * B').trace t₀ :=
  hasDerivWithinAt_univ.mp <|
    hasDerivWithinAt_logdet B B' univ t₀ hdet fun i j => (hB' i j).hasDerivWithinAt

/-- First derivative of `(B t).det` at `t = 1` when `B 1 = 1` and `B' 1 = -M`. -/
theorem hasDerivAt_det_one {n : ℕ} (M : Mat n) (B : ℝ → Mat n)
    (hB : B 1 = 1) (hB' : ∀ i j, HasDerivAt (fun t => B t i j) (-M i j) 1) :
    HasDerivAt (fun t => (B t).det) (-M.trace) 1 := by
  simpa only [Matrix.trace_neg] using hasDerivAt_det_of_eq_one B (-M) 1 hB hB'

/-- First derivative of `Real.log (B t).det` at `t = 1` when `B 1 = 1` and `B' 1 = -M`. -/
theorem hasDerivAt_logdet_one {n : ℕ} (M : Mat n) (B : ℝ → Mat n)
    (hB : B 1 = 1) (hB' : ∀ i j, HasDerivAt (fun t => B t i j) (-M i j) 1) :
    HasDerivAt (fun t => Real.log (B t).det) (-M.trace) 1 := by
  simpa only [Matrix.trace_neg] using hasDerivAt_logdet_of_eq_one B (-M) 1 hB hB'

end LogDet

/-- Second-order Taylor expansion of `Real.log (A s).det` near the identity matrix. -/
theorem logdet_taylor {n : ℕ} (M : Mat n) (hM : M.IsSymm) (A : ℝ → Mat n)
    (h : ∀ i j, Tendsto (fun s : ℝ => (A s i j - (1 - s • M : Mat n) i j)/s^2) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun s : ℝ => (Real.log (A s).det + s*M.trace)/s^2) (𝓝[>] (0:ℝ)) (𝓝 (-(M*M).trace/2)) := by
  let _ := hM
  exact LogDet.logdet_taylor_any M A h

/-- First derivative of `Real.log (B t).det` at `t = 1` for `B 1 = 1` and `B' 1 = -M`. -/
theorem logdet_hasDerivAt_one {n : ℕ} (M : Mat n) (B : ℝ → Mat n)
    (hB : B 1 = 1) (hB' : ∀ i j, HasDerivAt (fun t => B t i j) (-M i j) 1) :
    HasDerivAt (fun t => Real.log (B t).det) (-M.trace) 1 :=
  LogDet.hasDerivAt_logdet_one M B hB hB'

end SharpSlicing

end
