-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ} {f : Density n}
theorem interval_shape (hf : Law f) (s : ℝ) (hs : 0 < s)
    (havg : 0 < avg f (width f s)) :
    UpperSemicontinuous (intervalLaw f s) ∧
    ConcaveOn ℝ {z | 0 < intervalLaw f s z} (fun z => Real.log (intervalLaw f s z)) := by
  let first : Vec (n + 1) → Vec n := fun z i => z i.castSucc
  let last : Vec (n + 1) → ℝ := fun z => z (Fin.last n)
  let c : ℝ := 2 * avg f (width f s)
  have hc : 0 < c := by
    dsimp only [c]
    linarith
  have h_apply : ∀ z : Vec (n + 1),
      intervalLaw f s z =
        if |last z| + s * centered f (first z) ≤ 1 then f (first z) / c else 0 :=
    fun _ => rfl
  have h_first_comb : ∀ (a b : ℝ) (z₁ z₂ : Vec (n + 1)),
      first (a • z₁ + b • z₂) = a • first z₁ + b • first z₂ := by
    intro a b z₁ z₂
    ext i
    rfl
  have h_last_comb : ∀ (a b : ℝ) (z₁ z₂ : Vec (n + 1)),
      last (a • z₁ + b • z₂) = a * last z₁ + b * last z₂ := by
    intro a b z₁ z₂
    change a • z₁ (Fin.last n) + b • z₂ (Fin.last n) = a * z₁ (Fin.last n) + b * z₂ (Fin.last n)
    simp only [smul_eq_mul]
  have h_cond_iff : ∀ (x : Vec n), 0 < f x → ∀ t : ℝ,
      |t| + s * centered f x ≤ 1 ↔ Real.exp ((|t| - 1) / s - entropy f) ≤ f x := by
    intro x hx t
    have hexp : Real.exp ((|t| - 1) / s - entropy f) ≤ f x ↔
        (|t| - 1) / s - entropy f ≤ Real.log (f x) := by
      calc
        Real.exp ((|t| - 1) / s - entropy f) ≤ f x
            ↔ Real.exp ((|t| - 1) / s - entropy f) ≤ Real.exp (Real.log (f x)) := by
              rw [Real.exp_log hx]
        _ ↔ (|t| - 1) / s - entropy f ≤ Real.log (f x) := Real.exp_le_exp
    rw [hexp]
    unfold centered
    constructor
    · intro h
      have h1 : |t| - 1 ≤ (Real.log (f x) + entropy f) * s := by
        have hid : |t| - 1 - (Real.log (f x) + entropy f) * s =
            |t| + s * (-Real.log (f x) - entropy f) - 1 := by ring
        linarith
      have h2 : (|t| - 1) / s ≤ Real.log (f x) + entropy f :=
        (div_le_iff₀ hs).mpr h1
      linarith
    · intro h
      have h1 : (|t| - 1) / s ≤ Real.log (f x) + entropy f := by linarith
      have h2 : |t| - 1 ≤ (Real.log (f x) + entropy f) * s :=
        (div_le_iff₀ hs).mp h1
      have hid : |t| + s * (-Real.log (f x) - entropy f) - 1 =
          |t| - 1 - (Real.log (f x) + entropy f) * s := by ring
      linarith
  have h_nonneg : ∀ z : Vec (n + 1), 0 ≤ intervalLaw f s z := by
    intro z
    rw [h_apply]
    by_cases hcond : |last z| + s * centered f (first z) ≤ 1
    · rw [ite_eq_left hcond]
      exact div_nonneg (hf.nonneg (first z)) hc.le
    · rw [ite_eq_right hcond]
  have hfirst : Continuous first :=
    continuous_pi fun i => continuous_apply i.castSucc
  have hlast : Continuous last :=
    continuous_apply (Fin.last n)
  have h_closed_le : ∀ (a : Vec (n + 1) → ℝ), Continuous a →
      IsClosed {z | a z ≤ f (first z)} := by
    intro a ha
    have hopen : IsOpen {z | f (first z) < a z} := by
      rw [isOpen_iff_mem_nhds]
      intro z₀ hz₀
      change f (first z₀) < a z₀ at hz₀
      let m : ℝ := (f (first z₀) + a z₀) / 2
      have hm1 : f (first z₀) < m := by dsimp only [m]; linarith
      have hm2 : m < a z₀ := by dsimp only [m]; linarith
      have h1 : ∀ᶠ z in 𝓝 z₀, f (first z) < m :=
        (hfirst.tendsto z₀).eventually (hf.upper (first z₀) m hm1)
      have h2_open : IsOpen (a ⁻¹' Ioi m) := isOpen_Ioi.preimage ha
      have h2 : ∀ᶠ z in 𝓝 z₀, m < a z := h2_open.mem_nhds hm2
      exact (h1.and h2).mono fun _ hz => lt_trans hz.1 hz.2
    have hcompl : {z | a z ≤ f (first z)} = ({z | f (first z) < a z})ᶜ := by
      ext z
      simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
    rw [hcompl]
    exact hopen.isClosed_compl
  have h_superlevel : ∀ {b : ℝ}, 0 < b →
      {z | b ≤ intervalLaw f s z} =
        {z | b * c ≤ f (first z)} ∩
        {z | Real.exp ((|last z| - 1) / s - entropy f) ≤ f (first z)} := by
    intro b hb
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro h
      rw [h_apply] at h
      by_cases hcond : |last z| + s * centered f (first z) ≤ 1
      · rw [ite_eq_left hcond, le_div_iff₀ hc] at h
        have hfx : 0 < f (first z) := lt_of_lt_of_le (mul_pos hb hc) h
        exact ⟨h, (h_cond_iff (first z) hfx (last z)).mp hcond⟩
      · rw [ite_eq_right hcond] at h
        linarith
    · rintro ⟨h1, h2⟩
      have hfx : 0 < f (first z) := lt_of_lt_of_le (mul_pos hb hc) h1
      have hcond : |last z| + s * centered f (first z) ≤ 1 :=
        (h_cond_iff (first z) hfx (last z)).mpr h2
      rw [h_apply, ite_eq_left hcond, le_div_iff₀ hc]
      exact h1
  have h_upper : UpperSemicontinuous (intervalLaw f s) := by
    have h_closed : ∀ b : ℝ, IsClosed {z | b ≤ intervalLaw f s z} := by
      intro b
      by_cases hb : 0 < b
      · rw [h_superlevel hb]
        have h1 : IsClosed {z | b * c ≤ f (first z)} :=
          h_closed_le (fun _ => b * c) continuous_const
        have hcont : Continuous (fun z : Vec (n + 1) =>
            Real.exp ((|last z| - 1) / s - entropy f)) :=
          Real.continuous_exp.comp
            ((((continuous_abs.comp hlast).sub continuous_const).div_const s).sub continuous_const)
        have h2 : IsClosed {z | Real.exp ((|last z| - 1) / s - entropy f) ≤ f (first z)} :=
          h_closed_le (fun z => Real.exp ((|last z| - 1) / s - entropy f)) hcont
        exact h1.inter h2
      · have huniv : {z | b ≤ intervalLaw f s z} = Set.univ := by
          ext z
          simp only [mem_ofPred_eq, mem_univ, iff_true]
          exact le_trans (not_lt.mp hb) (h_nonneg z)
        rw [huniv]
        exact isClosed_univ
    intro z y hy
    have hopen : IsOpen {w | intervalLaw f s w < y} := by
      have hcompl : {w | intervalLaw f s w < y} = ({w | y ≤ intervalLaw f s w})ᶜ := by
        ext w
        simp only [mem_ofPred_eq, mem_compl_iff, not_le]
      rw [hcompl]
      exact (h_closed y).isOpen_compl
    exact hopen.mem_nhds hy
  have h_pos_iff : ∀ z : Vec (n + 1),
      0 < intervalLaw f s z ↔
        0 < f (first z) ∧ |last z| + s * centered f (first z) ≤ 1 := by
    intro z
    rw [h_apply]
    by_cases hcond : |last z| + s * centered f (first z) ≤ 1
    · rw [ite_eq_left hcond]
      constructor
      · intro h
        rw [lt_div_iff₀ hc, zero_mul] at h
        exact ⟨h, hcond⟩
      · rintro ⟨hfx, _⟩
        exact div_pos hfx hc
    · rw [ite_eq_right hcond]
      constructor
      · intro h
        exact (lt_irrefl 0 h).elim
      · rintro ⟨_, h⟩
        exact (hcond h).elim
  have h_conv : Convex ℝ {z | 0 < intervalLaw f s z} := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have ⟨hx₁, hc₁⟩ := (h_pos_iff z₁).mp hz₁
    have ⟨hx₂, hc₂⟩ := (h_pos_iff z₂).mp hz₂
    rw [mem_ofPred_eq, h_pos_iff]
    refine ⟨?_, ?_⟩
    · rw [h_first_comb]
      exact hf.concave.1 hx₁ hx₂ ha hb hab
    · have habs : |last (a • z₁ + b • z₂)| ≤ a * |last z₁| + b * |last z₂| := by
        rw [h_last_comb]
        calc
          |a * last z₁ + b * last z₂|
              ≤ |a * last z₁| + |b * last z₂| := abs_add_le _ _
          _ = |a| * |last z₁| + |b| * |last z₂| := by rw [abs_mul, abs_mul]
          _ = a * |last z₁| + b * |last z₂| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
      have hlog : a * Real.log (f (first z₁)) + b * Real.log (f (first z₂)) ≤
          Real.log (f (first (a • z₁ + b • z₂))) := by
        rw [h_first_comb]
        simpa only [smul_eq_mul] using hf.concave.2 hx₁ hx₂ ha hb hab
      have hcent : centered f (first (a • z₁ + b • z₂)) ≤
          a * centered f (first z₁) + b * centered f (first z₂) := by
        unfold centered
        have hlin : a * (-Real.log (f (first z₁)) - entropy f) +
            b * (-Real.log (f (first z₂)) - entropy f) =
            -(a * Real.log (f (first z₁)) + b * Real.log (f (first z₂))) -
              (a + b) * entropy f := by ring
        rw [hlin, hab, one_mul]
        linarith
      have hscent : s * centered f (first (a • z₁ + b • z₂)) ≤
          s * (a * centered f (first z₁) + b * centered f (first z₂)) :=
        mul_le_mul_of_nonneg_left hcent hs.le
      have ha1 : a * (|last z₁| + s * centered f (first z₁)) ≤ a := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hc₁ ha
      have hb1 : b * (|last z₂| + s * centered f (first z₂)) ≤ b := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hc₂ hb
      have hring : (a * |last z₁| + b * |last z₂|) +
          s * (a * centered f (first z₁) + b * centered f (first z₂)) =
          a * (|last z₁| + s * centered f (first z₁)) +
          b * (|last z₂| + s * centered f (first z₂)) := by ring
      linarith
  have h_log_pos : ∀ {z : Vec (n + 1)}, 0 < intervalLaw f s z →
      Real.log (intervalLaw f s z) = Real.log (f (first z)) - Real.log c := by
    intro z hz
    have ⟨hfx, hcond⟩ := (h_pos_iff z).mp hz
    rw [h_apply, ite_eq_left hcond, Real.log_div hfx.ne' hc.ne']
  have h_concave : ConcaveOn ℝ {z | 0 < intervalLaw f s z}
      (fun z => Real.log (intervalLaw f s z)) := by
    refine ⟨h_conv, ?_⟩
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hz₁₂ : 0 < intervalLaw f s (a • z₁ + b • z₂) := h_conv hz₁ hz₂ ha hb hab
    have hx₁ : 0 < f (first z₁) := ((h_pos_iff z₁).mp hz₁).1
    have hx₂ : 0 < f (first z₂) := ((h_pos_iff z₂).mp hz₂).1
    have hlog : a * Real.log (f (first z₁)) + b * Real.log (f (first z₂)) ≤
        Real.log (f (first (a • z₁ + b • z₂))) := by
      rw [h_first_comb]
      simpa only [smul_eq_mul] using hf.concave.2 hx₁ hx₂ ha hb hab
    simp only [smul_eq_mul]
    rw [h_log_pos hz₁, h_log_pos hz₂, h_log_pos hz₁₂]
    have hlin : a * (Real.log (f (first z₁)) - Real.log c) +
        b * (Real.log (f (first z₂)) - Real.log c) =
        (a * Real.log (f (first z₁)) + b * Real.log (f (first z₂))) -
          (a + b) * Real.log c := by ring
    rw [hlin, hab, one_mul]
    linarith
  exact ⟨h_upper, h_concave⟩

end SharpSlicing

end
