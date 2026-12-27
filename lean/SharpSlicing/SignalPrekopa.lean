-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SignalMarginal

@[expose] public section
noncomputable section

open MeasureTheory Filter InformationTheory ProbabilityTheory

namespace SharpSlicing.Signal

open Set

variable {n : ℕ}

/-- The slice is bounded, with bounded positive set. These bounds can depend
on the remaining parameters and are used only to justify each integration. -/
def BoxBound (p : Vec n → ℝ) : Prop :=
  ∃ R K : ℝ, 0 ≤ K ∧ ∀ x, p x ≤ K ∧ (0 < p x → ∀ i, |x i| ≤ R)

theorem BoxBound.int {p : Vec n → ℝ} (h : BoxBound p)
    (hp : ∀ x, 0 ≤ p x) (hm : Measurable p) : Integrable p := by
  obtain ⟨R, K, _, hb⟩ := h
  let S := Icc (fun _ : Fin n => -R) (fun _ : Fin n => R)
  have hi : IntegrableOn (fun _ => K) S := integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine (hi.integrable_indicator measurableSet_Icc).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (hp x)]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact (hb x).1
  · rw [indicator_of_notMem hx]
    exact le_of_not_gt fun hpos => hx
      ⟨fun i => (abs_le.mp ((hb x).2 hpos i)).1, fun i => (abs_le.mp ((hb x).2 hpos i)).2⟩

theorem snoc_meas (n : ℕ) : Measurable (fun z : ℝ × Vec n => (Fin.snoc z.2 z.1 : Vec (n+1))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have he : ⇑e.symm = fun z : ℝ × Vec n => (Fin.snoc z.2 z.1 : Vec (n+1)) := by
    funext z
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [← he]
  exact e.symm.measurable

theorem snoc_dominating {p : Vec (n+1) → ℝ} (h : BoxBound p) :
    ∃ D : ℝ → ℝ, Integrable D ∧ ∀ x : Vec n, ∀ r : ℝ, p (Fin.snoc x r) ≤ D r := by
  obtain ⟨R, K, _, hb⟩ := h
  have hi : IntegrableOn (fun _ : ℝ => K) (Icc (-R) R) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine ⟨_, hi.integrable_indicator measurableSet_Icc, fun x r => ?_⟩
  by_cases hr : r ∈ Icc (-R) R
  · rw [indicator_of_mem hr]
    exact (hb _).1
  · rw [indicator_of_notMem hr]
    apply le_of_not_gt
    intro hpos
    have hle := (hb (Fin.snoc x r)).2 hpos (Fin.last n)
    rw [Fin.snoc_last] at hle
    exact hr (abs_le.mp hle)

theorem snoc_int {p : Vec (n+1) → ℝ} (h : BoxBound p) (hp : ∀ x, 0 ≤ p x)
    (hm : Measurable p) (x : Vec n) :
    Integrable (fun r : ℝ => p (Fin.snoc x r)) := by
  obtain ⟨D,hD,hle⟩ := snoc_dominating h
  have hs : Measurable (fun r : ℝ => p (Fin.snoc x r)) :=
    (hm.comp (snoc_meas n)).comp (measurable_id.prodMk measurable_const)
  refine hD.mono' hs.aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_of_nonneg (hp _)]
  exact hle x r

def lastIntegral (p : Vec (n+1) → ℝ) (x : Vec n) : ℝ := ∫ r : ℝ, p (Fin.snoc x r)

theorem lastIntegral_bound {p : Vec (n+1) → ℝ} (h : BoxBound p)
    (hp : ∀ x, 0 ≤ p x) : BoxBound (lastIntegral p) := by
  obtain ⟨D,hD,hle⟩ := snoc_dominating h
  obtain ⟨R,K,_,hb⟩ := h
  refine ⟨R, max 0 (∫ r, D r), le_max_left _ _, fun x => ⟨?_, ?_⟩⟩
  · exact (integral_mono_of_nonneg (ae_of_all _ fun _ => hp _) hD
      (ae_of_all _ (hle x))).trans (le_max_right _ _)
  · intro hpos i
    obtain ⟨r, hr⟩ := exists_ne_zero_of_integral_ne_zero
      (show (∫ r : ℝ, p (Fin.snoc x r)) ≠ 0 from hpos.ne')
    simpa only [Fin.snoc_castSucc] using
      (hb (Fin.snoc x r)).2 ((hp _).lt_of_ne hr.symm) i.castSucc

theorem lastIntegral_meas {p : Vec (n+1) → ℝ} (hm : Measurable p) :
    Measurable (lastIntegral p) := by
  have h : Measurable (fun z : ℝ × Vec n => p (Fin.snoc z.2 z.1)) :=
    hm.comp (snoc_meas n)
  exact h.stronglyMeasurable.integral_prod_left'.measurable

theorem lastIntegral_eq {p : Vec (n+1) → ℝ} (hi : Integrable p) :
    (∫ x, lastIntegral p x) = ∫ y, p y := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have h : Integrable (fun z => p (e.symm z)) (volume.prod volume) :=
    he.symm.integrable_comp_of_integrable hi
  rw [← he.symm.integral_comp' p, integral_prod_symm _ h]
  simp only [lastIntegral, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp

theorem snoc_mix (x y : Vec n) (r s a b : ℝ) :
    (Fin.snoc (a • x + b • y) (a*r+b*s) : Vec (n+1)) =
      a • (Fin.snoc x r : Vec (n+1)) + b • (Fin.snoc y s : Vec (n+1)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

theorem zero_integral (p : Vec 0 → ℝ) : (∫ x, p x) = p 0 := by
  have h : (Set.univ : Set (Vec 0)) = Icc 0 0 := by
    ext x
    rw [Subsingleton.elim x 0]
    simp
  have hv : (volume : Measure (Vec 0)).real univ = 1 := by
    rw [h, measureReal_def, Real.volume_Icc_pi]
    simp
  have he : p = fun _ => p 0 := funext fun x => congrArg p (Subsingleton.elim _ _)
  calc
    _ = ∫ _ : Vec 0, p 0 := by exact integral_congr_ae (Eventually.of_forall (congrFun he))
    _ = _ := by rw [integral_const, hv, one_smul]

/-- Prékopa's marginal theorem for the bounded sections needed here, proved by
successive one-dimensional integration. -/
theorem logShape_integral_vec {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (g : X × Vec n → ℝ) (hp : ∀ z, 0 ≤ g z)
    (hm : ∀ x, Measurable (fun y => g (x,y)))
    (hb : ∀ x, BoxBound (fun y => g (x,y))) (hc : LogShape g) :
    LogShape (fun x => ∫ y, g (x,y)) := by
  induction n with
  | zero =>
    simp_rw [zero_integral]
    exact hc.comp (fun x => (x, 0)) (fun _ _ _ _ _ => Prod.ext rfl (by simp))
  | succ n ih =>
    let G (z : X × Vec n) := lastIntegral (fun y => g (z.1,y)) z.2
    have hG : LogShape G := by
      let T (z : (X × Vec n) × ℝ) : X × Vec (n+1) := (z.1.1, Fin.snoc z.1.2 z.2)
      have ht : LogShape (fun z => g (T z)) :=
        hc.comp T fun z w a b _ => Prod.ext rfl (snoc_mix z.1.2 w.1.2 z.2 w.2 a b)
      exact logShape_integral_real (fun _ => hp _) (fun z =>
        snoc_int (hb z.1) (fun _ => hp _) (hm z.1) z.2) ht
    have he : (fun x => ∫ y, g (x,y)) = (fun x => ∫ y, G (x,y)) := by
      funext x
      exact (lastIntegral_eq ((hb x).int (fun _ => hp _) (hm x))).symm
    rw [he]
    exact ih G (fun _ => integral_nonneg fun _ => hp _) (fun x => lastIntegral_meas (hm x))
      (fun x => lastIntegral_bound (hb x) (fun _ => hp _)) hG

end SharpSlicing.Signal

end
