-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SmallGainRadius

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.SmallGain

open scoped ENNReal

variable {n : ℕ} {f : Density n} {a b r : ℝ}

/-- Polar decomposition with the norm and Haar measure on the project's Vec n. -/
private theorem polar (hn : 1 ≤ n) {S : Set (Vec n)} (hs : MeasurableSet S) :
    volume S = ∫⁻ θ : Direction n, Measure.volumeIoiPow (n - 1)
      {z : Ioi (0:ℝ) | z.val • θ.val ∈ S} ∂(volume : Measure (Vec n)).toSphere := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have he := MeasurePreserving.symm (homeomorphUnitSphereProd (Vec n)).toMeasurableEquiv
    (volume : Measure (Vec n)).measurePreserving_homeomorphUnitSphereProd
  have hm := (measurePreserving_subtypeVal (measurableSet_singleton (0 : Vec n)).compl).comp he
  rw [restrict_compl_singleton] at hm
  rw [← hm.measure_preimage hs.nullMeasurableSet, Measure.prod_apply (hm.measurable hs)]
  simp only [Vec, Module.finrank_pi, Fintype.card_fin]
  rfl

private theorem radial_mass (hn : 1 ≤ n) (hr : 0 ≤ r) :
    Measure.volumeIoiPow (n - 1) {z : Ioi (0:ℝ) | z.val ≤ r} =
      ENNReal.ofReal (r ^ n / n) := by
  have he : Subtype.val '' {z : Ioi (0:ℝ) | z.val ≤ r} = Ioc 0 r := by
    ext s
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.property, hz⟩
    · intro h; exact ⟨⟨s,h.1⟩, h.2, rfl⟩
  rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_le measurable_subtypeVal
    measurable_const), setLIntegral_subtype measurableSet_Ioi _ (fun s : ℝ =>
      ENNReal.ofReal (s ^ (n-1))), he, ← ofReal_integral_eq_lintegral_ofReal
        (intervalIntegral.intervalIntegrable_pow _).1, ← intervalIntegral.integral_of_le hr]
  · simp [Nat.sub_add_cancel hn, Nat.cast_sub hn, zero_pow (Nat.ne_of_gt hn)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact pow_nonneg hz.1.le _

private theorem empty_of_neg (hf : Law f) (ha : a < 0) : sublevel f a = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  exact fun _ hx => ha.not_ge ((hf.potential_nonneg hx.1).trans hx.2)

private def radialVolume (f : Density n) (θ : Direction n) (s : ℝ) :=
  if 0 ≤ s then radius f θ s ^ n / n else 0

private theorem radialVolume_nonneg (θ : Direction n) (hf : Law f) (s : ℝ) :
    0 ≤ radialVolume f θ s := by
  unfold radialVolume
  split
  · next h => exact div_nonneg (pow_nonneg (radius_mem θ hf h).1 _) (Nat.cast_nonneg _)
  · exact le_rfl

private theorem radial_sublevel (θ : Direction n) (hn : 1 ≤ n) (hf : Law f) (s : ℝ) :
    Measure.volumeIoiPow (n - 1) {z : Ioi (0:ℝ) | z.val • θ.val ∈ sublevel f s} =
      ENNReal.ofReal (radialVolume f θ s) := by
  by_cases hs : 0 ≤ s
  · have he (z : Ioi (0:ℝ)) := ray_mem_iff θ hf hs (show 0 ≤ z.val from z.property.out.le)
    simp_rw [he, radialVolume, ite_eq_left hs]
    exact radial_mass hn (radius_mem θ hf hs).1
  · simp [empty_of_neg hf (not_le.mp hs), radialVolume, hs]

private theorem radial_shell (θ : Direction n) (hn : 1 ≤ n) (hf : Law f) (hab : a < b) :
    Measure.volumeIoiPow (n - 1)
        {z : Ioi (0:ℝ) | z.val • θ.val ∈ sublevel f b \ sublevel f a} =
      ENNReal.ofReal (radialVolume f θ b - radialVolume f θ a) := by
  let S := fun s => {z : Ioi (0:ℝ) | z.val • θ.val ∈ sublevel f s}
  have hmeas : MeasurableSet (S a) :=
    (sublevel_closed hf a).measurableSet.preimage (measurable_subtypeVal.smul measurable_const)
  have hs : S a ⊆ S b := fun _ hz => sublevel_mono f hab.le hz
  have hfin : Measure.volumeIoiPow (n-1) (S a) ≠ ⊤ :=
    (radial_sublevel θ hn hf a).trans_ne ENNReal.ofReal_ne_top
  change Measure.volumeIoiPow (n-1) (S b \ S a) = _
  rw [measure_sdiff hs hmeas.nullMeasurableSet hfin, ENNReal.ofReal_sub _
    (radialVolume_nonneg θ hf a)]
  exact congrArg₂ (· - ·) (radial_sublevel θ hn hf b) (radial_sublevel θ hn hf a)

private theorem radial_cmp (θ : Direction n) (hf : Law f) (hab : a < b)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    r^n * (radialVolume f θ b - radialVolume f θ a) ≤
      radialVolume f θ (r*b) - radialVolume f θ (r*a) := by
  unfold radialVolume
  by_cases hb : 0 ≤ b
  · rw [ite_eq_left hb, ite_eq_left (mul_nonneg hr.le hb)]
    by_cases ha : 0 ≤ a
    · rw [ite_eq_left ha, ite_eq_left (mul_nonneg hr.le ha), ← sub_div, ← sub_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (scaled_shell_le θ hf ha hab hr hr1) (Nat.cast_nonneg _)
    · rw [ite_eq_right ha, ite_eq_right (mul_neg_of_pos_of_neg hr (not_le.mp ha)).not_ge,
        sub_zero, sub_zero, ← mul_div_assoc, ← mul_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hr.le (radius_mem θ hf hb).1)
          (scaled_radius_le θ hf hb hr hr1) _) (Nat.cast_nonneg _)
  · have ha := hab.trans (not_le.mp hb)
    simp [ha.not_ge, hb, (mul_neg_of_pos_of_neg hr ha).not_ge,
      (mul_neg_of_pos_of_neg hr (not_le.mp hb)).not_ge]

/-- Shell comparison for all real endpoints, including shells containing a flat core. -/
theorem shell_volume_le (hn : 1 ≤ n) (hf : Law f) (hab : a < b)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (r^n) * volume (sublevel f b \ sublevel f a) ≤
      volume (sublevel f (r*b) \ sublevel f (r*a)) := by
  have hs (x y : ℝ) : MeasurableSet (sublevel f x \ sublevel f y) :=
    (sublevel_closed hf x).measurableSet.diff (sublevel_closed hf y).measurableSet
  rw [polar hn (hs b a), polar hn (hs (r*b) (r*a)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro θ
  dsimp only
  rw [radial_shell θ hn hf hab, radial_shell θ hn hf (mul_lt_mul_of_pos_left hab hr),
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  exact ENNReal.ofReal_le_ofReal (radial_cmp θ hf hab hr hr1)

end SharpSlicing.SmallGain

end
