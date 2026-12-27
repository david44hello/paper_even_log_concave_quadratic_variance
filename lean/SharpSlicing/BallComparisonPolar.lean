-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.SmallGain
public import SharpSlicing.Uniform

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.SmallGain

/-! The radial hypothesis and polar coordinates for the norm of Vec n. -/

variable {n : ℕ} {f : Density n} {L : Set (Vec n)}

abbrev angular (n : ℕ) : Measure (Direction n) := (volume : Measure (Vec n)).toSphere

def rayIntegral (F : Density n) (θ : Direction n) :=
  ∫ r in Ioi (0:ℝ), r^(n-1) * F (r • θ.val)

private theorem polar_map (hn : 1 ≤ n) :
    MeasurePreserving (fun p : Direction n × Ioi (0:ℝ) => p.2.val • p.1.val)
      ((angular n).prod (Measure.volumeIoiPow (n-1))) (volume : Measure (Vec n)) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have he := MeasurePreserving.symm (homeomorphUnitSphereProd (Vec n)).toMeasurableEquiv
    (volume : Measure (Vec n)).measurePreserving_homeomorphUnitSphereProd
  have hm := (measurePreserving_subtypeVal (measurableSet_singleton (0 : Vec n)).compl).comp he
  rw [restrict_compl_singleton] at hm
  simp only [Vec, Module.finrank_pi, Fintype.card_fin] at hm
  exact hm

private theorem ray_integral_eq (F : Density n) (θ : Direction n) :
    (∫ z : Ioi (0:ℝ), F (z.val • θ.val) ∂Measure.volumeIoiPow (n-1)) =
      rayIntegral F θ := by
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (by simp), rayIntegral,
    ← integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r^(n-1) * F (r • θ.val))]
  apply integral_congr_ae
  filter_upwards with z
  rw [smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg z.property.out.le _)]

theorem polar_formula (hn : 1 ≤ n) {F : Density n} (hF : Integrable F) :
    (∫ x, F x) = ∫ θ, rayIntegral F θ ∂angular n := by
  have hi := (polar_map hn).integrable_comp_of_integrable hF
  have he := integral_map (polar_map hn).aemeasurable
    (f := F) (by rw [(polar_map hn).map_eq]; exact hF.aestronglyMeasurable)
  rw [(polar_map hn).map_eq] at he
  refine he.trans ((integral_prod _ hi).trans ?_)
  exact integral_congr_ae (ae_of_all _ (ray_integral_eq F))

theorem rayIntegral_integrable (hn : 1 ≤ n) {F : Density n} (hF : Integrable F) :
    Integrable (rayIntegral F) (angular n) := by
  have hi := (polar_map hn).integrable_comp_of_integrable hF
  exact hi.integral_prod_left.congr (ae_of_all _ (ray_integral_eq F))

theorem ray_integrable_ae (hn : 1 ≤ n) {F : Density n} (hF : Integrable F) :
    ∀ᵐ θ ∂angular n, IntegrableOn (fun r : ℝ => r^(n-1) * F (r • θ.val)) (Ioi 0) := by
  filter_upwards [((polar_map hn).integrable_comp_of_integrable hF).prod_right_ae] with θ h
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul'
    (by fun_prop) (by simp)] at h
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg z.property.out.le _)]

end SharpSlicing.SmallGain

end
