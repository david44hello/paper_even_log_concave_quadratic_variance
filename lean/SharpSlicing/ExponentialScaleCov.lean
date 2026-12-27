-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ExponentialScaleLaw

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing.ExponentialScale

open ObservationEnd
variable {n : ℕ}

private def layer (x : Vec n) : ℝ → ℝ :=
  (Ici ‖x‖).indicator (fun r => Real.exp (-r) / Z n)

private theorem layer_nonneg (x : Vec n) (r : ℝ) : 0 ≤ layer x r :=
  indicator_nonneg (fun _ _ => (div_pos (Real.exp_pos _) (Z_pos n)).le) r

private theorem layer_integrable (x : Vec n) : Integrable (layer x) := by
  rw [layer, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_neg_Ioi _).div_const _

private theorem integral_layer (x : Vec n) : (∫ r, layer x r) = density n x := by
  rw [layer, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_div, integral_exp_neg_Ioi, density]

/-- The density is a mixture of constant densities on cubes of half-width r. -/
theorem avg_boxes {g : Vec n → ℝ} (hm : Measurable g)
    (hi : Integrable (fun x => g x * density n x)) :
    avg (density n) g =
      ∫ r in Ici (0 : ℝ), ∫ x : Vec n,
        g x * (box n r).indicator (fun _ => Real.exp (-r) / Z n) x := by
  let F (x : Vec n) (r : ℝ) := g x * layer x r
  have hmeas : Measurable (Function.uncurry F) := by
    have hl : Measurable (fun z : Vec n × ℝ => layer z.1 z.2) := by
      exact (measurable_snd.neg.exp.div_const (Z n)).indicator
        (measurableSet_le measurable_fst.norm measurable_snd)
    exact (hm.comp measurable_fst).mul hl
  have hprod : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact ae_of_all _ fun x => (layer_integrable x).const_mul (g x)
    · refine hi.norm.congr (ae_of_all _ fun x => ?_)
      simp only [Function.uncurry, F, norm_mul, Real.norm_of_nonneg (layer_nonneg _ _),
        integral_const_mul, integral_layer, Real.norm_of_nonneg (density_pos _).le]
  calc
    avg (density n) g = ∫ x, ∫ r, F x r := by
      simp only [F, integral_const_mul, integral_layer, avg]
    _ = ∫ r, ∫ x, F x r := integral_integral_swap hprod
    _ = ∫ r in Ici (0 : ℝ), ∫ x, F x r := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro r hr
      have hn (x : Vec n) : r ∉ Ici ‖x‖ := fun h => hr ((norm_nonneg x).trans h)
      simp only [F, layer, indicator_of_notMem (hn _), mul_zero, integral_zero]
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ici fun r hr => ?_
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have h : r ∈ Ici ‖x‖ ↔ x ∈ box n r := pi_norm_le_iff_of_nonneg (mem_Ici.mp hr)
      by_cases hx : x ∈ box n r
      · simp only [F, layer, indicator_of_mem hx, indicator_of_mem (h.mpr hx)]
      · simp only [F, layer, indicator_of_notMem hx, indicator_of_notMem (mt h.mp hx)]

private theorem box_integral (i j : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x : Vec n, x i * x j * (box n r).indicator (fun _ => Real.exp (-r) / Z n) x) =
      (if i = j then ((n : ℝ) + 1) * (n + 2) / 3 else 0) * gammaDensity (n+2) r := by
  rw [box_second, max_eq_left hr, gamma_eq _ hr]
  split_ifs
  · rw [Z, mul_pow, pow_add, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · simp

theorem cov_eq (n : ℕ) :
    cov (density n) = (((n : ℝ) + 1) * (n + 2) / 3) • (1 : Mat n) := by
  ext i j
  rw [cov, Matrix.of_apply, avg_boxes (by fun_prop) ((law n).int_coord_pair i j)]
  have h : (∫ r in Ici (0 : ℝ), gammaDensity (n+2) r) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, gamma_mass]
    exact fun r hr => gamma_zero _ (lt_of_not_ge hr)
  refine (setIntegral_congr_fun measurableSet_Ici (fun r hr => box_integral i j hr)).trans ?_
  rw [integral_const_mul, h, mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

end SharpSlicing.ExponentialScale

end
