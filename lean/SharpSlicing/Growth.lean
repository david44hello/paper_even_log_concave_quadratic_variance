-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Moments

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Law

variable {n : ℕ} {f : Density n}

/-- The unit sublevel controls the radial growth of the potential on its domain. -/
theorem norm_control (hf : Law f) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, 0 < f x → ‖x‖ ≤ R*(1+potential f x) := by
  obtain ⟨C,hC⟩ := (hf.sublevel_body zero_lt_one).compact.isBounded.exists_norm_le
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx
  have hu := hf.potential_nonneg hx
  have hpos : 0 < 1 + potential f x := by linarith
  have hr : (1 + potential f x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨hx',hV⟩ := potential_dilation hf hf.pos_zero _ (inv_pos.mpr hpos) hr x hx
  have hle : (1 + potential f x)⁻¹ * potential f x ≤ 1 := by
    rw [← div_eq_inv_mul,div_le_iff₀ hpos]
    linarith
  have hn := (hC _ ⟨hx',hV.trans hle⟩).trans (le_max_right 1 C)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hpos).le, ← div_eq_inv_mul,
    div_le_iff₀ hpos] at hn
  exact hn

theorem int_potential_plus_one (hf : Law f) (k : ℕ) :
    Integrable (fun x => (1 + potential f x)^k * f x) := by
  have hm : Measurable (potential f) := measurable_const.sub hf.upper.measurable.log
  refine ((hf.int.add (hf.int_potential_pow k)).const_mul (2^k : ℝ)).mono'
    ((((measurable_const.add hm).pow_const k).mul hf.upper.measurable).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply]
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · have hu := hf.potential_nonneg hx
    rw [Real.norm_of_nonneg (by positivity), ← one_add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hx.le
    rcases le_total (potential f x) 1 with h | h
    · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + potential f x ≤ 2) k).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hu k]))
    · calc
        (1 + potential f x)^k ≤ (2 * potential f x)^k :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by rw [mul_pow]; gcongr; linarith

theorem int_polynomial (hf : Law f) {Y : Vec n → ℝ} (hy : Measurable Y)
    (C : ℝ) (k : ℕ) (h : ∀ x, 0 < f x → |Y x| ≤ C*(1 + potential f x)^k) :
    Integrable (fun x => Y x * f x) := by
  refine ((hf.int_potential_plus_one k).const_mul C).mono'
    (hy.mul hf.upper.measurable).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos hx, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h x hx) hx.le

theorem int_coord_pair (hf : Law f) (i j : Fin n) :
    Integrable (fun x => x i * x j * f x) := by
  obtain ⟨R,_,hR⟩ := hf.norm_control
  refine hf.int_polynomial (Y := fun x => x i * x j) (by fun_prop) (R^2) 2 ?_
  intro x hx
  rw [abs_mul, ← mul_pow, sq]
  exact mul_le_mul ((norm_le_pi_norm x i).trans (hR x hx))
    ((norm_le_pi_norm x j).trans (hR x hx)) (abs_nonneg _) ((norm_nonneg _).trans (hR x hx))

theorem int_coord_pair_centered (hf : Law f) (i j : Fin n) (k : ℕ) :
    Integrable (fun x => |x i * x j| * |centered f x| ^ k * f x) := by
  obtain ⟨R,hR0,hR⟩ := hf.norm_control
  have hm := hf.mean_nonneg
  have hC : Measurable (centered f) := hf.upper.measurable.log.neg.sub measurable_const
  refine hf.int_polynomial (Y := fun x => |x i * x j| * |centered f x| ^ k)
    (by fun_prop) (R^2 * (1 + meanV f)^k) (2+k) ?_
  intro x hx
  have hu := hf.potential_nonneg hx
  have hc : |centered f x| ≤ (1+meanV f)*(1+potential f x) := by
    rw [hf.centered_eq, abs_le]
    constructor <;> nlinarith
  have hi : |x i| ≤ R*(1+potential f x) := (norm_le_pi_norm x i).trans (hR x hx)
  have hj : |x j| ≤ R*(1+potential f x) := (norm_le_pi_norm x j).trans (hR x hx)
  rw [abs_of_nonneg (by positivity : 0 ≤ |x i * x j| * |centered f x| ^ k), abs_mul]
  calc
    _ ≤ R*(1+potential f x) * (R*(1+potential f x)) * ((1+meanV f)*(1+potential f x))^k := by
      gcongr
    _ = _ := by rw [mul_pow, pow_add]; ring

end Law

end SharpSlicing

end
