-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationEndEntropy
public import SharpSlicing.Whitening

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open SharpSlicing.Observation

namespace SharpSlicing.ObservationEnd

variable {n k : ℕ} {f : Density n} {a : ℝ}

/-! We need integrability of both logarithms separately. For a lower bound
on their sum it suffices to bound the volume of an isotropic body from
above. This argument uses only second moments. -/

def volumeBound (n : ℕ) : ℝ := ((n:ℝ)+1) * (2*((n:ℝ)+1))^n

theorem isotropic_volume_le {K : Set (Vec n)} (hK : Body K) (hi : cov (uniform K) = 1) :
    volume.real K ≤ volumeBound n := by
  let b := (n:ℝ)+1
  have hb : 0 < b := by unfold b; positivity
  have hb1 : 1 ≤ b := by unfold b; simp
  let c := (volume.real K)⁻¹
  have hc : 0 < c := inv_pos.mpr hK.vol_pos
  let B := (box n b).indicator (fun _ => c)
  have hB : (∫ x, B x) = (2*b)^n * c := by
    unfold B
    rw [box_mass, max_eq_left hb.le]
  have hiB := Integrable.of_integral_ne_zero (hB.trans_ne (by positivity))
  let M (i : Fin n) (x : Vec n) := x i * x i * uniform K x
  have hM (i : Fin n) : Integrable (M i) := hK.uniform_law.int_coord_pair i i
  have heM (i : Fin n) : (∫ x, M i x) = 1 := by
    change cov (uniform K) i i = 1
    rw [hi, Matrix.one_apply_eq]
  have hpt (x : Vec n) : b * uniform K x ≤ b * B x + ∑ i, M i x := by
    have hu := hK.uniform_law.nonneg x
    have hp (i : Fin n) : 0 ≤ M i x := mul_nonneg (mul_self_nonneg _) hu
    by_cases hx : x ∈ box n b
    · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ hb.le)
        (Finset.sum_nonneg fun i _ => hp i)
      dsimp only [B]
      rw [indicator_of_mem hx]
      by_cases h : x ∈ K
      · exact le_of_eq (indicator_of_mem h _)
      · rw [uniform, indicator_of_notMem h]
        exact hc.le
    · obtain ⟨i,hix⟩ := not_forall.mp hx
      have hxi : b ≤ x i * x i := by
        have hlt : b < |x i| := lt_of_not_ge hix
        nlinarith [sq_abs (x i)]
      dsimp only [B]
      rw [indicator_of_notMem hx, mul_zero, zero_add]
      exact (mul_le_mul_of_nonneg_right hxi hu).trans
        (Finset.single_le_sum (f := fun j => M j x) (fun j _ => hp j) (Finset.mem_univ i))
  have hs : Integrable (fun x => ∑ i, M i x) :=
    integrable_finsetSum _ fun i _ => hM i
  have h := integral_mono (hK.uniform_law.int.const_mul b) ((hiB.const_mul b).add hs) hpt
  simp only [Pi.add_apply, integral_add (hiB.const_mul b) hs, integral_const_mul,
    hK.uniform_law.mass, hB, integral_finsetSum _ (fun i _ => hM i), heM, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have h' : 1 ≤ b * (2*b)^n * c := by
    rw [mul_assoc]
    unfold b at *
    linarith
  rw [show c = (volume.real K)⁻¹ by rfl, ← div_eq_mul_inv, le_div_iff₀ hK.vol_pos, one_mul] at h'
  exact h'

theorem log_det_lower {K : Set (Vec n)} (hK : Body K) :
    2 * entropy (uniform K) - 2 * Real.log (volumeBound n) ≤
      Real.log (cov (uniform K)).det := by
  obtain ⟨L,hL⟩ := exists_whitening hK.uniform_law
  have hB := Affine.body_image hK L
  rw [← Affine.uniform_image] at hL
  have hlog := Real.log_le_log hB.vol_pos (isotropic_volume_le hB hL)
  have hu := hK.uniform_law
  have he := Affine.phi_transform L hu.mass hu.int_coord_pair hu.integrable_entropy
    (padded_cov_uniform_det_pos hK).ne'
  rw [← Affine.uniform_image, phi, phi, hL, hB.entropy_uniform, Matrix.det_one,
    Real.log_one] at he
  linarith

theorem log_det_upper {M : Mat n} (hM : M.PosDef) : Real.log M.det ≤ M.trace := by
  rw [hM.isHermitian.det_eq_prod_eigenvalues, hM.isHermitian.trace_eq_sum_eigenvalues]
  change Real.log (∏ i, hM.isHermitian.eigenvalues i) ≤ ∑ i, hM.isHermitian.eigenvalues i
  rw [Real.log_prod (fun i _ => (hM.eigenvalues_pos i).ne')]
  exact Finset.sum_le_sum fun i _ => Real.log_le_self (hM.eigenvalues_pos i).le

theorem cond_joint_meas (hf : Law f) (k : ℕ) :
    Measurable (fun p : Vec n × ℝ => cond f k 1 p.2 p.1) :=
  (((gamma_meas k).comp (measurable_snd.sub
    (measurable_const.mul ((potential_meas hf).comp measurable_fst)))).mul
    (hf.upper.measurable.comp measurable_fst)).div ((density_meas hf k).comp measurable_snd)

theorem cov_entry_meas (hf : Law f) (k : ℕ) (i j : Fin n) :
    Measurable (fun a => cov (cond f k 1 a) i j) := by
  have hm : Measurable (fun p : Vec n × ℝ => p.1 i * p.1 j * cond f k 1 p.2 p.1) :=
    (Measurable.mul (by fun_prop) (by fun_prop)).mul (cond_joint_meas hf k)
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem cov_det_meas (hf : Law f) (k : ℕ) :
    Measurable (fun a => (cov (cond f k 1 a)).det) := by
  have hdet : Continuous (fun M : Fin n → Fin n → ℝ => (Matrix.of M).det) := by
    apply Continuous.matrix_det
    exact continuous_matrix (fun i j => (continuous_apply j).comp (continuous_apply i))
  have hm : Measurable (fun a i j => cov (cond f k 1 a) i j) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => cov_entry_meas hf k i j
  exact hdet.measurable.comp hm

theorem widthSecond_meas (hf : Law f) (k : ℕ) : Measurable (widthSecond f k 1) := by
  have hm : Measurable (fun p : Vec n × ℝ => residual f 1 p.2 p.1 ^ 2 * cond f k 1 p.2 p.1) :=
    ((measurable_snd.sub (measurable_const.mul
      ((potential_meas hf).comp measurable_fst))).pow_const 2).mul (cond_joint_meas hf k)
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem trace_int (hf : Law f) (hk : 1 ≤ k) :
    IntegrableOn (fun a => (cov (cond f k 1 a)).trace * observation f k 1 a) (Ioi 0) := by
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  apply integrable_finsetSum
  intro i _
  exact (transfer_horizontal hf hk (h := fun x => x i * x i) (by fun_prop)
    (hf.int_coord_pair i i)).1

theorem widthSecond_int (hf : Law f) (hk : 1 ≤ k) :
    IntegrableOn (fun a => widthSecond f k 1 a * observation f k 1 a) (Ioi 0) :=
  (transfer_residual hf hk (g := fun r => r^2) (by fun_prop) (gamma_second_int k)).1

/-- The log determinant of the horizontal block and the log second moment
of the residual are separately integrable under the observation law. -/
theorem block_log_int (hf : Law f) (hk : 1 ≤ k) :
    IntegrableOn (fun a => Real.log (cov (cond f k 1 a)).det * observation f k 1 a) (Ioi 0) ∧
    IntegrableOn (fun a => Real.log (widthSecond f k 1 a) * observation f k 1 a) (Ioi 0) := by
  let d := observation f k 1
  let H := fun a => Real.log (cov (cond f k 1 a)).det * d a
  let V := fun a => Real.log (widthSecond f k 1 a) * d a
  let T := fun a => (cov (cond f k 1 a)).trace * d a
  let W := fun a => widthSecond f k 1 a * d a
  let c := k * Real.log 3 - 2 * Real.log (volumeBound (n+k))
  let L := fun a => 2 * (entropy (uniform (fiber f k a)) * d a) + c * d a
  have ht : IntegrableOn T (Ioi 0) := trace_int hf hk
  have hw : IntegrableOn W (Ioi 0) := widthSecond_int hf hk
  have hl : IntegrableOn L (Ioi 0) :=
    ((expected_fiber_entropy hf hk).1.const_mul 2).add ((density_int hf k).integrableOn.const_mul c)
  have hm : Measurable H := (cov_det_meas hf k).log.mul (density_meas hf k)
  have vm : Measurable V := (widthSecond_meas hf k).log.mul (density_meas hf k)
  have hH (a : ℝ) (ha : 0 < a) : H a ≤ T a :=
    mul_le_mul_of_nonneg_right (log_det_upper (cond_posDef hf hk ha)) (density_nonneg hf k a)
  have hV (a : ℝ) (ha : 0 < a) : V a ≤ W a :=
    mul_le_mul_of_nonneg_right (Real.log_le_self (widthSecond_pos hf hk ha).le)
      (density_nonneg hf k a)
  have hL (a : ℝ) (ha : 0 < a) : L a ≤ H a + k * V a := by
    have h := log_det_lower (fiber_body hf hk ha)
    rw [log_cov_det hf hk ha] at h
    dsimp only [L,H,V,c,d]
    linarith only [mul_le_mul_of_nonneg_right h (density_nonneg hf k a)]
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  change IntegrableOn H (Ioi 0) ∧ IntegrableOn V (Ioi 0)
  constructor
  · refine integrable_of_le_of_le hm.aestronglyMeasurable ?_ ?_
      (hl.sub (hw.const_mul (k:ℝ))) ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      exact sub_le_iff_le_add.mpr ((hL a ha).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hV a ha) hk0.le) _))
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hH)
  · apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hk0.ne') V).mp
    refine integrable_of_le_of_le (measurable_const.mul vm).aestronglyMeasurable
      ?_ ?_ (hl.sub ht) (hw.const_mul (k:ℝ))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      change L a - T a ≤ k * V a
      linarith only [hL a ha, hH a ha]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      exact mul_le_mul_of_nonneg_left (hV a ha) hk0.le

end SharpSlicing.ObservationEnd

end
