-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology Matrix

namespace SharpSlicing

/-- Padding a set `K ⊆ ℝ^n` by the unit cube `[-1, 1]^k` in the last `k` coordinates. -/
def padded {n : ℕ} (K : Set (Vec n)) (k : ℕ) : Set (Vec (n + k)) :=
  {z : Vec (n + k) | (fun i : Fin n => z (Fin.castAdd k i)) ∈ K ∧
    (fun i : Fin k => z (Fin.natAdd n i)) ∈ cube k}

/-- Padding a set `B ⊆ ℝ^m` by a single centered unit interval `[-1, 1]` in the last coordinate. -/
def paddedOne {m : ℕ} (B : Set (Vec m)) : Set (Vec (m + 1)) :=
  {z : Vec (m + 1) | (fun i : Fin m => z i.castSucc) ∈ B ∧ z (Fin.last m) ∈ Icc (-1 : ℝ) 1}

/-! ### Volume, entropy, and positive-definite covariance of uniform laws on bodies -/

theorem padded_body_measurableSet {n : ℕ} {K : Set (Vec n)} (hK : Body K) :
    MeasurableSet K :=
  hK.compact.isClosed.measurableSet

theorem padded_body_volume_pos {n : ℕ} {K : Set (Vec n)} (hK : Body K) :
    0 < volume.real K := by
  have hpos : 0 < volume (interior K) := isOpen_interior.measure_pos volume hK.full
  have hle : volume (interior K) ≤ volume K := measure_mono interior_subset
  have hlt : volume K < ⊤ := hK.compact.measure_lt_top
  exact ENNReal.toReal_pos (hpos.trans_le hle).ne' hlt.ne

theorem padded_integral_uniform {n : ℕ} {K : Set (Vec n)} (hK : Body K) :
    (∫ x, uniform K x) = 1 := by
  unfold uniform
  rw [integral_indicator_const _ (padded_body_measurableSet hK), smul_eq_mul,
    mul_inv_cancel₀ (padded_body_volume_pos hK).ne']

theorem padded_entropy_uniform {n : ℕ} {K : Set (Vec n)} (hK : Body K) :
    entropy (uniform K) = Real.log (volume.real K) := by
  have hind : (fun x => uniform K x * Real.log (uniform K x)) =
      K.indicator (fun _ => (volume.real K)⁻¹ * Real.log ((volume.real K)⁻¹)) := by
    ext x
    by_cases hx : x ∈ K <;> simp [uniform, hx]
  unfold entropy
  rw [hind, integral_indicator_const _ (padded_body_measurableSet hK), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (padded_body_volume_pos hK).ne', one_mul,
    Real.log_inv, neg_neg]

theorem padded_cov_uniform_posDef {n : ℕ} {K : Set (Vec n)} (hK : Body K) :
    (cov (uniform K)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, cov, Matrix.of_apply, avg]
    congr 1 with x
    ring
  · intro v hv
    have hK_meas : MeasurableSet K := padded_body_measurableSet hK
    have hK_vol : 0 < volume.real K := padded_body_volume_pos hK
    have hint_ij : ∀ i j : Fin n,
        Integrable (fun x : Vec n => (v i * x i) * (v j * x j) * uniform K x) volume := by
      intro i j
      have heq : (fun x : Vec n => (v i * x i) * (v j * x j) * uniform K x) =
          K.indicator (fun x : Vec n => (v i * x i) * (v j * x j) * (volume.real K)⁻¹) := by
        ext x
        by_cases hx : x ∈ K <;> simp [uniform, hx]
      rw [heq]
      have hcont : Continuous (fun x : Vec n => (v i * x i) * (v j * x j) * (volume.real K)⁻¹) := by
        fun_prop
      exact (hcont.continuousOn.integrableOn_compact hK.compact).integrable_indicator hK_meas
    have hquad : star v ⬝ᵥ (cov (uniform K) *ᵥ v) =
        ∫ x in K, (∑ i : Fin n, v i * x i) ^ 2 * (volume.real K)⁻¹ := by
      have h1 : star v ⬝ᵥ (cov (uniform K) *ᵥ v) =
          ∑ i : Fin n, ∑ j : Fin n,
            ∫ x : Vec n, (v i * x i) * (v j * x j) * uniform K x := by
        simp only [dotProduct, Pi.star_apply, star_trivial, Matrix.mulVec, cov, Matrix.of_apply,
          avg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← integral_mul_const, ← integral_const_mul]
        congr 1 with x
        ring
      rw [h1]
      have h2 : (∑ i : Fin n, ∑ j : Fin n,
            ∫ x : Vec n, (v i * x i) * (v j * x j) * uniform K x) =
          ∫ x : Vec n, ∑ i : Fin n, ∑ j : Fin n,
            (v i * x i) * (v j * x j) * uniform K x := by
        symm
        rw [integral_finsetSum Finset.univ
          (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hint_ij i j))]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact integral_finsetSum Finset.univ (fun j _ => hint_ij i j)
      rw [h2]
      have h3 : (fun x : Vec n => ∑ i : Fin n, ∑ j : Fin n,
            (v i * x i) * (v j * x j) * uniform K x) =
          K.indicator (fun x : Vec n => (∑ i : Fin n, v i * x i) ^ 2 * (volume.real K)⁻¹) := by
        ext x
        have hsq : (∑ i : Fin n, ∑ j : Fin n, (v i * x i) * (v j * x j) * uniform K x) =
            (∑ i : Fin n, v i * x i) ^ 2 * uniform K x := by
          rw [sq, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hsq]
        by_cases hx : x ∈ K <;> simp [uniform, hx]
      rw [h3, integral_indicator hK_meas]
    rw [hquad]
    obtain ⟨c, hc⟩ := hK.full
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, v i ≠ 0 := Function.ne_iff.mp hv
    have hex : ∃ x₀ ∈ interior K, (∑ i : Fin n, v i * x₀ i) ≠ 0 := by
      by_cases hcv : (∑ i : Fin n, v i * c i) = 0
      · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
        let x₀ : Vec n := c + (r / 2) • Pi.single i₀ (1 : ℝ)
        have hx₀_mem : x₀ ∈ interior K := by
          have hr2 : 0 ≤ r / 2 := by positivity
          apply hr_ball
          simp only [x₀, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hr2, Pi.norm_single, norm_one, mul_one]
          linarith
        have hx₀_ne : (∑ i : Fin n, v i * x₀ i) ≠ 0 := by
          have hsum : (∑ i : Fin n, v i * x₀ i) =
              (∑ i : Fin n, v i * c i) +
                ∑ i : Fin n, v i * ((r / 2) * (Pi.single i₀ (1 : ℝ) : Vec n) i) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [x₀, mul_add]
          rw [hsum, hcv, zero_add,
            Finset.sum_eq_single i₀
              (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
              (fun h => absurd (Finset.mem_univ i₀) h)]
          simp only [Pi.single_eq_same, mul_one]
          exact mul_ne_zero hi₀ (by positivity)
        exact ⟨x₀, hx₀_mem, hx₀_ne⟩
      · exact ⟨c, hc, hcv⟩
    obtain ⟨x₀, hx₀_int, hx₀_ne⟩ := hex
    let g : Vec n → ℝ := fun x => (∑ i : Fin n, v i * x i) ^ 2 * (volume.real K)⁻¹
    have hg_cont : Continuous g := by fun_prop
    have hg_nonneg : ∀ x, 0 ≤ g x :=
      fun x => mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hK_vol.le)
    have hg_pos : 0 < g x₀ :=
      mul_pos (sq_pos_of_ne_zero hx₀_ne) (inv_pos.mpr hK_vol)
    let U : Set (Vec n) := interior K ∩ {x | g x₀ / 2 < g x}
    have hU_open : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const hg_cont)
    have hx₀U : x₀ ∈ U := ⟨hx₀_int, by change g x₀ / 2 < g x₀; linarith⟩
    have hUK : U ⊆ K := inter_subset_left.trans interior_subset
    have hU_vol : 0 < volume.real U := by
      have hpos : 0 < volume U := hU_open.measure_pos volume ⟨x₀, hx₀U⟩
      have hlt : volume U < ⊤ := (measure_mono hUK).trans_lt hK.compact.measure_lt_top
      exact ENNReal.toReal_pos hpos.ne' hlt.ne
    have hg_intK : IntegrableOn g K volume := hg_cont.continuousOn.integrableOn_compact hK.compact
    have hg_intU : IntegrableOn g U volume := hg_intK.mono_set hUK
    have hc_intU : IntegrableOn (fun _ : Vec n => g x₀ / 2) U volume :=
      (continuousOn_const.integrableOn_compact hK.compact).mono_set hUK
    have hle1 : (∫ _ in U, g x₀ / 2) ≤ ∫ x in U, g x :=
      setIntegral_mono_on hc_intU hg_intU hU_open.measurableSet (fun _ hx => hx.2.le)
    have hle2 : (∫ x in U, g x) ≤ ∫ x in K, g x :=
      setIntegral_mono_set hg_intK (Eventually.of_forall hg_nonneg) (Eventually.of_forall hUK)
    have hpos0 : 0 < ∫ _ in U, g x₀ / 2 := by
      rw [setIntegral_const, smul_eq_mul]
      positivity
    linarith

theorem padded_cov_uniform_det_pos {n : ℕ} {K : Set (Vec n)} (hK : Body K) :
    0 < (cov (uniform K)).det :=
  (padded_cov_uniform_posDef hK).det_pos

/-! ### Single-interval padding -/

private def snocCLE (m : ℕ) : Vec (m + 1) ≃L[ℝ] ℝ × Vec m where
  toFun z := (z (Fin.last m), fun i => z i.castSucc)
  invFun p := Fin.snoc p.2 p.1
  left_inv z := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext <;> simp
  map_add' x y := by
    ext <;> simp
  map_smul' c x := by
    ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]
      exact continuous_fst
    · intro j
      simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp continuous_snd

theorem paddedOne_body {m : ℕ} {B : Set (Vec m)} (hB : Body B) :
    Body (paddedOne B) where
  compact := by
    have hEq : paddedOne B = (snocCLE m).symm '' (Icc (-1 : ℝ) 1 ×ˢ B) := by
      ext z
      have hz : z ∈ paddedOne B ↔ snocCLE m z ∈ Icc (-1 : ℝ) 1 ×ˢ B := and_comm
      rw [hz]
      exact ⟨fun h => ⟨snocCLE m z, h, (snocCLE m).symm_apply_apply z⟩,
        by rintro ⟨p, hp, rfl⟩; simpa using hp⟩
    rw [hEq]
    exact (isCompact_Icc.prod hB.compact).image (snocCLE m).symm.continuous
  convex := by
    have hEq : paddedOne B = (snocCLE m).toLinearMap ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ B) := by
      ext z
      simp [paddedOne, snocCLE, and_comm]
    rw [hEq]
    exact ((convex_Icc (-1 : ℝ) 1).prod hB.convex).linear_preimage (snocCLE m).toLinearMap
  symm := by
    intro z
    simp only [paddedOne, mem_ofPred_eq, Pi.neg_apply, mem_Icc]
    have hb : (fun i : Fin m => -z i.castSucc) = -(fun i : Fin m => z i.castSucc) := rfl
    rw [hb, ← hB.symm]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  full := by
    have hEq : paddedOne B = (snocCLE m).toHomeomorph ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ B) := by
      ext z
      simp [paddedOne, snocCLE, and_comm]
    rw [hEq, ← Homeomorph.preimage_interior, interior_prod_eq, interior_Icc]
    obtain ⟨x₀, hx₀⟩ := hB.full
    refine ⟨(snocCLE m).symm (0, x₀), ?_⟩
    change snocCLE m ((snocCLE m).symm (0, x₀)) ∈ Ioo (-1 : ℝ) 1 ×ˢ interior B
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨by norm_num, hx₀⟩

private def unitIntervalDensity : ℝ → ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹)

private lemma volume_real_Icc_neg_one_one :
    volume.real (Icc (-1 : ℝ) 1) = 2 := by
  rw [Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

private lemma integral_unitIntervalDensity :
    (∫ y : ℝ, unitIntervalDensity y) = 1 := by
  unfold unitIntervalDensity
  rw [integral_indicator_const _ measurableSet_Icc, volume_real_Icc_neg_one_one, smul_eq_mul]
  norm_num

private lemma integral_id_mul_unitIntervalDensity :
    (∫ y : ℝ, y * unitIntervalDensity y) = 0 := by
  have hind : (fun y : ℝ => y * unitIntervalDensity y) =
      (Icc (-1 : ℝ) 1).indicator (fun y => y * (2 : ℝ)⁻¹) := by
    ext y
    by_cases hy : y ∈ Icc (-1 : ℝ) 1 <;> simp [unitIntervalDensity, hy]
  have hpow : (∫ y in (-1 : ℝ)..1, y) = 0 := by
    have h1 : (∫ y in (-1 : ℝ)..1, y) = ∫ y in (-1 : ℝ)..1, y ^ (1 : ℕ) := by
      simp
    rw [h1, integral_pow]
    norm_num
  rw [hind, integral_indicator measurableSet_Icc, integral_mul_const,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hpow, zero_mul]

private lemma integral_sq_mul_unitIntervalDensity :
    (∫ y : ℝ, y ^ 2 * unitIntervalDensity y) = 1 / 3 := by
  have hind : (fun y : ℝ => y ^ 2 * unitIntervalDensity y) =
      (Icc (-1 : ℝ) 1).indicator (fun y => y ^ 2 * (2 : ℝ)⁻¹) := by
    ext y
    by_cases hy : y ∈ Icc (-1 : ℝ) 1 <;> simp [unitIntervalDensity, hy]
  rw [hind, integral_indicator measurableSet_Icc, integral_mul_const,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  norm_num

theorem paddedOne_volume_real {m : ℕ} (B : Set (Vec m)) :
    volume.real (paddedOne B) = 2 * volume.real B := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have hpre : paddedOne B = e ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ B) := by
    ext z
    have hinit : (fun i : Fin m => z i.castSucc) = Fin.init z := rfl
    simp [paddedOne, hinit, e, MeasurableEquiv.piFinSuccAbove_apply, and_comm]
  have hvol : volume (paddedOne B) = (volume.prod volume) (Icc (-1 : ℝ) 1 ×ˢ B) := by
    rw [hpre]
    exact he.measure_preimage_emb e.measurableEmbedding _
  calc
    volume.real (paddedOne B) = (volume.prod volume).real (Icc (-1 : ℝ) 1 ×ˢ B) := by
      simp [Measure.real, hvol]
    _ = volume.real (Icc (-1 : ℝ) 1) * volume.real B := measureReal_prod_prod _ _
    _ = 2 * volume.real B := by rw [volume_real_Icc_neg_one_one]

private lemma paddedOne_avg_prod {m : ℕ} (B : Set (Vec m))
    (G : Vec (m + 1) → ℝ) (φ : ℝ → ℝ) (ψ : Vec m → ℝ)
    (hG : ∀ p : ℝ × Vec m, G (Fin.snoc p.2 p.1) = φ p.1 * ψ p.2) :
    avg (uniform (paddedOne B)) G = (∫ y, φ y * unitIntervalDensity y) * avg (uniform B) ψ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have he_symm : ∀ p : ℝ × Vec m, e.symm p = Fin.snoc p.2 p.1 := by
    intro p
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hunif : ∀ p : ℝ × Vec m,
      uniform (paddedOne B) (Fin.snoc p.2 p.1) = unitIntervalDensity p.1 * uniform B p.2 := by
    intro p
    have hmem : Fin.snoc p.2 p.1 ∈ paddedOne B ↔ p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2 ∈ B := by
      simp [paddedOne, and_comm]
    by_cases hp1 : p.1 ∈ Icc (-1 : ℝ) 1 <;> by_cases hp2 : p.2 ∈ B
    · have hm : Fin.snoc p.2 p.1 ∈ paddedOne B := hmem.mpr ⟨hp1, hp2⟩
      simp only [uniform, unitIntervalDensity, indicator_of_mem, hm, hp1, hp2,
        paddedOne_volume_real, mul_inv_rev]
      ring
    · have hm : Fin.snoc p.2 p.1 ∉ paddedOne B := fun h => hp2 (hmem.mp h).2
      simp [uniform, unitIntervalDensity, hm, hp1, hp2]
    · have hm : Fin.snoc p.2 p.1 ∉ paddedOne B := fun h => hp1 (hmem.mp h).1
      simp [uniform, unitIntervalDensity, hm, hp1, hp2]
    · have hm : Fin.snoc p.2 p.1 ∉ paddedOne B := fun h => hp1 (hmem.mp h).1
      simp [uniform, unitIntervalDensity, hm, hp1, hp2]
  calc
    avg (uniform (paddedOne B)) G
      = ∫ z, G z * uniform (paddedOne B) z := rfl
    _ = ∫ p, G (e.symm p) * uniform (paddedOne B) (e.symm p) ∂(volume.prod volume) := by
        rw [← he.symm.integral_comp']
    _ = ∫ p, (φ p.1 * unitIntervalDensity p.1) * (ψ p.2 * uniform B p.2) ∂(volume.prod volume) := by
        congr 1 with p
        rw [he_symm p, hG p, hunif p]
        ring
    _ = (∫ y, φ y * unitIntervalDensity y) * (∫ x, ψ x * uniform B x) :=
        integral_prod_mul (fun y => φ y * unitIntervalDensity y) (fun x => ψ x * uniform B x)
    _ = (∫ y, φ y * unitIntervalDensity y) * avg (uniform B) ψ := rfl

theorem paddedOne_cov_det {m : ℕ} {B : Set (Vec m)} (hB : Body B) :
    (cov (uniform (paddedOne B))).det = (cov (uniform B)).det * (1 / 3) := by
  have hcov_cast_cast : ∀ i j : Fin m,
      cov (uniform (paddedOne B)) i.castSucc j.castSucc = cov (uniform B) i j := by
    intro i j
    simp only [cov, Matrix.of_apply]
    rw [paddedOne_avg_prod B (fun z => z i.castSucc * z j.castSucc)
      (fun _ => 1) (fun x => x i * x j) (fun p => by simp)]
    simp [integral_unitIntervalDensity]
  have hcov_last_cast : ∀ j : Fin m,
      cov (uniform (paddedOne B)) (Fin.last m) j.castSucc = 0 := by
    intro j
    simp only [cov, Matrix.of_apply]
    rw [paddedOne_avg_prod B (fun z => z (Fin.last m) * z j.castSucc)
      (fun y => y) (fun x => x j) (fun p => by simp)]
    simp [integral_id_mul_unitIntervalDensity]
  have hcov_last_last :
      cov (uniform (paddedOne B)) (Fin.last m) (Fin.last m) = 1 / 3 := by
    simp only [cov, Matrix.of_apply]
    rw [paddedOne_avg_prod B (fun z => z (Fin.last m) * z (Fin.last m))
      (fun y => y ^ 2) (fun _ => 1) (fun p => by simp [sq])]
    have hmass : avg (uniform B) (fun _ => 1) = 1 := by
      simpa [avg] using padded_integral_uniform hB
    rw [integral_sq_mul_unitIntervalDensity, hmass, mul_one]
  rw [Matrix.det_succ_row _ (Fin.last m), Fin.sum_univ_castSucc]
  have hsum : (∑ j : Fin m, (-1 : ℝ) ^ ((Fin.last m : ℕ) + (j.castSucc : ℕ)) *
      cov (uniform (paddedOne B)) (Fin.last m) j.castSucc *
      ((cov (uniform (paddedOne B))).submatrix (Fin.last m).succAbove j.castSucc.succAbove).det) =
      0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hcov_last_cast j]
    ring
  have hsub :
      (cov (uniform (paddedOne B))).submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
        cov (uniform B) := by
    ext i j
    simp [Fin.succAbove_last, hcov_cast_cast]
  have hsign : (-1 : ℝ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
    rw [Fin.val_last, pow_add, ← mul_pow]
    norm_num
  rw [hsum, zero_add, hsub, hcov_last_last, hsign]
  ring

theorem paddedOne_phi {m : ℕ} {B : Set (Vec m)} (hB : Body B) :
    phi (uniform (paddedOne B)) = phi (uniform B) := by
  have hB1 : Body (paddedOne B) := paddedOne_body hB
  have hvolB : 0 < volume.real B := padded_body_volume_pos hB
  have hdetB : 0 < (cov (uniform B)).det := padded_cov_uniform_det_pos hB
  unfold phi
  rw [paddedOne_cov_det hB,
    Real.log_mul hdetB.ne' (by norm_num : (1 / 3 : ℝ) ≠ 0),
    padded_entropy_uniform hB1, padded_entropy_uniform hB,
    paddedOne_volume_real,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hvolB.ne']
  have hlog12 : Real.log (12 : ℝ) = Real.log 3 + 2 * Real.log 2 := by
    have h12 : (12 : ℝ) = 3 * (2 * 2) := by norm_num
    rw [h12, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hlog13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
    rw [one_div, Real.log_inv]
  push_cast
  rw [hlog12, hlog13]
  ring

theorem paddedOne_gap {m : ℕ} {B : Set (Vec m)} (hB : Body B) :
    gap (uniform (paddedOne B)) = gap (uniform B) := by
  simp [gap, paddedOne_phi hB]

/-! ### Multi-coordinate padding by induction -/

theorem padded_zero {n : ℕ} (K : Set (Vec n)) :
    padded K 0 = K := by
  ext z
  simp only [padded, cube, mem_ofPred_eq, mem_Icc, Pi.le_def]
  have hz : (fun i : Fin n => z (Fin.castAdd 0 i)) = z := by
    ext i
    exact congrArg z (Fin.ext rfl)
  rw [hz]
  exact ⟨fun h => h.1, fun h => ⟨h, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

theorem padded_succ {n k : ℕ} (K : Set (Vec n)) :
    padded K (k + 1) = paddedOne (padded K k) := by
  ext z
  change ((fun i : Fin n => z (Fin.castAdd (k + 1) i)) ∈ K ∧
      (fun i : Fin (k + 1) => z (Fin.natAdd n i)) ∈ cube (k + 1)) ↔
    (((fun i : Fin n => z (Fin.castAdd k i).castSucc) ∈ K ∧
      (fun i : Fin k => z (Fin.natAdd n i).castSucc) ∈ cube k) ∧
      z (Fin.last (n + k)) ∈ Icc (-1 : ℝ) 1)
  simp only [cube, mem_Icc, Pi.le_def]
  have h1 : (fun i : Fin n => z (Fin.castAdd (k + 1) i)) =
      (fun i : Fin n => z (Fin.castAdd k i).castSucc) := by
    ext i
    exact congrArg z (Fin.ext rfl)
  have h2 : ((∀ j : Fin (k + 1), -1 ≤ z (Fin.natAdd n j)) ∧
      (∀ j : Fin (k + 1), z (Fin.natAdd n j) ≤ 1)) ↔
      (((∀ j : Fin k, -1 ≤ z (Fin.natAdd n j).castSucc) ∧
        (∀ j : Fin k, z (Fin.natAdd n j).castSucc ≤ 1)) ∧
       (-1 ≤ z (Fin.last (n + k)) ∧ z (Fin.last (n + k)) ≤ 1)) := by
    rw [Fin.forall_fin_succ', Fin.forall_fin_succ']
    have hcast : ∀ j : Fin k, Fin.natAdd n j.castSucc = (Fin.natAdd n j).castSucc :=
      fun _ => Fin.ext rfl
    have hlast : Fin.natAdd n (Fin.last k) = Fin.last (n + k) :=
      Fin.ext rfl
    simp only [hcast, hlast]
    tauto
  rw [h1, h2]
  tauto

theorem padded_body {n k : ℕ} {K : Set (Vec n)} (hK : Body K) :
    Body (padded K k) := by
  induction k with
  | zero => simpa [padded_zero] using hK
  | succ k ih =>
    rw [padded_succ]
    exact paddedOne_body ih

theorem padded_volume_real {n k : ℕ} (K : Set (Vec n)) :
    volume.real (padded K k) = 2 ^ k * volume.real K := by
  induction k with
  | zero => simp [padded_zero]
  | succ k ih =>
    rw [padded_succ, paddedOne_volume_real, ih]
    ring

theorem padded_cov_det {n k : ℕ} {K : Set (Vec n)} (hK : Body K) :
    (cov (uniform (padded K k))).det = (cov (uniform K)).det * (1 / 3 : ℝ) ^ k := by
  induction k with
  | zero => simp [padded_zero]
  | succ k ih =>
    rw [padded_succ, paddedOne_cov_det (padded_body hK), ih]
    ring

theorem padded_phi {n k : ℕ} {K : Set (Vec n)} (hK : Body K) :
    phi (uniform (padded K k)) = phi (uniform K) := by
  induction k with
  | zero => simp [padded_zero]
  | succ k ih =>
    rw [padded_succ, paddedOne_phi (padded_body hK), ih]

theorem padded_gap {n k : ℕ} {K : Set (Vec n)} (hK : Body K) :
    gap (uniform (padded K k)) = gap (uniform K) := by
  simp [gap, padded_phi hK]

theorem pad_gap {n k : ℕ} {K : Set (Vec n)} (hK : Body K) :
    Body {z : Vec (n+k) | (fun i : Fin n => z (Fin.castAdd k i)) ∈ K ∧
      (fun i : Fin k => z (Fin.natAdd n i)) ∈ cube k} ∧
    gap (uniform {z : Vec (n+k) | (fun i : Fin n => z (Fin.castAdd k i)) ∈ K ∧
      (fun i : Fin k => z (Fin.natAdd n i)) ∈ cube k}) = gap (uniform K) :=
  ⟨padded_body hK, padded_gap hK⟩

end SharpSlicing

end
