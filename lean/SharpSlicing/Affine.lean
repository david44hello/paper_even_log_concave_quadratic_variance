-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Affine

/-! ### Linear equivalences, matrix representation, and Lebesgue scaling -/

/-- Matrix of a linear equivalence on `Vec n` in the standard basis. -/
def mat {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) : Mat n :=
  LinearMap.toMatrix' (A : Vec n →ₗ[ℝ] Vec n)

theorem det_ne_zero {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) :
    (A : Vec n →ₗ[ℝ] Vec n).det ≠ 0 :=
  A.isUnit_det'.ne_zero

theorem abs_det_pos {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) :
    0 < |(A : Vec n →ₗ[ℝ] Vec n).det| :=
  abs_pos.mpr (det_ne_zero A)

theorem abs_det_ne_zero {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) :
    |(A : Vec n →ₗ[ℝ] Vec n).det| ≠ 0 :=
  (abs_det_pos A).ne'

@[simp]
theorem mat_det {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) :
    (mat A).det = (A : Vec n →ₗ[ℝ] Vec n).det :=
  LinearMap.det_toMatrix' (A : Vec n →ₗ[ℝ] Vec n)

theorem mat_mulVec {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (x : Vec n) :
    (mat A).mulVec x = A x := by
  have h : (mat A).mulVecLin = (A : Vec n →ₗ[ℝ] Vec n) :=
    LinearMap.mulVecLin_toMatrix' (A : Vec n →ₗ[ℝ] Vec n)
  exact congrArg (fun L : Vec n →ₗ[ℝ] Vec n => L x) h

theorem mat_apply {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (x : Vec n) (i : Fin n) :
    A x i = ∑ k, mat A i k * x k := by
  rw [← mat_mulVec]
  simp [Matrix.mulVec, dotProduct]

@[simp]
theorem mat_refl (n : ℕ) : mat (LinearEquiv.refl ℝ (Vec n)) = 1 :=
  LinearMap.toMatrix'_id

theorem mat_trans {n : ℕ} (A B : Vec n ≃ₗ[ℝ] Vec n) :
    mat (A.trans B) = mat B * mat A :=
  LinearMap.toMatrix'_comp (B : Vec n →ₗ[ℝ] Vec n) (A : Vec n →ₗ[ℝ] Vec n)

theorem mat_symm_mul {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) :
    mat A.symm * mat A = 1 := by
  rw [← mat_trans, A.self_trans_symm, mat_refl]

theorem mat_mul_symm {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) :
    mat A * mat A.symm = 1 := by
  rw [← mat_trans, A.symm_trans_self, mat_refl]

theorem det_symm {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) :
    (A.symm : Vec n →ₗ[ℝ] Vec n).det = ((A : Vec n →ₗ[ℝ] Vec n).det)⁻¹ :=
  A.det_coe_symm

theorem det_trans_coe {n : ℕ} (A B : Vec n ≃ₗ[ℝ] Vec n) :
    (A.trans B : Vec n →ₗ[ℝ] Vec n).det =
      (B : Vec n →ₗ[ℝ] Vec n).det * (A : Vec n →ₗ[ℝ] Vec n).det :=
  LinearMap.det_comp (B : Vec n →ₗ[ℝ] Vec n) (A : Vec n →ₗ[ℝ] Vec n)

theorem volume_image {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (s : Set (Vec n)) :
    volume (A '' s) = ENNReal.ofReal |(A : Vec n →ₗ[ℝ] Vec n).det| * volume s := by
  simpa using Measure.addHaar_image_linearMap (volume : Measure (Vec n))
    (A : Vec n →ₗ[ℝ] Vec n) s

theorem volume_real_image {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (s : Set (Vec n)) :
    volume.real (A '' s) = |(A : Vec n →ₗ[ℝ] Vec n).det| * volume.real s := by
  simp only [Measure.real, volume_image, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

theorem map_volume {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) :
    Measure.map (A : Vec n →ₗ[ℝ] Vec n) (volume : Measure (Vec n)) =
      ENNReal.ofReal |((A : Vec n →ₗ[ℝ] Vec n).det)⁻¹| • volume :=
  Real.map_linearMap_volume_pi_eq_smul_volume_pi (det_ne_zero A)

theorem integral_comp {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (g : Vec n → ℝ) :
    (∫ x, g (A x)) = |(A : Vec n →ₗ[ℝ] Vec n).det|⁻¹ * ∫ x, g x := by
  let e : Vec n ≃ᵐ Vec n := A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : (e : Vec n → Vec n) = (A : Vec n →ₗ[ℝ] Vec n) := by ext x; simp [e]
  calc
    (∫ x, g (A x)) = ∫ x, g (e x) := by simp [e]
    _ = ∫ y, g y ∂Measure.map e volume := (integral_map_equiv e g).symm
    _ = |(A : Vec n →ₗ[ℝ] Vec n).det|⁻¹ * ∫ y, g y := by
      rw [he, Real.map_linearMap_volume_pi_eq_smul_volume_pi (det_ne_zero A),
        integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul]

theorem integral_comp_symm {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (g : Vec n → ℝ) :
    (∫ x, g (A.symm x)) = |(A : Vec n →ₗ[ℝ] Vec n).det| * ∫ x, g x := by
  rw [integral_comp A.symm g, det_symm, abs_inv, inv_inv]

theorem integral_comp_symm_div_abs_det {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (g : Vec n → ℝ) :
    (∫ x, g (A.symm x) / |(A : Vec n →ₗ[ℝ] Vec n).det|) = ∫ x, g x := by
  rw [integral_div, integral_comp_symm, mul_div_cancel_left₀ _ (abs_det_ne_zero A)]

theorem integrable_comp_iff {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (g : Vec n → ℝ) :
    Integrable (fun x => g (A x)) ↔ Integrable g := by
  let e : Vec n ≃ᵐ Vec n := A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : (e : Vec n → Vec n) = (A : Vec n →ₗ[ℝ] Vec n) := by ext x; simp [e]
  have hpos : 0 < |((A : Vec n →ₗ[ℝ] Vec n).det)⁻¹| :=
    abs_pos.mpr (inv_ne_zero (det_ne_zero A))
  have h0 : ENNReal.ofReal |((A : Vec n →ₗ[ℝ] Vec n).det)⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  calc
    Integrable (fun x => g (A x)) ↔ Integrable (g ∘ e) volume := Iff.rfl
    _ ↔ Integrable g (Measure.map e volume) := (integrable_map_equiv e g).symm
    _ ↔ Integrable g volume := by
      rw [he, Real.map_linearMap_volume_pi_eq_smul_volume_pi (det_ne_zero A)]
      exact integrable_smul_measure h0 ENNReal.ofReal_ne_top

theorem integrable_comp_symm_iff {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (g : Vec n → ℝ) :
    Integrable (fun x => g (A.symm x)) ↔ Integrable g :=
  integrable_comp_iff A.symm g

theorem integrable_of_integral_ne_zero {n : ℕ} {g : Vec n → ℝ} (h : (∫ x, g x) ≠ 0) :
    Integrable g := by
  by_contra hnot
  exact h (integral_undef hnot)

/-! ### Density pushforward under invertible linear maps -/

/-- Pushforward of a density `f` under an invertible linear map `A`,
given by `f'(x) = f (A.symm x) / |det A|`. -/
def transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (f : Density n) : Density n :=
  fun x => f (A.symm x) / |(A : Vec n →ₗ[ℝ] Vec n).det|

theorem transform_apply {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (f : Density n) (x : Vec n) :
    transform A f x = f (A.symm x) / |(A : Vec n →ₗ[ℝ] Vec n).det| := rfl

@[simp]
theorem transform_refl {n : ℕ} (f : Density n) :
    transform (LinearEquiv.refl ℝ (Vec n)) f = f := by
  ext x
  simp [transform]

theorem transform_trans {n : ℕ} (A B : Vec n ≃ₗ[ℝ] Vec n) (f : Density n) :
    transform (A.trans B) f = transform B (transform A f) := by
  ext x
  simp only [transform_apply, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    det_trans_coe, abs_mul, div_div, mul_comm |(B : Vec n →ₗ[ℝ] Vec n).det|]

@[simp]
theorem transform_symm_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (f : Density n) :
    transform A.symm (transform A f) = f := by
  rw [← transform_trans, A.self_trans_symm, transform_refl]

@[simp]
theorem transform_transform_symm {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (f : Density n) :
    transform A (transform A.symm f) = f := by
  rw [← transform_trans, A.symm_trans_self, transform_refl]

theorem integral_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (f : Density n) :
    (∫ x, transform A f x) = ∫ x, f x :=
  integral_comp_symm_div_abs_det A f

theorem integrable_transform_iff {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (f : Density n) :
    Integrable (transform A f) ↔ Integrable f := by
  change Integrable (fun x => f (A.symm x) * (|(A : Vec n →ₗ[ℝ] Vec n).det|)⁻¹) ↔ Integrable f
  rw [integrable_mul_const_iff (inv_ne_zero (abs_det_ne_zero A)).isUnit, integrable_comp_symm_iff]

theorem avg_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (f : Density n) (g : Vec n → ℝ) :
    avg (transform A f) g = avg f (fun x => g (A x)) := by
  unfold avg
  have h : (fun y => g y * transform A f y) =
      fun y => (g (A (A.symm y)) * f (A.symm y)) / |(A : Vec n →ₗ[ℝ] Vec n).det| := by
    ext y
    rw [A.apply_symm_apply, transform_apply, mul_div_assoc]
  rw [h, integral_comp_symm_div_abs_det A (fun x => g (A x) * f x)]

theorem var_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (f : Density n) (g : Vec n → ℝ) :
    var (transform A f) g = var f (fun x => g (A x)) := by
  unfold var
  rw [avg_transform, avg_transform]

theorem quad_eq_dotProduct_mulVec {n : ℕ} (M : Mat n) (y : Vec n) :
    quad M y = dotProduct y (M.mulVec y) := by
  unfold quad
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem quad_comp {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (M : Mat n) (x : Vec n) :
    quad M (A x) = quad ((mat A).transpose * M * mat A) x := by
  rw [quad_eq_dotProduct_mulVec, quad_eq_dotProduct_mulVec, ← mat_mulVec,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

theorem integrable_second_moment_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hmom : ∀ i j, Integrable (fun x => x i * x j * f x)) (i j : Fin n) :
    Integrable (fun x => x i * x j * transform A f x) := by
  have hsum : Integrable (fun y => A y i * A y j * f y) := by
    have hEq : (fun y => A y i * A y j * f y) =
        fun y => ∑ k, ∑ l, (mat A i k * mat A j l) * (y k * y l * f y) := by
      ext y
      simp_rw [mat_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hEq]
    exact integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => (hmom k l).const_mul _
  have hcomp : Integrable (fun x => (A (A.symm x) i * A (A.symm x) j * f (A.symm x)) /
      |(A : Vec n →ₗ[ℝ] Vec n).det|) :=
    ((integrable_comp_symm_iff A (fun y => A y i * A y j * f y)).mpr hsum).div_const _
  refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [A.apply_symm_apply, transform_apply, mul_div_assoc]

theorem integrable_second_moment_transform_iff {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (f : Density n) :
    (∀ i j, Integrable (fun x => x i * x j * transform A f x)) ↔
      (∀ i j, Integrable (fun x => x i * x j * f x)) := by
  refine ⟨fun h i j => ?_, fun h => integrable_second_moment_transform A h⟩
  have h' := integrable_second_moment_transform A.symm h i j
  rwa [transform_symm_transform] at h'

theorem cov_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hmom : ∀ i j, Integrable (fun x => x i * x j * f x)) :
    cov (transform A f) = mat A * cov f * (mat A).transpose := by
  ext i j
  simp only [cov, Matrix.of_apply, avg_transform, Matrix.mul_apply, Matrix.transpose_apply]
  unfold avg
  have hEq : (fun x => (A x i * A x j) * f x) =
      fun x => ∑ k, ∑ l, (mat A i k * mat A j l) * (x k * x l * f x) := by
    ext x
    simp_rw [mat_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hEq, integral_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => (hmom k l).const_mul _]
  simp_rw [integral_finsetSum _ fun l _ => (hmom _ l).const_mul _, integral_const_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem det_cov_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hmom : ∀ i j, Integrable (fun x => x i * x j * f x)) :
    (cov (transform A f)).det = ((A : Vec n →ₗ[ℝ] Vec n).det) ^ 2 * (cov f).det := by
  rw [cov_transform A hmom, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mat_det]
  ring

theorem mul_log_div {a d : ℝ} (hd : d ≠ 0) :
    (a / d) * Real.log (a / d) = (a * Real.log a - a * Real.log d) / d := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Real.log_div ha hd]
    ring

theorem integrable_mul_log_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hf : Integrable f) (hlog : Integrable (fun x => f x * Real.log (f x))) :
    Integrable (fun x => transform A f x * Real.log (transform A f x)) := by
  have hsub : Integrable (fun x => f x * Real.log (f x) -
      f x * Real.log |(A : Vec n →ₗ[ℝ] Vec n).det|) :=
    hlog.sub (hf.mul_const _)
  have hcomp : Integrable (fun y =>
      (f (A.symm y) * Real.log (f (A.symm y)) -
        f (A.symm y) * Real.log |(A : Vec n →ₗ[ℝ] Vec n).det|) /
        |(A : Vec n →ₗ[ℝ] Vec n).det|) :=
    ((integrable_comp_symm_iff A _).mpr hsub).div_const _
  refine hcomp.congr (Filter.Eventually.of_forall fun y => ?_)
  exact (mul_log_div (abs_det_ne_zero A)).symm

theorem integrable_mul_log_transform_iff {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hf : Integrable f) :
    Integrable (fun x => transform A f x * Real.log (transform A f x)) ↔
      Integrable (fun x => f x * Real.log (f x)) := by
  refine ⟨fun h => ?_, integrable_mul_log_transform A hf⟩
  have hf' : Integrable (transform A f) := (integrable_transform_iff A f).mpr hf
  have h' := integrable_mul_log_transform A.symm hf' h
  rwa [transform_symm_transform] at h'

theorem entropy_transform_of_integrable {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hf : Integrable f) (hlog : Integrable (fun x => f x * Real.log (f x))) :
    entropy (transform A f) =
      entropy f + (∫ x, f x) * Real.log |(A : Vec n →ₗ[ℝ] Vec n).det| := by
  unfold entropy
  have hEq : (fun y => transform A f y * Real.log (transform A f y)) =
      fun y => (f (A.symm y) * Real.log (f (A.symm y)) -
        f (A.symm y) * Real.log |(A : Vec n →ₗ[ℝ] Vec n).det|) /
        |(A : Vec n →ₗ[ℝ] Vec n).det| := by
    ext y
    exact mul_log_div (abs_det_ne_zero A)
  rw [hEq, integral_comp_symm_div_abs_det A
    (fun x => f x * Real.log (f x) - f x * Real.log |(A : Vec n →ₗ[ℝ] Vec n).det|),
    integral_sub hlog (hf.mul_const _), integral_mul_const]
  ring

theorem entropy_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hmass : (∫ x, f x) = 1) (hlog : Integrable (fun x => f x * Real.log (f x))) :
    entropy (transform A f) = entropy f + Real.log |(A : Vec n →ₗ[ℝ] Vec n).det| := by
  have hf : Integrable f := integrable_of_integral_ne_zero (by rw [hmass]; exact one_ne_zero)
  rw [entropy_transform_of_integrable A hf hlog, hmass, one_mul]

theorem phi_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hmass : (∫ x, f x) = 1)
    (hmom : ∀ i j, Integrable (fun x => x i * x j * f x))
    (hlog : Integrable (fun x => f x * Real.log (f x)))
    (hdet : (cov f).det ≠ 0) :
    phi (transform A f) = phi f := by
  unfold phi
  rw [det_cov_transform A hmom, entropy_transform A hmass hlog,
    Real.log_mul (pow_ne_zero 2 (det_ne_zero A)) hdet, Real.log_pow,
    ← Real.log_abs (A : Vec n →ₗ[ℝ] Vec n).det]
  ring

theorem gap_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hmass : (∫ x, f x) = 1)
    (hmom : ∀ i j, Integrable (fun x => x i * x j * f x))
    (hlog : Integrable (fun x => f x * Real.log (f x)))
    (hdet : (cov f).det ≠ 0) :
    gap (transform A f) = gap f := by
  unfold gap
  rw [phi_transform A hmass hmom hlog hdet]

/-! ### Invariance of laws, perturbations, and potentials (Section 5 support) -/

theorem body_volume_real_pos {n : ℕ} {K : Set (Vec n)} (hK : Body K) :
    0 < volume.real K := by
  have hpos : 0 < volume K := Measure.measure_pos_of_nonempty_interior volume hK.full
  exact ENNReal.toReal_pos hpos.ne' hK.compact.measure_lt_top.ne

theorem body_image {n : ℕ} {K : Set (Vec n)} (hK : Body K) (A : Vec n ≃ₗ[ℝ] Vec n) :
    Body (A '' K) where
  compact := hK.compact.image A.toContinuousLinearEquiv.continuous
  convex := hK.convex.linear_image (A : Vec n →ₗ[ℝ] Vec n)
  symm y := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, (hK.symm x).mp hx, map_neg A x⟩
    · rintro ⟨x, hx, hxy⟩
      refine ⟨-x, (hK.symm x).mp hx, ?_⟩
      rw [map_neg, hxy, neg_neg]
  full := by
    let h := A.toContinuousLinearEquiv.toHomeomorph
    have hcoe : (h : Vec n → Vec n) = A := rfl
    rw [← hcoe, ← h.image_interior K]
    exact hK.full.image h

theorem body_image_iff {n : ℕ} {K : Set (Vec n)} (A : Vec n ≃ₗ[ℝ] Vec n) :
    Body (A '' K) ↔ Body K := by
  refine ⟨fun h => ?_, fun h => body_image h A⟩
  have h' := body_image h A.symm
  have hEq : A.symm '' (A '' K) = K := by ext x; simp
  rwa [hEq] at h'

theorem parallelepiped_image_iff {n : ℕ} {K : Set (Vec n)} (A : Vec n ≃ₗ[ℝ] Vec n) :
    Parallelepiped (A '' K) ↔ Parallelepiped K := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B.trans A.symm, ?_⟩
    calc
      K = A.symm '' (A '' K) := by ext x; simp
      _ = A.symm '' (B '' cube n) := by rw [hB]
      _ = (B.trans A.symm) '' cube n := by ext x; simp [Set.mem_image]
  · rintro ⟨B, rfl⟩
    refine ⟨B.trans A, ?_⟩
    ext x
    simp [Set.mem_image]

theorem body_cube (n : ℕ) : Body (cube n) where
  compact := isCompact_Icc
  convex := convex_Icc _ _
  symm x := by
    simp only [cube, mem_Icc, Pi.le_def, Pi.neg_apply]
    constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨fun i => by linarith [h2 i], fun i => by linarith [h1 i]⟩
  full := by
    refine ⟨0, mem_interior.mpr ⟨Set.pi univ fun _ : Fin n => Ioo (-1 : ℝ) 1, ?_,
      isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo, fun _ _ => ⟨by norm_num, by norm_num⟩⟩⟩
    intro x hx
    exact ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩

theorem uniform_image {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (s : Set (Vec n)) :
    uniform (A '' s) = transform A (uniform s) := by
  ext x
  unfold uniform transform
  have hmem : x ∈ A '' s ↔ A.symm x ∈ s := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨A.symm x, hx, A.apply_symm_apply x⟩
  by_cases hx : A.symm x ∈ s
  · have hx' : x ∈ A '' s := hmem.mpr hx
    simp only [hx, hx', indicator_of_mem, volume_real_image, mul_inv, mul_comm, div_eq_mul_inv]
  · have hx' : x ∉ A '' s := fun h => hx (hmem.mp h)
    simp only [hx, hx', not_false_eq_true, indicator_of_notMem, zero_div]

theorem integral_uniform {n : ℕ} {K : Set (Vec n)} (hmeas : MeasurableSet K)
    (hpos : 0 < volume.real K) :
    (∫ x, uniform K x) = 1 := by
  unfold uniform
  rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_inv_cancel₀ hpos.ne']

theorem entropy_uniform {n : ℕ} {K : Set (Vec n)} (hmeas : MeasurableSet K)
    (hpos : 0 < volume.real K) :
    entropy (uniform K) = Real.log (volume.real K) := by
  unfold entropy
  have hEq : (fun x => uniform K x * Real.log (uniform K x)) =
      K.indicator (fun _ => (volume.real K)⁻¹ * Real.log ((volume.real K)⁻¹)) := by
    ext x
    by_cases hx : x ∈ K <;> simp [uniform, hx]
  rw [hEq, integral_indicator_const _ hmeas, smul_eq_mul, Real.log_inv, ← mul_assoc,
    mul_inv_cancel₀ hpos.ne', one_mul, neg_neg]

theorem integrable_second_moment_uniform {n : ℕ} {K : Set (Vec n)} (hK : IsCompact K)
    (i j : Fin n) :
    Integrable (fun x => x i * x j * uniform K x) := by
  have hcont : Continuous (fun x : Vec n => x i * x j * (volume.real K)⁻¹) := by fun_prop
  have hint : Integrable (K.indicator (fun x : Vec n => x i * x j * (volume.real K)⁻¹)) :=
    (integrable_indicator_iff hK.measurableSet).mpr (hcont.continuousOn.integrableOn_compact hK)
  refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K <;> simp [uniform, hx]

theorem integrable_mul_log_uniform {n : ℕ} {K : Set (Vec n)} (hK : IsCompact K) :
    Integrable (fun x => uniform K x * Real.log (uniform K x)) := by
  have hcont : Continuous (fun _ : Vec n =>
      (volume.real K)⁻¹ * Real.log ((volume.real K)⁻¹)) := continuous_const
  have hint : Integrable (K.indicator fun _ : Vec n =>
      (volume.real K)⁻¹ * Real.log ((volume.real K)⁻¹)) :=
    (integrable_indicator_iff hK.measurableSet).mpr (hcont.continuousOn.integrableOn_compact hK)
  refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K <;> simp [uniform, hx]

theorem law_uniform {n : ℕ} {K : Set (Vec n)} (hK : Body K) : Law (uniform K) where
  nonneg x := by
    by_cases hx : x ∈ K <;> simp [uniform, hx, inv_nonneg, measureReal_nonneg]
  upper := hK.compact.isClosed.upperSemicontinuous_indicator
    (inv_nonneg.mpr measureReal_nonneg)
  even x := by
    have hmem : -x ∈ K ↔ x ∈ K := (hK.symm x).symm
    by_cases hx : x ∈ K
    · simp [uniform, hx, hmem.mpr hx]
    · have hnx : -x ∉ K := fun h => hx (hmem.mp h)
      simp [uniform, hx, hnx]
  concave := by
    have hpos : 0 < (volume.real K)⁻¹ := inv_pos.mpr (body_volume_real_pos hK)
    have hset : {x | 0 < uniform K x} = K := by
      ext x
      by_cases hx : x ∈ K <;> simp [uniform, hx, hpos]
    rw [hset]
    refine (concaveOn_const (Real.log (volume.real K)⁻¹) hK.convex).congr ?_
    intro x hx
    simp [uniform, hx]
  mass := integral_uniform hK.compact.measurableSet (body_volume_real_pos hK)

theorem law_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n} (hf : Law f) :
    Law (transform A f) where
  nonneg x := div_nonneg (hf.nonneg (A.symm x)) (abs_nonneg _)
  upper := by
    rw [upperSemicontinuous_iff_isOpen_preimage]
    intro y
    have hset : transform A f ⁻¹' Iio y =
        A.symm ⁻¹' (f ⁻¹' Iio (y * |(A : Vec n →ₗ[ℝ] Vec n).det|)) := by
      ext x
      simp [transform_apply, div_lt_iff₀ (abs_det_pos A)]
    rw [hset]
    exact (hf.upper.isOpen_preimage _).preimage A.symm.toContinuousLinearEquiv.continuous
  even x := by
    simp [transform_apply, map_neg, hf.even]
  concave := by
    have hset : {x | 0 < transform A f x} =
        (A.symm : Vec n →ₗ[ℝ] Vec n) ⁻¹' {y | 0 < f y} := by
      ext x
      simp [transform_apply, div_pos_iff_of_pos_right (abs_det_pos A)]
    rw [hset]
    have hconc := (hf.concave.comp_linearMap (A.symm : Vec n →ₗ[ℝ] Vec n)).add_const
      (-Real.log |(A : Vec n →ₗ[ℝ] Vec n).det|)
    refine hconc.congr fun x hx => ?_
    have hne : f (A.symm x) ≠ 0 := (ne_of_gt hx)
    dsimp only [Pi.add_apply, Function.comp_apply]
    rw [transform_apply, LinearEquiv.coe_toLinearMap, Real.log_div hne (abs_det_ne_zero A)]
    ring
  mass := by
    rw [integral_transform, hf.mass]

theorem law_transform_iff {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (f : Density n) :
    Law (transform A f) ↔ Law f := by
  refine ⟨fun h => ?_, law_transform A⟩
  have h' := law_transform A.symm h
  rwa [transform_symm_transform] at h'

theorem uniformLaw_transform_iff {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (f : Density n) :
    UniformLaw (transform A f) ↔ UniformLaw f := by
  constructor
  · rintro ⟨K, hK, hEq⟩
    refine ⟨A.symm '' K, body_image hK A.symm, ?_⟩
    rw [uniform_image, ← hEq, transform_symm_transform]
  · rintro ⟨K, hK, rfl⟩
    exact ⟨A '' K, body_image hK A, (uniform_image A K).symm⟩

theorem boxLaw_transform_iff {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (f : Density n) :
    BoxLaw (transform A f) ↔ BoxLaw f := by
  constructor
  · rintro ⟨K, hK, hp, hEq⟩
    refine ⟨A.symm '' K, body_image hK A.symm, (parallelepiped_image_iff A.symm).mpr hp, ?_⟩
    rw [uniform_image, ← hEq, transform_symm_transform]
  · rintro ⟨K, hK, hp, rfl⟩
    exact ⟨A '' K, body_image hK A, (parallelepiped_image_iff A).mpr hp,
      (uniform_image A K).symm⟩

theorem potential_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (h0 : f 0 ≠ 0) {x : Vec n} (hx : f x ≠ 0) :
    potential (transform A f) (A x) = potential f x := by
  unfold potential
  simp only [transform_apply, map_zero, A.symm_apply_apply]
  rw [Real.log_div h0 (abs_det_ne_zero A), Real.log_div hx (abs_det_ne_zero A)]
  ring

theorem meanV_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n} (h0 : f 0 ≠ 0) :
    meanV (transform A f) = meanV f := by
  unfold meanV
  rw [avg_transform]
  unfold avg
  congr 1
  ext x
  by_cases hx : f x = 0
  · simp [hx]
  · dsimp only
    rw [potential_transform A h0 hx]

theorem varV_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n} (h0 : f 0 ≠ 0) :
    varV (transform A f) = varV f := by
  unfold varV var
  rw [avg_transform]
  have hm : avg (transform A f) (potential (transform A f)) = avg f (potential f) :=
    meanV_transform A h0
  rw [hm]
  unfold avg
  congr 1
  ext x
  by_cases hx : f x = 0
  · simp [hx]
  · dsimp only
    rw [potential_transform A h0 hx]

theorem centered_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hmass : (∫ x, f x) = 1) (hlog : Integrable (fun x => f x * Real.log (f x)))
    {x : Vec n} (hx : f x ≠ 0) :
    centered (transform A f) (A x) = centered f x := by
  unfold centered
  rw [transform_apply, A.symm_apply_apply, Real.log_div hx (abs_det_ne_zero A),
    entropy_transform A hmass hlog]
  ring

theorem width_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hmass : (∫ x, f x) = 1) (hlog : Integrable (fun x => f x * Real.log (f x)))
    (s : ℝ) {x : Vec n} (hx : f x ≠ 0) :
    width (transform A f) s (A x) = width f s x := by
  unfold width
  rw [centered_transform A hmass hlog hx]

theorem avg_width_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hmass : (∫ x, f x) = 1) (hlog : Integrable (fun x => f x * Real.log (f x))) (s : ℝ) :
    avg (transform A f) (width (transform A f) s) = avg f (width f s) := by
  rw [avg_transform]
  unfold avg
  congr 1
  ext x
  by_cases hx : f x = 0
  · simp [hx]
  · dsimp only
    rw [width_transform A hmass hlog s hx]

theorem powerLaw_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hf : ∀ x, 0 ≤ f x) (t : ℝ) :
    powerLaw (transform A f) t = transform A (powerLaw f t) := by
  ext x
  unfold powerLaw
  simp_rw [transform_apply]
  have hd : 0 < |(A : Vec n →ₗ[ℝ] Vec n).det| := abs_det_pos A
  have hnum : (f (A.symm x) / |(A : Vec n →ₗ[ℝ] Vec n).det|) ^ t =
      f (A.symm x) ^ t / |(A : Vec n →ₗ[ℝ] Vec n).det| ^ t :=
    Real.div_rpow (hf (A.symm x)) hd.le t
  have hint : (∫ u, (f (A.symm u) / |(A : Vec n →ₗ[ℝ] Vec n).det|) ^ t) =
      (|(A : Vec n →ₗ[ℝ] Vec n).det| * ∫ v, f v ^ t) /
        |(A : Vec n →ₗ[ℝ] Vec n).det| ^ t := by
    have hEq : (fun u => (f (A.symm u) / |(A : Vec n →ₗ[ℝ] Vec n).det|) ^ t) =
        fun u => f (A.symm u) ^ t / |(A : Vec n →ₗ[ℝ] Vec n).det| ^ t := by
      ext u
      exact Real.div_rpow (hf (A.symm u)) hd.le t
    rw [hEq, integral_div, integral_comp_symm A (fun v => f v ^ t)]
  rw [hnum, hint]
  by_cases hb : (∫ v, f v ^ t) = 0
  · simp [hb]
  · have hdt : |(A : Vec n →ₗ[ℝ] Vec n).det| ^ t ≠ 0 := (Real.rpow_pos_of_pos hd t).ne'
    have hd0 : |(A : Vec n →ₗ[ℝ] Vec n).det| ≠ 0 := hd.ne'
    field_simp

/-- Linear equivalence `(Vec n × ℝ) ≃ₗ[ℝ] Vec (n + 1)` given by `Fin.snoc`. -/
def snocEquiv (n : ℕ) : (Vec n × ℝ) ≃ₗ[ℝ] Vec (n + 1) where
  toFun p := Fin.snoc p.1 p.2
  map_add' p q := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  map_smul' c p := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  invFun z := (Fin.init z, z (Fin.last n))
  left_inv p := by
    ext <;> simp [Fin.init_snoc]
  right_inv z := Fin.snoc_init_self z

/-- Block-diagonal extension of `A : Vec n ≃ₗ[ℝ] Vec n` to `Vec (n + 1)` acting as the
identity on the last coordinate. -/
def liftEquiv {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) : Vec (n + 1) ≃ₗ[ℝ] Vec (n + 1) :=
  ((snocEquiv n).symm.trans (A.prodCongr (LinearEquiv.refl ℝ ℝ))).trans (snocEquiv n)

theorem liftEquiv_apply {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (z : Vec (n + 1)) :
    liftEquiv A z = Fin.snoc (A (Fin.init z)) (z (Fin.last n)) := rfl

theorem liftEquiv_snoc {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (x : Vec n) (y : ℝ) :
    liftEquiv A (Fin.snoc x y) = Fin.snoc (A x) y := by
  simp [liftEquiv_apply, Fin.init_snoc]

theorem liftEquiv_symm {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) :
    (liftEquiv A).symm = liftEquiv A.symm := by
  ext z
  simp [liftEquiv, snocEquiv]

theorem det_liftEquiv {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) :
    (liftEquiv A : Vec (n + 1) →ₗ[ℝ] Vec (n + 1)).det =
      (A : Vec n →ₗ[ℝ] Vec n).det := by
  rw [← LinearEquiv.coe_det, liftEquiv, LinearEquiv.det_conj]
  simp [LinearMap.det_prodMap]

theorem intervalLaw_transform {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hmass : (∫ x, f x) = 1) (hlog : Integrable (fun x => f x * Real.log (f x))) (s : ℝ) :
    intervalLaw (transform A f) s = transform (liftEquiv A) (intervalLaw f s) := by
  ext z
  have hinit : (fun i : Fin n => ((liftEquiv A).symm z) i.castSucc) =
      A.symm (fun i : Fin n => z i.castSucc) := by
    rw [liftEquiv_symm]
    ext i
    simp [liftEquiv_apply]
    rfl
  have hlast : ((liftEquiv A).symm z) (Fin.last n) = z (Fin.last n) := by
    rw [liftEquiv_symm]
    simp [liftEquiv_apply]
  unfold intervalLaw
  rw [transform_apply, det_liftEquiv, avg_width_transform A hmass hlog s]
  dsimp only
  rw [hinit, hlast]
  by_cases hfx : f (A.symm (fun i : Fin n => z i.castSucc)) = 0
  · simp [transform_apply, hfx]
  · have hc : centered (transform A f) (fun i : Fin n => z i.castSucc) =
        centered f (A.symm (fun i : Fin n => z i.castSucc)) := by
      simpa using centered_transform A hmass hlog hfx
    rw [hc]
    split_ifs
    · rw [transform_apply, div_right_comm]
    · simp

theorem hasMarginal_transform_iff {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hmass : (∫ x, f x) = 1) (hlog : Integrable (fun x => f x * Real.log (f x))) (s : ℝ) :
    HasMarginal (transform A f) s ↔ HasMarginal f s := by
  unfold HasMarginal
  have hpoint : ∀ x : Vec n,
      ((∫ y : ℝ, intervalLaw (transform A f) s (Fin.snoc (A x) y)) =
        transform A f (A x) * width (transform A f) s (A x) /
          avg (transform A f) (width (transform A f) s)) ↔
      ((∫ y : ℝ, intervalLaw f s (Fin.snoc x y)) =
        f x * width f s x / avg f (width f s)) := by
    intro x
    have hL : (∫ y : ℝ, intervalLaw (transform A f) s (Fin.snoc (A x) y)) =
        (∫ y : ℝ, intervalLaw f s (Fin.snoc x y)) / |(A : Vec n →ₗ[ℝ] Vec n).det| := by
      have hEq : (fun y : ℝ => intervalLaw (transform A f) s (Fin.snoc (A x) y)) =
          fun y : ℝ => intervalLaw f s (Fin.snoc x y) / |(A : Vec n →ₗ[ℝ] Vec n).det| := by
        ext y
        rw [intervalLaw_transform A hmass hlog s, transform_apply, det_liftEquiv,
          liftEquiv_symm, liftEquiv_snoc, A.symm_apply_apply]
      rw [hEq, integral_div]
    have hR : transform A f (A x) * width (transform A f) s (A x) /
          avg (transform A f) (width (transform A f) s) =
        (f x * width f s x / avg f (width f s)) / |(A : Vec n →ₗ[ℝ] Vec n).det| := by
      rw [avg_width_transform A hmass hlog s, transform_apply, A.symm_apply_apply]
      by_cases hfx : f x = 0
      · simp [hfx]
      · rw [width_transform A hmass hlog s hfx]
        ring
    rw [hL, hR]
    exact div_left_inj₀ (abs_det_ne_zero A)
  constructor
  · intro h x
    exact (hpoint x).mp (h (A x))
  · intro h y
    simpa using (hpoint (A.symm y)).mpr (h (A.symm y))

theorem improved_transform_iff {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {f : Density n}
    (hmass : (∫ x, f x) = 1)
    (hmom : ∀ i j, Integrable (fun x => x i * x j * f x))
    (hlog : Integrable (fun x => f x * Real.log (f x)))
    (hdet : (cov f).det ≠ 0) :
    Improved (transform A f) ↔ Improved f := by
  unfold Improved
  rw [phi_transform A hmass hmom hlog hdet]

end Affine

/-- Unconditional vanishing of the gap on centered parallelepipeds from its value on the cube. -/
theorem box_gap_of_cube {n : ℕ} {K : Set (Vec n)} (hK : Body K) (hp : Parallelepiped K)
    (hc : gap (uniform (cube n)) = 0) (hd : 0 < (cov (uniform (cube n))).det) :
    gap (uniform K) = 0 := by
  rcases hp with ⟨A, hKA⟩
  have hcube : Body (cube n) := Affine.body_cube n
  have hvolK : volume.real K = |(A : Vec n →ₗ[ℝ] Vec n).det| * volume.real (cube n) := by
    rw [hKA, Affine.volume_real_image]
  have hunif : uniform K = Affine.transform A (uniform (cube n)) := by
    rw [hKA, Affine.uniform_image]
  have hmom : ∀ i j, Integrable (fun x => x i * x j * uniform (cube n) x) :=
    Affine.integrable_second_moment_uniform hcube.compact
  have hcov : cov (uniform K) =
      Affine.mat A * cov (uniform (cube n)) * (Affine.mat A).transpose := by
    rw [hunif, Affine.cov_transform A hmom]
  have hdet : (cov (uniform K)).det =
      ((A : Vec n →ₗ[ℝ] Vec n).det) ^ 2 * (cov (uniform (cube n))).det := by
    rw [hcov, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Affine.mat_det]
    ring
  have hentK : entropy (uniform K) = Real.log (volume.real K) :=
    Affine.entropy_uniform hK.compact.measurableSet (Affine.body_volume_real_pos hK)
  have hentC : entropy (uniform (cube n)) = Real.log (volume.real (cube n)) :=
    Affine.entropy_uniform hcube.compact.measurableSet (Affine.body_volume_real_pos hcube)
  have hlog_vol : Real.log (volume.real K) =
      Real.log |(A : Vec n →ₗ[ℝ] Vec n).det| + Real.log (volume.real (cube n)) := by
    rw [hvolK, Real.log_mul (Affine.abs_det_ne_zero A) (Affine.body_volume_real_pos hcube).ne']
  have hlog_det : Real.log (cov (uniform K)).det =
      2 * Real.log |(A : Vec n →ₗ[ℝ] Vec n).det| + Real.log (cov (uniform (cube n))).det := by
    rw [hdet, Real.log_mul (pow_ne_zero 2 (Affine.det_ne_zero A)) hd.ne',
      Real.log_pow, ← Real.log_abs (A : Vec n →ₗ[ℝ] Vec n).det]
    ring
  have hgap : gap (uniform K) = gap (uniform (cube n)) := by
    unfold gap phi
    rw [hlog_det, hentK, hlog_vol, hentC]
    ring
  rw [hgap, hc]

end SharpSlicing

end
