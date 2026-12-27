-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions
public import SharpSlicing.Tests

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Matrix
open scoped Topology Matrix

namespace SharpSlicing

namespace Tests

variable {n : ℕ}

/-! ### Orthogonal matrix conjugation (`rotate`) -/

theorem mul_transpose_self_iff (U : Mat n) : U * Uᵀ = 1 ↔ Uᵀ * U = 1 :=
  mul_eq_one_comm

theorem transpose_mul_self_of_mul_transpose_self {U : Mat n} (hU : U * Uᵀ = 1) :
    Uᵀ * U = 1 :=
  mul_eq_one_comm.mp hU

theorem isUnit_of_mul_transpose_self {U : Mat n} (hU : U * Uᵀ = 1) : IsUnit U :=
  ⟨⟨U, Uᵀ, hU, transpose_mul_self_of_mul_transpose_self hU⟩, rfl⟩

@[simp]
theorem rotate_zero (U : Mat n) : rotate U 0 = 0 := by
  simp [rotate]

theorem rotate_add (U A B : Mat n) : rotate U (A + B) = rotate U A + rotate U B := by
  simp [rotate, Matrix.mul_add, Matrix.add_mul]

theorem rotate_sub (U A B : Mat n) : rotate U (A - B) = rotate U A - rotate U B := by
  simp [rotate, Matrix.mul_sub, Matrix.sub_mul]

theorem rotate_neg (U B : Mat n) : rotate U (-B) = -rotate U B := by
  simp [rotate]

theorem rotate_smul (U : Mat n) (c : ℝ) (B : Mat n) :
    rotate U (c • B) = c • rotate U B := by
  simp [rotate]

theorem rotate_sum {ι : Type*} (s : Finset ι) (U : Mat n) (f : ι → Mat n) :
    rotate U (∑ i ∈ s, f i) = ∑ i ∈ s, rotate U (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, rotate_add, ih]

theorem rotate_apply (U B : Mat n) (i j : Fin n) :
    rotate U B i j = ∑ p, ∑ q, B p q * (U p i * U q j) := by
  simp only [rotate, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

theorem rotate_transpose (U B : Mat n) : (rotate U B)ᵀ = rotate U Bᵀ := by
  simp [rotate, Matrix.transpose_mul, Matrix.mul_assoc]

theorem rotate_isSymm (U : Mat n) {B : Mat n} (hB : B.IsSymm) : (rotate U B).IsSymm := by
  rw [Matrix.IsSymm, rotate_transpose, hB.eq]

theorem rotate_posSemidef (U : Mat n) {B : Mat n} (hB : B.PosSemidef) :
    (rotate U B).PosSemidef := by
  simpa [rotate, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hB.conjTranspose_mul_mul_same U

theorem rotate_posSemidef_iff {U : Mat n} (hU : U * Uᵀ = 1) (B : Mat n) :
    (rotate U B).PosSemidef ↔ B.PosSemidef := by
  simpa [rotate, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isUnit_of_mul_transpose_self hU).posSemidef_star_left_conjugate_iff (x := B)

theorem rotate_posDef_iff {U : Mat n} (hU : U * Uᵀ = 1) (B : Mat n) :
    (rotate U B).PosDef ↔ B.PosDef := by
  simpa [rotate, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isUnit_of_mul_transpose_self hU).posDef_star_left_conjugate_iff (x := B)

theorem rotate_posDef {U : Mat n} (hU : U * Uᵀ = 1) {B : Mat n} (hB : B.PosDef) :
    (rotate U B).PosDef :=
  (rotate_posDef_iff hU B).mpr hB

theorem rotate_one {U : Mat n} (hU : U * Uᵀ = 1) : rotate U 1 = 1 := by
  simp [rotate, transpose_mul_self_of_mul_transpose_self hU]

theorem rotate_mul {U : Mat n} (hU : U * Uᵀ = 1) (A B : Mat n) :
    rotate U (A * B) = rotate U A * rotate U B := by
  calc
    rotate U (A * B) = Uᵀ * A * 1 * B * U := by simp [rotate, Matrix.mul_assoc]
    _ = Uᵀ * A * (U * Uᵀ) * B * U := by rw [hU]
    _ = (Uᵀ * A * U) * (Uᵀ * B * U) := by simp [Matrix.mul_assoc]
    _ = rotate U A * rotate U B := rfl

theorem rotate_pow {U : Mat n} (hU : U * Uᵀ = 1) (B : Mat n) (k : ℕ) :
    rotate U (B ^ k) = (rotate U B) ^ k := by
  induction k with
  | zero => exact rotate_one hU
  | succ k ih => rw [pow_succ, rotate_mul hU, ih, pow_succ]

theorem rotate_rotate_transpose {U : Mat n} (hU : U * Uᵀ = 1) (B : Mat n) :
    rotate Uᵀ (rotate U B) = B := by
  calc
    rotate Uᵀ (rotate U B) = (U * Uᵀ) * B * (U * Uᵀ) := by
      simp [rotate, Matrix.mul_assoc]
    _ = B := by simp [hU]

theorem rotate_transpose_rotate {U : Mat n} (hU : U * Uᵀ = 1) (B : Mat n) :
    rotate U (rotate Uᵀ B) = B := by
  have hU' : Uᵀ * U = 1 := transpose_mul_self_of_mul_transpose_self hU
  calc
    rotate U (rotate Uᵀ B) = (Uᵀ * U) * B * (Uᵀ * U) := by
      simp [rotate, Matrix.mul_assoc]
    _ = B := by simp [hU']

theorem det_rotate {U : Mat n} (hU : U * Uᵀ = 1) (B : Mat n) :
    (rotate U B).det = B.det := by
  have hdet : U.det * Uᵀ.det = 1 := by
    have h := congrArg Matrix.det hU
    simpa [Matrix.det_mul, Matrix.det_one] using h
  calc
    (rotate U B).det = Uᵀ.det * B.det * U.det := by
      simp [rotate, Matrix.det_mul]
    _ = B.det * (U.det * Uᵀ.det) := by ring
    _ = B.det := by rw [hdet, mul_one]

theorem rotate_inv {U : Mat n} (hU : U * Uᵀ = 1) (B : Mat n) :
    rotate U B⁻¹ = (rotate U B)⁻¹ := by
  by_cases hB : IsUnit B.det
  · apply Eq.symm
    apply Matrix.inv_eq_right_inv
    rw [← rotate_mul hU, Matrix.mul_nonsing_inv B hB, rotate_one hU]
  · have hRB : ¬ IsUnit (rotate U B).det := by rwa [det_rotate hU]
    rw [Matrix.nonsing_inv_apply_not_isUnit B hB,
      Matrix.nonsing_inv_apply_not_isUnit (rotate U B) hRB, rotate_zero]

theorem trace_rotate {U : Mat n} (hU : U * Uᵀ = 1) (B : Mat n) :
    (rotate U B).trace = B.trace := by
  unfold rotate
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul]

theorem trace_transpose_mul (A B : Mat n) :
    (Aᵀ * B).trace = ∑ i, ∑ j, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem sum_mul_rotate {U : Mat n} (hU : U * Uᵀ = 1) (A B : Mat n) :
    (∑ i, ∑ j, (rotate U A) i j * (rotate U B) i j) = ∑ i, ∑ j, A i j * B i j := by
  rw [← trace_transpose_mul, rotate_transpose, ← rotate_mul hU, trace_rotate hU,
    trace_transpose_mul]

/-! ### Linearity and equivariance of `diff2` and `diff4` -/

@[simp]
theorem diff2_zero (J : Mat n) : diff2 J 0 = 0 := by
  simp [diff2]

theorem diff2_add (J X Y : Mat n) : diff2 J (X + Y) = diff2 J X + diff2 J Y := by
  simp only [diff2, Matrix.add_mul, Matrix.mul_add]
  abel

theorem diff2_smul (J : Mat n) (c : ℝ) (X : Mat n) :
    diff2 J (c • X) = c • diff2 J X := by
  simp [diff2, smul_add]

theorem diff2_sum {ι : Type*} (s : Finset ι) (J : Mat n) (f : ι → Mat n) :
    diff2 J (∑ i ∈ s, f i) = ∑ i ∈ s, diff2 J (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, diff2_add, ih]

theorem diff2_rotate {U : Mat n} (hU : U * Uᵀ = 1) (J X : Mat n) :
    diff2 (rotate U J) (rotate U X) = rotate U (diff2 J X) := by
  simp only [diff2, rotate_add, rotate_mul hU]

@[simp]
theorem diff4_zero (J : Mat n) : diff4 J 0 = 0 := by
  simp [diff4]

theorem diff4_add (J X Y : Mat n) : diff4 J (X + Y) = diff4 J X + diff4 J Y := by
  simp only [diff4, diff2_add]

theorem diff4_smul (J : Mat n) (c : ℝ) (X : Mat n) :
    diff4 J (c • X) = c • diff4 J X := by
  simp only [diff4, diff2_smul]

theorem diff4_sum {ι : Type*} (s : Finset ι) (J : Mat n) (f : ι → Mat n) :
    diff4 J (∑ i ∈ s, f i) = ∑ i ∈ s, diff4 J (f i) := by
  simp only [diff4, diff2_sum]

theorem diff4_rotate {U : Mat n} (hU : U * Uᵀ = 1) (J X : Mat n) :
    diff4 (rotate U J) (rotate U X) = rotate U (diff4 J X) := by
  simp only [diff4, ← rotate_mul hU, diff2_rotate hU]

/-! ### Tensor rotation, full symmetry preservation, and contractions -/

theorem rotateTensor_apply (U : Mat n) (H : Tensor n) (k i j : Fin n) :
    rotateTensor U H k i j = ∑ r, ∑ p, ∑ q, H r p q * (U r k * U p i * U q j) := by
  simp only [rotateTensor, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    rotate_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => ?_
  ring

theorem rotateTensor_symmetric (U : Mat n) {H : Tensor n} (hH : Symmetric H) :
    Symmetric (rotateTensor U H) := by
  constructor
  · intro i j k
    rw [rotateTensor_apply, rotateTensor_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hH.1 q p r]
    ring
  · intro i j k
    rw [rotateTensor_apply, rotateTensor_apply]
    trans ∑ q, ∑ p, ∑ r, H r p q * (U r k * U p i * U q j)
    · rw [Finset.sum_comm]
      have hswap : ∀ p : Fin n,
          (∑ r, ∑ q, H r p q * (U r k * U p i * U q j)) =
          ∑ q, ∑ r, H r p q * (U r k * U p i * U q j) := fun _ => Finset.sum_comm
      simp only [hswap]
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => ?_
      rw [hH.2 p r q]
      ring

theorem rotateTensor_rotate_transpose {U : Mat n} (hU : U * Uᵀ = 1) (H : Tensor n) :
    rotateTensor Uᵀ (rotateTensor U H) = H := by
  funext i
  dsimp only [rotateTensor]
  simp only [Matrix.transpose_apply, rotate_sum, rotate_smul, rotate_rotate_transpose hU,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  calc
    ∑ k, ∑ j, (U i j * U k j) • H k
      = ∑ k, (∑ j, U i j * Uᵀ j k) • H k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_smul]
          rfl
    _ = ∑ k, ((U * Uᵀ) i k) • H k := rfl
    _ = ∑ k, ((1 : Mat n) i k) • H k := by rw [hU]
    _ = H i := by simp [Matrix.one_apply]

theorem rotateTensor_symmetric_iff {U : Mat n} (hU : U * Uᵀ = 1) (H : Tensor n) :
    Symmetric (rotateTensor U H) ↔ Symmetric H := by
  refine ⟨fun h => ?_, rotateTensor_symmetric U⟩
  rw [← rotateTensor_rotate_transpose hU H]
  exact rotateTensor_symmetric Uᵀ h

theorem rotateTensor_mul_left {U : Mat n} (hU : U * Uᵀ = 1) (A : Mat n) (T : Tensor n)
    (i : Fin n) :
    rotate U A * rotateTensor U T i = rotateTensor U (fun j => A * T j) i := by
  simp only [rotateTensor, Finset.mul_sum, Matrix.mul_smul, ← rotate_mul hU]

theorem rotateTensor_mul_right {U : Mat n} (hU : U * Uᵀ = 1) (T : Tensor n) (B : Mat n)
    (i : Fin n) :
    rotateTensor U T i * rotate U B = rotateTensor U (fun j => T j * B) i := by
  simp only [rotateTensor, Finset.sum_mul, Matrix.smul_mul, ← rotate_mul hU]

theorem diff2_rotateTensor {U : Mat n} (hU : U * Uᵀ = 1) (J : Mat n) (T : Tensor n)
    (i : Fin n) :
    diff2 (rotate U J) (rotateTensor U T i) = rotateTensor U (fun j => diff2 J (T j)) i := by
  simp only [rotateTensor, diff2_sum, diff2_smul, diff2_rotate hU]

theorem diff4_rotateTensor {U : Mat n} (hU : U * Uᵀ = 1) (J : Mat n) (T : Tensor n)
    (i : Fin n) :
    diff4 (rotate U J) (rotateTensor U T i) = rotateTensor U (fun j => diff4 J (T j)) i := by
  simp only [rotateTensor, diff4_sum, diff4_smul, diff4_rotate hU]

/-- Matrix of pairwise traces `(W i * H j).trace` between two 3-tensors. -/
def traceMatrix (W H : Tensor n) : Mat n :=
  Matrix.of fun i j => (W i * H j).trace

theorem traceMatrix_rotateTensor {U : Mat n} (hU : U * Uᵀ = 1) (W H : Tensor n) :
    traceMatrix (rotateTensor U W) (rotateTensor U H) = rotate U (traceMatrix W H) := by
  ext i j
  rw [rotate_apply]
  dsimp only [traceMatrix, rotateTensor]
  rw [Matrix.of_apply, Finset.sum_mul]
  simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← rotate_mul hU,
    Matrix.trace_sum, Matrix.trace_smul, trace_rotate hU, Matrix.of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

theorem sum_trace_rotateTensor_mul {U : Mat n} (hU : U * Uᵀ = 1) (W H : Tensor n) :
    (∑ i, (rotateTensor U W i * rotateTensor U H i).trace) = ∑ i, (W i * H i).trace := by
  change (traceMatrix (rotateTensor U W) (rotateTensor U H)).trace = (traceMatrix W H).trace
  rw [traceMatrix_rotateTensor hU, trace_rotate hU]

/-! ### Orthogonal invariance of `Tests` quantities and `LocalBound` -/

theorem gram_rotate {U : Mat n} (hU : U * Uᵀ = 1) (R : Mat n) (H : Tensor n) :
    gram (rotate U R) (rotateTensor U H) = rotate U (gram R H) := by
  have hW : (fun i => rotate U R * rotateTensor U H i * rotate U R) =
      rotateTensor U (fun i => R * H i * R) := by
    funext i
    rw [rotateTensor_mul_left hU, rotateTensor_mul_right hU]
  change traceMatrix (fun i => rotate U R * rotateTensor U H i * rotate U R) (rotateTensor U H) =
    rotate U (traceMatrix (fun i => R * H i * R) H)
  rw [hW, traceMatrix_rotateTensor hU]

theorem dirichlet_rotate {U : Mat n} (hU : U * Uᵀ = 1) (R : Mat n) (H W : Tensor n) :
    dirichlet (rotate U R) (rotateTensor U H) (rotateTensor U W) = dirichlet R H W := by
  change (∑ i, ∑ j, (rotate U R) i j *
      (traceMatrix (rotateTensor U W) (rotateTensor U H)) i j) =
    ∑ i, ∑ j, R i j * (traceMatrix W H) i j
  rw [traceMatrix_rotateTensor hU, sum_mul_rotate hU]

theorem energy_rotate {U : Mat n} (hU : U * Uᵀ = 1) (J : Mat n) (H : Tensor n) :
    energy (rotate U J) (rotateTensor U H) = energy J H := by
  unfold energy
  simp only [diff2_rotateTensor hU]
  exact sum_trace_rotateTensor_mul hU (fun j => diff2 J (H j)) (fun j => diff2 J (H j))

theorem z_rotate {U : Mat n} (hU : U * Uᵀ = 1) (A : Mat n) (H : Tensor n) :
    z (rotate U A) (rotateTensor U H) = z A H := by
  unfold z
  simp only [rotateTensor_mul_left hU]
  exact sum_trace_rotateTensor_mul hU (fun j => A * H j) H

theorem quartic_rotate {U : Mat n} (hU : U * Uᵀ = 1) (J R P : Mat n) (H : Tensor n) :
    quartic (rotate U J) (rotate U R) (rotate U P) (rotateTensor U H) = quartic J R P H := by
  unfold quartic
  have h1 : (((rotate U J) ^ 4) * (rotate U P + gram (rotate U R) (rotateTensor U H))).trace =
      ((J ^ 4) * (P + gram R H)).trace := by
    rw [← rotate_pow hU, gram_rotate hU, ← rotate_add, ← rotate_mul hU, trace_rotate hU]
  have h2 : (fun i => diff4 (rotate U J) (rotateTensor U H i)) =
      rotateTensor U (fun i => diff4 J (H i)) := by
    funext i
    exact diff4_rotateTensor hU J H i
  rw [h1, h2, dirichlet_rotate hU]

theorem constant_rotate {U : Mat n} (hU : U * Uᵀ = 1) (R P A : Mat n) (H : Tensor n) :
    constant (rotate U R) (rotate U P) (rotate U A) (rotateTensor U H) = constant R P A H := by
  unfold constant
  rw [gram_rotate hU, ← rotate_add, ← rotate_mul hU, ← rotate_mul hU, trace_rotate hU]

theorem mixed_rotate {U : Mat n} (hU : U * Uᵀ = 1) (J R P A : Mat n) (H : Tensor n) :
    mixed (rotate U J) (rotate U R) (rotate U P) (rotate U A) (rotateTensor U H) =
      mixed J R P A H := by
  unfold mixed
  have h1 : (rotate U A * (rotate U J * rotate U J) *
        (rotate U P + gram (rotate U R) (rotateTensor U H))).trace =
      (A * (J * J) * (P + gram R H)).trace := by
    rw [gram_rotate hU, ← rotate_add, ← rotate_mul hU, ← rotate_mul hU, ← rotate_mul hU,
      trace_rotate hU]
  have h2 : (fun i => rotate U A * diff2 (rotate U J) (rotateTensor U H i)) =
      rotateTensor U (fun i => A * diff2 J (H i)) := by
    funext i
    rw [diff2_rotateTensor hU, rotateTensor_mul_left hU]
  rw [h1, h2, dirichlet_rotate hU]

theorem localBound_rotate_iff {U : Mat n} (hU : U * Uᵀ = 1) (J R P A : Mat n) (H : Tensor n) :
    LocalBound (rotate U J) (rotate U R) (rotate U P) (rotate U A) (rotateTensor U H) ↔
      LocalBound J R P A H := by
  unfold LocalBound
  simp only [energy_rotate hU, z_rotate hU, quartic_rotate hU, constant_rotate hU, mixed_rotate hU]

theorem localBound_of_rotate {U : Mat n} (hU : U * Uᵀ = 1) {J R P A : Mat n} {H : Tensor n}
    (h : LocalBound (rotate U J) (rotate U R) (rotate U P) (rotate U A) (rotateTensor U H)) :
    LocalBound J R P A H :=
  (localBound_rotate_iff hU J R P A H).mp h

theorem localBound_rotate {U : Mat n} (hU : U * Uᵀ = 1) {J R P A : Mat n} {H : Tensor n}
    (h : LocalBound J R P A H) :
    LocalBound (rotate U J) (rotate U R) (rotate U P) (rotate U A) (rotateTensor U H) :=
  (localBound_rotate_iff hU J R P A H).mpr h

/-! ### Orthonormal eigenbasis diagonalization and reduction from `DiagonalBound` -/

theorem inv_diagonal_pos {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext i
  exact mul_inv_cancel₀ (hd i).ne'

theorem exists_orthogonal_rotate_posDef {J : Mat n} (hJ : J.PosDef) :
    ∃ (U : Mat n) (d : Fin n → ℝ),
      U * Uᵀ = 1 ∧ (∀ i, 0 < d i) ∧
      rotate U J = Matrix.diagonal d ∧
      rotate U J⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
  let u := hJ.isHermitian.eigenvectorUnitary
  let U : Mat n := (u : Mat n)
  let d : Fin n → ℝ := hJ.isHermitian.eigenvalues
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self u
  have hd : ∀ i, 0 < d i := hJ.eigenvalues_pos
  have hJ_diag : rotate U J = Matrix.diagonal d := by
    simpa [U, d, rotate, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      hJ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hJinv_diag : rotate U J⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
    rw [rotate_inv hU, hJ_diag, inv_diagonal_pos hd]
  exact ⟨U, d, hU, hd, hJ_diag, hJinv_diag⟩

/-- Eigenbasis reduction theorem: `DiagonalBound` implies `LocalBound J J⁻¹ P A H` for
positive definite `J`, positive semidefinite `P, A`, and fully symmetric 3-tensor `H`,
in all finite dimensions `n`. -/
theorem localBound_of_diagonalBound (hDiag : DiagonalBound) {J P A : Mat n} {H : Tensor n}
    (hJ : J.PosDef) (hP : P.PosSemidef) (hA : A.PosSemidef) (hH : Symmetric H) :
    LocalBound J J⁻¹ P A H := by
  obtain ⟨U, d, hU, hd, hJ_diag, hJinv_diag⟩ := exists_orthogonal_rotate_posDef hJ
  apply localBound_of_rotate hU
  rw [hJ_diag, hJinv_diag]
  exact hDiag d hd (rotate U P) (rotate U A)
    (rotate_posSemidef U hP) (rotate_posSemidef U hA)
    (rotateTensor U H) (rotateTensor_symmetric U hH)

/-- Equivalence between `DiagonalBound` and `LocalBound J J⁻¹ P A H` for all finite dimensions
and all valid matrix/tensor inputs. -/
theorem diagonalBound_iff :
    DiagonalBound ↔
      ∀ {m : ℕ} (J P A : Mat m), J.PosDef → P.PosSemidef → A.PosSemidef →
        ∀ H : Tensor m, Symmetric H → LocalBound J J⁻¹ P A H := by
  refine ⟨fun hDiag _ _ _ _ hJ hP hA _ hH => localBound_of_diagonalBound hDiag hJ hP hA hH,
    fun h _ d hd P A hP hA H hH => ?_⟩
  rw [← inv_diagonal_pos hd]
  exact h (Matrix.diagonal d) P A (Matrix.posDef_diagonal_iff.mpr hd) hP hA H hH

end Tests

end SharpSlicing

end
