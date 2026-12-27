-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Tests
public import SharpSlicing.TensorSum

@[expose] public section
noncomputable section

open scoped Matrix

namespace SharpSlicing

namespace Tests

section Symmetry

variable {m : ℕ}

theorem Symmetric.swap23 {H : Tensor m} (hH : Symmetric H) (i j k : Fin m) :
    H k i j = H k j i :=
  hH.1 i j k

theorem Symmetric.swap13 {H : Tensor m} (hH : Symmetric H) (i j k : Fin m) :
    H k i j = H j i k :=
  hH.2 i j k

theorem Symmetric.swap12 {H : Tensor m} (hH : Symmetric H) (i j k : Fin m) :
    H k i j = H i k j :=
  ((hH.1 i j k).trans (hH.2 j i k)).trans (hH.1 j k i)

theorem Symmetric.cyc {H : Tensor m} (hH : Symmetric H) (i j k : Fin m) :
    H i j k = H k i j :=
  (hH.2 j k i).trans (hH.1 j i k)

theorem Symmetric.cyc' {H : Tensor m} (hH : Symmetric H) (i j k : Fin m) :
    H i k j = H k i j :=
  (hH.1 k j i).trans (hH.cyc i j k)

theorem Symmetric.mul_swap {H : Tensor m} (hH : Symmetric H) (A : Mat m) (i j k : Fin m) :
    (A * H k) i j = (A * H j) i k := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun p _ => by rw [hH.2 p j k]

theorem posSemidef_isSymm {M : Mat m} (hM : M.PosSemidef) : M.IsSymm := by
  ext i j
  simpa using congr_arg (fun X : Mat m => X i j) hM.isHermitian.eq

theorem isSymm_conjTranspose {M : Mat m} (hM : M.IsSymm) : Mᴴ = M := by
  ext i j
  simpa using congr_arg (fun X : Mat m => X i j) hM

end Symmetry

section PReduction

variable {m : ℕ}

theorem quartic_eq_add_zero (J R P : Mat m) (H : Tensor m) :
    quartic J R P H = (J ^ 4 * P).trace + quartic J R 0 H := by
  unfold quartic
  rw [zero_add, mul_add, Matrix.trace_add, add_assoc]

theorem constant_eq_add_zero (R P A : Mat m) (H : Tensor m) :
    constant R P A H = (A * A * P).trace + constant R 0 A H := by
  unfold constant
  rw [zero_add, mul_add, Matrix.trace_add]

theorem mixed_eq_add_zero (J R P A : Mat m) (H : Tensor m) :
    mixed J R P A H = (A * (J * J) * P).trace + mixed J R 0 A H := by
  unfold mixed
  rw [zero_add, mul_add, Matrix.trace_add, add_assoc]

theorem p_trace_identity {J P A : Mat m} (hJ : J.IsSymm) (hP : P.IsSymm) (hA : A.IsSymm)
    (t : ℝ) :
    ((J * J + t • A) * P * (J * J + t • A)).trace =
      (J ^ 4 * P).trace + t ^ 2 * (A * A * P).trace + 2 * t * (A * (J * J) * P).trace := by
  have hJ2 : (J * J).IsSymm := by
    change (J * J).transpose = J * J
    rw [Matrix.transpose_mul, hJ.eq]
  have hpow4 : (J * J) * (J * J) = J ^ 4 := by
    simp [pow_succ, mul_assoc]
  have hexp : (J * J + t • A) * P * (J * J + t • A) =
      (J * J) * P * (J * J) + (J * J) * P * (t • A) +
      (t • A) * P * (J * J) + (t • A) * P * (t • A) := by
    simp only [add_mul, mul_add]
    abel
  have h1 : ((J * J) * P * (J * J)).trace = (J ^ 4 * P).trace := by
    rw [Matrix.trace_mul_comm ((J * J) * P) (J * J), ← mul_assoc, hpow4]
  have h2 : ((J * J) * P * (t • A)).trace = t * (A * (J * J) * P).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm ((J * J) * P) A, ← mul_assoc]
  have h3 : ((t • A) * P * (J * J)).trace = t * (A * (J * J) * P).trace := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have htr : (A * P * (J * J)).trace = ((J * J) * P * A).trace := by
      rw [← Matrix.trace_transpose (A * P * (J * J))]
      simp only [Matrix.transpose_mul, hJ2.eq, hP.eq, hA.eq, mul_assoc]
    rw [htr, Matrix.trace_mul_comm ((J * J) * P) A, ← mul_assoc]
  have h4 : ((t • A) * P * (t • A)).trace = t ^ 2 * (A * A * P).trace := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      Matrix.trace_mul_comm (A * P) A, ← Matrix.mul_assoc]
    ring
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, h1, h2, h3, h4]
  ring

theorem p_trace_nonneg {J P A : Mat m} (hJ : J.IsSymm) (hP : P.PosSemidef) (hA : A.PosSemidef)
    (t : ℝ) :
    0 ≤ ((J * J + t • A) * P * (J * J + t • A)).trace := by
  let B : Mat m := J * J + t • A
  have hB : B.IsSymm := by
    change (J * J + t • A).transpose = J * J + t • A
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
      hJ.eq, (posSemidef_isSymm hA).eq]
  have hpsd : (B * P * B).PosSemidef := by
    have := hP.conjTranspose_mul_mul_same B
    rwa [isSymm_conjTranspose hB] at this
  exact hpsd.trace_nonneg

theorem rhs_zero_le_rhs {J R P A : Mat m} (hJ : J.IsSymm) (hP : P.PosSemidef) (hA : A.PosSemidef)
    (H : Tensor m) (t : ℝ) :
    quartic J R 0 H + t ^ 2 * constant R 0 A H + 2 * t * mixed J R 0 A H ≤
      quartic J R P H + t ^ 2 * constant R P A H + 2 * t * mixed J R P A H := by
  have hnonneg := p_trace_nonneg hJ hP hA t
  rw [p_trace_identity hJ (posSemidef_isSymm hP) (posSemidef_isSymm hA) t] at hnonneg
  rw [quartic_eq_add_zero J R P H, constant_eq_add_zero R P A H, mixed_eq_add_zero J R P A H]
  linarith

theorem localBound_of_zero {J R P A : Mat m} (hJ : J.IsSymm) (hP : P.PosSemidef)
    (hA : A.PosSemidef) (H : Tensor m) (h0 : LocalBound J R 0 A H) :
    LocalBound J R P A H := by
  intro t ht
  exact (h0 t ht).trans (rhs_zero_le_rhs hJ hP hA H t)

end PReduction

section DiagonalExpansions

variable {m : ℕ}

private theorem sum_move4 {α : Type*} [Fintype α] (g : α → α → α → α → ℝ) :
    (∑ x, ∑ a, ∑ b, ∑ c, g x a b c) = ∑ a, ∑ b, ∑ c, ∑ x, g x a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem gram_diagonal_apply (d : Fin m → ℝ) (H : Tensor m) (hH : Symmetric H) (p q : Fin m) :
    gram (Matrix.diagonal fun i => (d i)⁻¹) H p q =
      ∑ j, ∑ k, H k p j * H k q j / (d j * d k) := by
  unfold gram
  simp only [Matrix.of_apply, Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hH.cyc p j k, hH.swap12 k j q, div_eq_mul_inv, mul_inv]
  ring

theorem diff2_diagonal_apply (d : Fin m → ℝ) (X : Mat m) (i j : Fin m) :
    diff2 (Matrix.diagonal d) X i j = (d i + d j) * X i j := by
  unfold diff2
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

theorem diff4_diagonal_apply (d : Fin m → ℝ) (X : Mat m) (i j : Fin m) :
    diff4 (Matrix.diagonal d) X i j =
      (d i ^ 3 + d i ^ 2 * d j + d i * d j ^ 2 + d j ^ 3) * X i j := by
  unfold diff4
  rw [Matrix.diagonal_mul_diagonal, diff2_diagonal_apply, diff2_diagonal_apply]
  ring

theorem dirichlet_diagonal (d : Fin m → ℝ) (H W : Tensor m) :
    dirichlet (Matrix.diagonal fun i => (d i)⁻¹) H W =
      ∑ k, (d k)⁻¹ * (W k * H k).trace := by
  unfold dirichlet
  simp [Matrix.diagonal_apply]

theorem quartic_diagonal_zero (d : Fin m → ℝ) (H : Tensor m) (hH : Symmetric H) :
    quartic (Matrix.diagonal d) (Matrix.diagonal fun i => (d i)⁻¹) 0 H =
      ∑ i, ∑ j, ∑ k, Mixed.fourth (d i) (d j) (d k) * H k i j ^ 2 := by
  unfold quartic
  rw [zero_add, Matrix.diagonal_pow, dirichlet_diagonal]
  have h1 : (Matrix.diagonal (d ^ 4) * gram (Matrix.diagonal fun i => (d i)⁻¹) H).trace =
      ∑ i, ∑ j, ∑ k, (d i ^ 4 / (d j * d k)) * H k i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Pi.pow_apply,
      gram_diagonal_apply d H hH]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h2 : (∑ k, (d k)⁻¹ * (diff4 (Matrix.diagonal d) (H k) * H k).trace) =
      ∑ i, ∑ j, ∑ k,
        ((d i ^ 3 + d i ^ 2 * d j + d i * d j ^ 2 + d j ^ 3) / d k) * H k i j ^ 2 := by
    have hstep : (∑ k, (d k)⁻¹ * (diff4 (Matrix.diagonal d) (H k) * H k).trace) =
        ∑ k, ∑ i, ∑ j,
          ((d i ^ 3 + d i ^ 2 * d j + d i * d j ^ 2 + d j ^ 3) / d k) * H k i j ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, diff4_diagonal_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hH.1 j i k, div_eq_mul_inv]
      ring
    rw [hstep, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Mixed.fourth
  ring

theorem energy_diagonal (d : Fin m → ℝ) (H : Tensor m) (hH : Symmetric H) :
    energy (Matrix.diagonal d) H =
      ∑ i, ∑ j, ∑ k, (d j + d k) ^ 2 * H k i j ^ 2 := by
  unfold energy
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, diff2_diagonal_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hH.cyc i j k, hH.cyc' i j k]
  ring

theorem constant_diagonal_zero_of_isSymm (d : Fin m → ℝ) (A : Mat m) (hA : A.IsSymm)
    (H : Tensor m) (hH : Symmetric H) :
    constant (Matrix.diagonal fun i => (d i)⁻¹) 0 A H =
      ∑ i, ∑ j, ∑ k, (A * H k) i j ^ 2 / (d j * d k) := by
  unfold constant
  rw [zero_add]
  have lhs_eq : (A * A * gram (Matrix.diagonal fun i => (d i)⁻¹) H).trace =
      ∑ p, ∑ q, ∑ i, ∑ j, ∑ k,
        A i p * A i q * (H k q j * H k p j / (d j * d k)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gram_diagonal_apply d H hH]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hAip : A p i = A i p := by simpa using congr_arg (fun X : Mat m => X i p) hA.eq
    rw [hAip, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  have rhs_eq : (∑ i, ∑ j, ∑ k, (A * H k) i j ^ 2 / (d j * d k)) =
      ∑ i, ∑ j, ∑ k, ∑ p, ∑ q,
        A i p * A i q * (H k q j * H k p j / (d j * d k)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_apply, sq, div_eq_mul_inv]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [lhs_eq, rhs_eq]
  have hmove : (∑ p, ∑ q, ∑ i, ∑ j, ∑ k,
      A i p * A i q * (H k q j * H k p j / (d j * d k))) =
      ∑ p, ∑ i, ∑ j, ∑ k, ∑ q,
        A i p * A i q * (H k q j * H k p j / (d j * d k)) :=
    Finset.sum_congr rfl fun p _ =>
      sum_move4 (fun q i j k => A i p * A i q * (H k q j * H k p j / (d j * d k)))
  rw [hmove]
  exact sum_move4 (fun p i j k => ∑ q, A i p * A i q * (H k q j * H k p j / (d j * d k)))

theorem constant_diagonal_zero (d : Fin m → ℝ) (A : Mat m) (hA : A.PosSemidef)
    (H : Tensor m) (hH : Symmetric H) :
    constant (Matrix.diagonal fun i => (d i)⁻¹) 0 A H =
      ∑ i, ∑ j, ∑ k, (A * H k) i j ^ 2 / (d j * d k) :=
  constant_diagonal_zero_of_isSymm d A (posSemidef_isSymm hA) H hH

theorem z_eq_sum (A : Mat m) (H : Tensor m) (hH : Symmetric H) :
    z A H = ∑ i, ∑ j, ∑ k, (A * H k) i j * H k i j := by
  unfold z
  have hstep : (∑ k, (A * H k * H k).trace) =
      ∑ k, ∑ i, ∑ j, (A * H k) i j * H k i j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hH.1 j i k]
  rw [hstep, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem mixed_diagonal_zero_unaveraged_of_isSymm (d : Fin m → ℝ) (hd : ∀ i, 0 < d i)
    (A : Mat m) (hA : A.IsSymm) (H : Tensor m) (hH : Symmetric H) :
    mixed (Matrix.diagonal d) (Matrix.diagonal fun i => (d i)⁻¹) 0 A H =
      ∑ i, ∑ j, ∑ k,
        (A * H k) i j * H k i j * (d i ^ 2 + d j * (d i + d j)) / (d j * d k) := by
  unfold mixed
  rw [zero_add, Matrix.diagonal_mul_diagonal, dirichlet_diagonal]
  have h1 : (A * Matrix.diagonal (fun i => d i * d i) *
      gram (Matrix.diagonal fun i => (d i)⁻¹) H).trace =
      ∑ i, ∑ j, ∑ k, (A * H k) i j * H k i j * d i ^ 2 / (d j * d k) := by
    have lhs1 : (A * Matrix.diagonal (fun i => d i * d i) *
        gram (Matrix.diagonal fun i => (d i)⁻¹) H).trace =
        ∑ p, ∑ i, ∑ j, ∑ k,
          A i p * H k p j * H k i j * d i ^ 2 / (d j * d k) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mul_diagonal, gram_diagonal_apply d H hH]
      have hApi : A p i = A i p := by simpa using congr_arg (fun X : Mat m => X i p) hA.eq
      rw [hApi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have rhs1 : (∑ i, ∑ j, ∑ k, (A * H k) i j * H k i j * d i ^ 2 / (d j * d k)) =
        ∑ i, ∑ j, ∑ k, ∑ p,
          A i p * H k p j * H k i j * d i ^ 2 / (d j * d k) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_apply, div_eq_mul_inv, Finset.sum_mul]
    rw [lhs1, rhs1]
    exact sum_move4 (fun p i j k => A i p * H k p j * H k i j * d i ^ 2 / (d j * d k))
  have h2 : (∑ k, (d k)⁻¹ * (A * diff2 (Matrix.diagonal d) (H k) * H k).trace) =
      ∑ i, ∑ j, ∑ k, (A * H k) i j * H k i j * (d i + d j) / d k := by
    have lhs2 : (∑ k, (d k)⁻¹ * (A * diff2 (Matrix.diagonal d) (H k) * H k).trace) =
        ∑ k, ∑ p, ∑ j, ∑ i,
          A i p * H k p j * H k i j * (d i + d j) / d k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, diff2_diagonal_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hApi : A p i = A i p := by simpa using congr_arg (fun X : Mat m => X i p) hA.eq
      rw [hApi, hH.1 j p k, div_eq_mul_inv]
      ring
    have rhs2 : (∑ i, ∑ j, ∑ k, (A * H k) i j * H k i j * (d i + d j) / d k) =
        ∑ i, ∑ j, ∑ k, ∑ p,
          A i p * H k p j * H k i j * (d i + d j) / d k := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_apply, div_eq_mul_inv, Finset.sum_mul]
    rw [lhs2, rhs2]
    have stepA : (∑ k, ∑ p, ∑ j, ∑ i, A i p * H k p j * H k i j * (d i + d j) / d k) =
        ∑ k, ∑ i, ∑ j, ∑ p, A i p * H k p j * H k i j * (d i + d j) / d k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have s1 : (∑ p, ∑ j, ∑ i, A i p * H k p j * H k i j * (d i + d j) / d k) =
          ∑ p, ∑ i, ∑ j, A i p * H k p j * H k i j * (d i + d j) / d k :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
      rw [s1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [stepA, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hdj : d j ≠ 0 := (hd j).ne'
  have hdk : d k ≠ 0 := (hd k).ne'
  field_simp

theorem mixed_diagonal_zero_unaveraged (d : Fin m → ℝ) (hd : ∀ i, 0 < d i)
    (A : Mat m) (hA : A.PosSemidef) (H : Tensor m) (hH : Symmetric H) :
    mixed (Matrix.diagonal d) (Matrix.diagonal fun i => (d i)⁻¹) 0 A H =
      ∑ i, ∑ j, ∑ k,
        (A * H k) i j * H k i j * (d i ^ 2 + d j * (d i + d j)) / (d j * d k) :=
  mixed_diagonal_zero_unaveraged_of_isSymm d hd A (posSemidef_isSymm hA) H hH

theorem mixed_diagonal_zero_of_isSymm (d : Fin m → ℝ) (hd : ∀ i, 0 < d i)
    (A : Mat m) (hA : A.IsSymm) (H : Tensor m) (hH : Symmetric H) :
    mixed (Matrix.diagonal d) (Matrix.diagonal fun i => (d i)⁻¹) 0 A H =
      ∑ i, ∑ j, ∑ k,
        (A * H k) i j * H k i j *
          (d i ^ 2 + d i * (d j + d k) / 2 + (d j ^ 2 + d k ^ 2) / 2) / (d j * d k) := by
  rw [mixed_diagonal_zero_unaveraged_of_isSymm d hd A hA H hH]
  refine Finset.sum_congr rfl fun i _ => ?_
  let S₁ := ∑ j, ∑ k,
    (A * H k) i j * H k i j * (d i ^ 2 + d j * (d i + d j)) / (d j * d k)
  let S₂ := ∑ j, ∑ k,
    (A * H k) i j * H k i j * (d i ^ 2 + d k * (d i + d k)) / (d j * d k)
  have hswap : S₁ = S₂ := by
    dsimp only [S₁, S₂]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hH.mul_swap A i k j, hH.2 i k j, mul_comm (d k) (d j)]
  have hhalf : S₁ = (S₁ + S₂) / 2 := by linarith
  change S₁ = _
  rw [hhalf]
  dsimp only [S₁, S₂]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem mixed_diagonal_zero (d : Fin m → ℝ) (hd : ∀ i, 0 < d i)
    (A : Mat m) (hA : A.PosSemidef) (H : Tensor m) (hH : Symmetric H) :
    mixed (Matrix.diagonal d) (Matrix.diagonal fun i => (d i)⁻¹) 0 A H =
      ∑ i, ∑ j, ∑ k,
        (A * H k) i j * H k i j *
          (d i ^ 2 + d i * (d j + d k) / 2 + (d j ^ 2 + d k ^ 2) / 2) / (d j * d k) :=
  mixed_diagonal_zero_of_isSymm d hd A (posSemidef_isSymm hA) H hH

end DiagonalExpansions

section Assembly

theorem diagonalBound_of_scalar
    (hscalar : ∀ {m : ℕ} (d : Fin m → ℝ), (∀ i, 0 < d i) → ∀ A : Mat m,
      A.PosSemidef → ∀ H : Tensor m, Symmetric H → ∀ t : ℝ, 0 ≤ t →
        19 / 16 * (∑ i, ∑ j, ∑ k, (d j + d k) ^ 2 * H k i j ^ 2) +
          7 * t * (∑ i, ∑ j, ∑ k, (A * H k) i j * H k i j) ≤
          (∑ i, ∑ j, ∑ k, Mixed.fourth (d i) (d j) (d k) * H k i j ^ 2) +
          t ^ 2 * (∑ i, ∑ j, ∑ k, (A * H k) i j ^ 2 / (d j * d k)) +
          2 * t * (∑ i, ∑ j, ∑ k,
            (A * H k) i j * H k i j *
              (d i ^ 2 + d i * (d j + d k) / 2 + (d j ^ 2 + d k ^ 2) / 2) / (d j * d k))) :
    DiagonalBound := by
  intro m d hd P A hP hA H hH
  have hJ : (Matrix.diagonal d).IsSymm := Matrix.isSymm_diagonal d
  refine localBound_of_zero hJ hP hA H ?_
  intro t ht
  rw [energy_diagonal d H hH, z_eq_sum A H hH, quartic_diagonal_zero d H hH,
    constant_diagonal_zero d A hA H hH, mixed_diagonal_zero d hd A hA H hH]
  exact hscalar d hd A hA H hH t ht

theorem diagonalBound : DiagonalBound := by
  apply diagonalBound_of_scalar
  intro m d hd A hA H hH t ht
  simpa only [Mixed.mid, mul_div_assoc] using diagonal_tensor_estimate d hd hA hH t ht

end Assembly

end Tests

end SharpSlicing

end
