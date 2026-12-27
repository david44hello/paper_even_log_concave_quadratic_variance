-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions
public import SharpSlicing.Transport
public import SharpSlicing.ChaosWeights

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Matrix
open scoped Topology Matrix

namespace SharpSlicing

variable {n : ℕ}

/-! ### Frobenius norm, trace Cauchy–Schwarz, and positive semidefinite trace pairing -/

theorem frobSq_nonneg (X : Mat n) : 0 ≤ frobSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem trace_transpose_mul (X Y : Mat n) :
    (Xᵀ * Y).trace = ∑ i, ∑ j, X i j * Y i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem trace_transpose_mul_self (X : Mat n) : (Xᵀ * X).trace = frobSq X := by
  rw [trace_transpose_mul]
  simp only [frobSq, sq]

theorem trace_mul_eq_sum_of_isSymm {X : Mat n} (hX : X.IsSymm) (Y : Mat n) :
    (X * Y).trace = ∑ i, ∑ j, X i j * Y i j := by
  rw [← trace_transpose_mul X Y, hX.eq]

theorem trace_mul_self_eq_frobSq {X : Mat n} (hX : X.IsSymm) :
    (X * X).trace = frobSq X := by
  rw [← trace_transpose_mul_self X, hX.eq]

theorem trace_sq_eq_frobSq {X : Mat n} (hX : X.IsSymm) :
    (X ^ 2).trace = frobSq X := by
  rw [sq, trace_mul_self_eq_frobSq hX]

/-- Cauchy–Schwarz inequality for matrix trace and Frobenius norm squared. -/
theorem trace_mul_sq_le_frobSq (X Y : Mat n) :
    (X * Y).trace ^ 2 ≤ frobSq X * frobSq Y := by
  have htr : (X * Y).trace = ∑ p : Fin n × Fin n, X p.1 p.2 * Y p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  have hX : frobSq X = ∑ p : Fin n × Fin n, X p.1 p.2 ^ 2 := by
    simp only [frobSq, Fintype.sum_prod_type]
  have hY : frobSq Y = ∑ p : Fin n × Fin n, Y p.2 p.1 ^ 2 := by
    simp only [frobSq, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [htr, hX, hY]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin n × Fin n => X p.1 p.2) (fun p : Fin n × Fin n => Y p.2 p.1)

/-- Trace Cauchy–Schwarz inequality for symmetric matrices. -/
theorem trace_mul_sq_le {X Y : Mat n} (hX : X.IsSymm) (hY : Y.IsSymm) :
    (X * Y).trace ^ 2 ≤ (X * X).trace * (Y * Y).trace := by
  rw [trace_mul_self_eq_frobSq hX, trace_mul_self_eq_frobSq hY]
  exact trace_mul_sq_le_frobSq X Y

theorem posSemidef_isSymm {P : Mat n} (hP : P.PosSemidef) : P.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hP.isHermitian

/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef {P Q : Mat n}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace := by
  let U : Mat n := hP.isHermitian.eigenvectorUnitary
  let D : Mat n := Matrix.diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues)
  have hspec : P = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hP.isHermitian.spectral_theorem
  have htr : (P * Q).trace = (D * (Uᴴ * Q * U)).trace := by
    calc
      (P * Q).trace = (U * (D * Uᴴ * Q)).trace := by
        rw [hspec]
        simp only [Matrix.mul_assoc]
      _ = ((D * Uᴴ * Q) * U).trace := Matrix.trace_mul_comm U (D * Uᴴ * Q)
      _ = (D * (Uᴴ * Q * U)).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  have hQ' : (Uᴴ * Q * U).PosSemidef := hQ.conjTranspose_mul_mul_same U
  simp only [Matrix.trace, Matrix.diag, D, Matrix.diagonal_mul, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hP.eigenvalues_nonneg i) hQ'.diag_nonneg

/-! ### Termwise positive semidefiniteness of the Hermite chaos matrix series -/

theorem chaos_posSemidef_A {H : ℕ → Mat n} {A : Mat n}
    (hH : ∀ i, (H i).PosSemidef) (hA : HasSum H A) : A.PosSemidef :=
  PosSemidef.of_hasSum hA hH

theorem chaos_posSemidef_Z {H : ℕ → Mat n} {Z : Mat n}
    (hH : ∀ i, (H i).PosSemidef) (hZ : HasSum (fun i : ℕ => (i : ℝ) • H i) Z) : Z.PosSemidef :=
  PosSemidef.of_hasSum hZ fun i => (hH i).smul (Nat.cast_nonneg i)

theorem chaos_posSemidef_C {H : ℕ → Mat n} {C : Mat n}
    (hH : ∀ i, (H i).PosSemidef)
    (hC : HasSum (fun i : ℕ => ((i : ℝ) + 1)⁻¹ • H i) C) : C.PosSemidef :=
  PosSemidef.of_hasSum hC fun i =>
    (hH i).smul (inv_nonneg.mpr (add_nonneg (Nat.cast_nonneg i) zero_le_one))

theorem chaos_posSemidef_B {H : ℕ → Mat n} {B : Mat n}
    (hH : ∀ i, (H i).PosSemidef)
    (hB : HasSum (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹ • H i) B) : B.PosSemidef :=
  PosSemidef.of_hasSum hB fun i => (hH i).smul (inv_nonneg.mpr (sq_nonneg _))

theorem chaos_posSemidef_sub_AC {H : ℕ → Mat n} {A C : Mat n}
    (hH : ∀ i, (H i).PosSemidef)
    (hA : HasSum H A)
    (hC : HasSum (fun i : ℕ => ((i : ℝ) + 1)⁻¹ • H i) C) : (A - C).PosSemidef := by
  refine PosSemidef.of_hasSum (hA.sub hC) fun i => ?_
  have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hsc : (1 : ℝ) - ((i : ℝ) + 1)⁻¹ = (i : ℝ) / ((i : ℝ) + 1) := by
    field_simp
    ring
  have hrew : H i - ((i : ℝ) + 1)⁻¹ • H i = ((i : ℝ) / ((i : ℝ) + 1)) • H i := by
    calc
      H i - ((i : ℝ) + 1)⁻¹ • H i = ((1 : ℝ) - ((i : ℝ) + 1)⁻¹) • H i := by
        rw [sub_smul, one_smul]
      _ = ((i : ℝ) / ((i : ℝ) + 1)) • H i := by rw [hsc]
  rw [hrew]
  exact (hH i).smul (div_nonneg (Nat.cast_nonneg i) hpos.le)

theorem chaos_posSemidef_sub_CB {H : ℕ → Mat n} {B C : Mat n}
    (hH : ∀ i, (H i).PosSemidef)
    (hC : HasSum (fun i : ℕ => ((i : ℝ) + 1)⁻¹ • H i) C)
    (hB : HasSum (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹ • H i) B) : (C - B).PosSemidef := by
  refine PosSemidef.of_hasSum (hC.sub hB) fun i => ?_
  have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hsc : ((i : ℝ) + 1)⁻¹ - (((i : ℝ) + 1) ^ 2)⁻¹ = (i : ℝ) / ((i : ℝ) + 1) ^ 2 := by
    field_simp
    ring
  rw [← sub_smul, hsc]
  exact (hH i).smul (div_nonneg (Nat.cast_nonneg i) (sq_nonneg _))

/-- Termwise PSD bound `(A - B) - 4(C - B) ⪰ 0` using vanishing of odd chaos degrees. -/
theorem chaos_posSemidef_even_comparison {H : ℕ → Mat n} {A B C : Mat n}
    (hH : ∀ i, (H i).PosSemidef)
    (hodd : ∀ i, Odd i → H i = 0)
    (hA : HasSum H A)
    (hC : HasSum (fun i : ℕ => ((i : ℝ) + 1)⁻¹ • H i) C)
    (hB : HasSum (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹ • H i) B) :
    ((A - B) - (4 : ℝ) • (C - B)).PosSemidef := by
  have hsum :
      HasSum (fun i =>
        (H i - (((i : ℝ) + 1) ^ 2)⁻¹ • H i) -
          (4 : ℝ) • (((i : ℝ) + 1)⁻¹ • H i - (((i : ℝ) + 1) ^ 2)⁻¹ • H i))
        ((A - B) - (4 : ℝ) • (C - B)) :=
    (hA.sub hB).sub ((hC.sub hB).const_smul (4 : ℝ))
  refine PosSemidef.of_hasSum hsum fun i => ?_
  have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hsc :
      (1 : ℝ) - (((i : ℝ) + 1) ^ 2)⁻¹ -
        (4 : ℝ) * (((i : ℝ) + 1)⁻¹ - (((i : ℝ) + 1) ^ 2)⁻¹) =
      ((i : ℝ) * ((i : ℝ) - 2)) / ((i : ℝ) + 1) ^ 2 := by
    field_simp
    ring
  have hrew :
      (H i - (((i : ℝ) + 1) ^ 2)⁻¹ • H i) -
        (4 : ℝ) • (((i : ℝ) + 1)⁻¹ • H i - (((i : ℝ) + 1) ^ 2)⁻¹ • H i) =
      (((i : ℝ) * ((i : ℝ) - 2)) / ((i : ℝ) + 1) ^ 2) • H i := by
    calc
      (H i - (((i : ℝ) + 1) ^ 2)⁻¹ • H i) -
          (4 : ℝ) • (((i : ℝ) + 1)⁻¹ • H i - (((i : ℝ) + 1) ^ 2)⁻¹ • H i)
        = ((1 : ℝ) - (((i : ℝ) + 1) ^ 2)⁻¹) • H i -
            ((4 : ℝ) * (((i : ℝ) + 1)⁻¹ - (((i : ℝ) + 1) ^ 2)⁻¹)) • H i := by
          rw [sub_smul (1 : ℝ), one_smul, ← smul_smul, sub_smul ((i : ℝ) + 1)⁻¹]
      _ = ((1 : ℝ) - (((i : ℝ) + 1) ^ 2)⁻¹ -
            (4 : ℝ) * (((i : ℝ) + 1)⁻¹ - (((i : ℝ) + 1) ^ 2)⁻¹)) • H i := by
          rw [← sub_smul]
      _ = (((i : ℝ) * ((i : ℝ) - 2)) / ((i : ℝ) + 1) ^ 2) • H i := by
          rw [hsc]
  rw [hrew]
  by_cases hi0 : i = 0
  · simp [hi0, PosSemidef.zero]
  · by_cases hi1 : i = 1
    · simp [hi1, hodd 1 odd_one, PosSemidef.zero]
    · have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 2 ≤ i by omega)
      have hcoef : 0 ≤ ((i : ℝ) * ((i : ℝ) - 2)) / ((i : ℝ) + 1) ^ 2 :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
      exact (hH i).smul hcoef

theorem chaos_posSemidef_even_comparison_nsmul {H : ℕ → Mat n} {A B C : Mat n}
    (hH : ∀ i, (H i).PosSemidef)
    (hodd : ∀ i, Odd i → H i = 0)
    (hA : HasSum H A)
    (hC : HasSum (fun i : ℕ => ((i : ℝ) + 1)⁻¹ • H i) C)
    (hB : HasSum (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹ • H i) B) :
    ((A - B) - 4 • (C - B)).PosSemidef := by
  have heq : (4 : ℕ) • (C - B) = (4 : ℝ) • (C - B) := by
    ext i j
    simp [nsmul_eq_mul]
  rw [heq]
  exact chaos_posSemidef_even_comparison hH hodd hA hC hB

theorem chaos_posSemidef_even_comparison_mul {H : ℕ → Mat n} {A B C : Mat n}
    (hH : ∀ i, (H i).PosSemidef)
    (hodd : ∀ i, Odd i → H i = 0)
    (hA : HasSum H A)
    (hC : HasSum (fun i : ℕ => ((i : ℝ) + 1)⁻¹ • H i) C)
    (hB : HasSum (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹ • H i) B) :
    ((A - B) - 4 * (C - B)).PosSemidef := by
  have heq : (4 : Mat n) * (C - B) = (4 : ℕ) • (C - B) := by
    have h4 : (4 : Mat n) = ((4 : ℕ) : Mat n) := by norm_num
    rw [h4, ← nsmul_eq_mul]
  rw [heq]
  exact chaos_posSemidef_even_comparison_nsmul hH hodd hA hC hB

/-! ### Scalar series `HasSum` derivations for masses `m_i = i * tr(A * H i)` -/

theorem chaos_hasSum_z {H : ℕ → Mat n} (A : Mat n) {Z : Mat n}
    (hZ : HasSum (fun i : ℕ => (i : ℝ) • H i) Z) :
    HasSum (fun i : ℕ => (i : ℝ) * (A * H i).trace) (A * Z).trace := by
  have h := (hZ.mul_left A).matrix_trace
  refine h.congr_fun fun i => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem chaos_hasSum_p {H : ℕ → Mat n} {A C : Mat n}
    (hA : HasSum H A)
    (hC : HasSum (fun i : ℕ => ((i : ℝ) + 1)⁻¹ • H i) C) :
    HasSum (fun i : ℕ => ((i : ℝ) * (A * H i).trace) / ((i : ℝ) + 1)) (A * (A - C)).trace := by
  have h := ((hA.sub hC).mul_left A).matrix_trace
  refine h.congr_fun fun i => ?_
  have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hsc : (1 : ℝ) - ((i : ℝ) + 1)⁻¹ = (i : ℝ) / ((i : ℝ) + 1) := by
    field_simp
    ring
  have hrew : H i - ((i : ℝ) + 1)⁻¹ • H i = ((i : ℝ) / ((i : ℝ) + 1)) • H i := by
    calc
      H i - ((i : ℝ) + 1)⁻¹ • H i = ((1 : ℝ) - ((i : ℝ) + 1)⁻¹) • H i := by
        rw [sub_smul, one_smul]
      _ = ((i : ℝ) / ((i : ℝ) + 1)) • H i := by rw [hsc]
  rw [hrew, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, div_mul_eq_mul_div]

theorem chaos_hasSum_q {H : ℕ → Mat n} (A : Mat n) {B C : Mat n}
    (hC : HasSum (fun i : ℕ => ((i : ℝ) + 1)⁻¹ • H i) C)
    (hB : HasSum (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹ • H i) B) :
    HasSum (fun i : ℕ => ((i : ℝ) * (A * H i).trace) / ((i : ℝ) + 1) ^ 2) (A * (C - B)).trace := by
  have h := ((hC.sub hB).mul_left A).matrix_trace
  refine h.congr_fun fun i => ?_
  have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hsc : ((i : ℝ) + 1)⁻¹ - (((i : ℝ) + 1) ^ 2)⁻¹ = (i : ℝ) / ((i : ℝ) + 1) ^ 2 := by
    field_simp
    ring
  rw [← sub_smul, hsc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, div_mul_eq_mul_div]

/-! ### Section 3 inequalities (`eq:pq`) -/

/-- The scalar weight inequalities `0 ≤ p`, `0 ≤ q`, `3p ≤ z`, `p² ≤ qz` derived from the matrix
series via `SharpSlicing.chaos_weights`. -/
theorem chaos_series_weights {A B C Z : Mat n} {H : ℕ → Mat n}
    (hH : ∀ i, (H i).PosSemidef)
    (hodd : ∀ i, Odd i → H i = 0)
    (hA : HasSum H A)
    (hZ : HasSum (fun i : ℕ => (i : ℝ) • H i) Z)
    (hC : HasSum (fun i : ℕ => ((i : ℝ) + 1)⁻¹ • H i) C)
    (hB : HasSum (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹ • H i) B) :
    let p := (A * (A - C)).trace
    let q := (A * (C - B)).trace
    let z := (A * Z).trace
    0 ≤ p ∧ 0 ≤ q ∧ 3 * p ≤ z ∧ p ^ 2 ≤ q * z := by
  have hA_psd : A.PosSemidef := chaos_posSemidef_A hH hA
  refine chaos_weights (m := fun i => (i : ℝ) * (A * H i).trace) ?_ ?_ ?_
    (chaos_hasSum_z A hZ) (chaos_hasSum_p hA hC) (chaos_hasSum_q A hC hB)
  · intro i
    exact mul_nonneg (Nat.cast_nonneg i) (trace_mul_nonneg_of_posSemidef hA_psd (hH i))
  · simp
  · simp [hodd 1 odd_one]

theorem chaos_one_sub_p_le_sqrt_of_isSymm {A C : Mat n}
    (hAsym : A.IsSymm) (hCsym : C.IsSymm) (htrA : (A * A).trace = 1) :
    1 - (A * (A - C)).trace ≤ Real.sqrt (C * C).trace := by
  have h1p : 1 - (A * (A - C)).trace = (A * C).trace := by
    rw [mul_sub, Matrix.trace_sub, htrA]
    ring
  rw [h1p]
  have hcs : (A * C).trace ^ 2 ≤ (C * C).trace := by
    have h := trace_mul_sq_le hAsym hCsym
    rwa [htrA, one_mul] at h
  calc
    (A * C).trace ≤ |(A * C).trace| := le_abs_self _
    _ = Real.sqrt ((A * C).trace ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (C * C).trace := Real.sqrt_le_sqrt hcs

theorem chaos_q_sq_le_frobSq_of_isSymm {A B C : Mat n}
    (hAsym : A.IsSymm) (htrA : (A * A).trace = 1) :
    (A * (C - B)).trace ^ 2 ≤ frobSq (C - B) := by
  have h := trace_mul_sq_le_frobSq A (C - B)
  rwa [← trace_mul_self_eq_frobSq hAsym, htrA, one_mul] at h

theorem chaos_four_frobSq_le_trace {A B C : Mat n} {H : ℕ → Mat n}
    (hH : ∀ i, (H i).PosSemidef)
    (hodd : ∀ i, Odd i → H i = 0)
    (hA : HasSum H A)
    (hC : HasSum (fun i : ℕ => ((i : ℝ) + 1)⁻¹ • H i) C)
    (hB : HasSum (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹ • H i) B) :
    4 * frobSq (C - B) ≤ ((C - B) * (A - B)).trace := by
  have hCB : (C - B).PosSemidef := chaos_posSemidef_sub_CB hH hC hB
  have hAB4CB : ((A - B) - (4 : ℝ) • (C - B)).PosSemidef :=
    chaos_posSemidef_even_comparison hH hodd hA hC hB
  have htr_nonneg : 0 ≤ ((C - B) * ((A - B) - (4 : ℝ) • (C - B))).trace :=
    trace_mul_nonneg_of_posSemidef hCB hAB4CB
  have hexp :
      ((C - B) * ((A - B) - (4 : ℝ) • (C - B))).trace =
        ((C - B) * (A - B)).trace - 4 * frobSq (C - B) := by
    rw [mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      trace_mul_self_eq_frobSq (posSemidef_isSymm hCB)]
  linarith

/-- Section 3 inequalities `eq:pq` for the even Hermite chaos expansion of symmetric fields. -/
theorem chaos_order {A B C Z : Mat n} {H : ℕ → Mat n}
    (hH : ∀ i, (H i).PosSemidef)
    (hodd : ∀ i, Odd i → H i = 0)
    (hA : HasSum H A)
    (hZ : HasSum (fun i : ℕ => (i : ℝ) • H i) Z)
    (hC : HasSum (fun i : ℕ => ((i : ℝ) + 1)⁻¹ • H i) C)
    (hB : HasSum (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹ • H i) B)
    (htrA : (A * A).trace = 1) :
    let p := (A * (A - C)).trace
    let q := (A * (C - B)).trace
    let z := (A * Z).trace
    0 ≤ p ∧
      0 ≤ q ∧
      3 * p ≤ z ∧
      p ^ 2 ≤ q * z ∧
      1 - p ≤ Real.sqrt (C * C).trace ∧
      q ^ 2 ≤ frobSq (C - B) ∧
      4 * frobSq (C - B) ≤ ((C - B) * (A - B)).trace := by
  obtain ⟨hp0, hq0, h3p, hp2⟩ := chaos_series_weights hH hodd hA hZ hC hB
  have hAsym : A.IsSymm := posSemidef_isSymm (chaos_posSemidef_A hH hA)
  have hCsym : C.IsSymm := posSemidef_isSymm (chaos_posSemidef_C hH hC)
  exact ⟨hp0, hq0, h3p, hp2,
    chaos_one_sub_p_le_sqrt_of_isSymm hAsym hCsym htrA,
    chaos_q_sq_le_frobSq_of_isSymm hAsym htrA,
    chaos_four_frobSq_le_trace hH hodd hA hC hB⟩

/-- Variant of `chaos_order` phrased with `^ 2` for `A ^ 2` and `C ^ 2`. -/
theorem chaos_order_pow {A B C Z : Mat n} {H : ℕ → Mat n}
    (hH : ∀ i, (H i).PosSemidef)
    (hodd : ∀ i, Odd i → H i = 0)
    (hA : HasSum H A)
    (hZ : HasSum (fun i : ℕ => (i : ℝ) • H i) Z)
    (hC : HasSum (fun i : ℕ => ((i : ℝ) + 1)⁻¹ • H i) C)
    (hB : HasSum (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹ • H i) B)
    (htrA : (A ^ 2).trace = 1) :
    let p := (A * (A - C)).trace
    let q := (A * (C - B)).trace
    let z := (A * Z).trace
    0 ≤ p ∧
      0 ≤ q ∧
      3 * p ≤ z ∧
      p ^ 2 ≤ q * z ∧
      1 - p ≤ Real.sqrt (C ^ 2).trace ∧
      q ^ 2 ≤ frobSq (C - B) ∧
      4 * frobSq (C - B) ≤ ((C - B) * (A - B)).trace := by
  simpa only [sq] using chaos_order hH hodd hA hZ hC hB (by simpa only [sq] using htrA)

/-- Variant of `chaos_order` phrased with `frobSq A = 1` and `Real.sqrt (frobSq C)`. -/
theorem chaos_order_frobSq {A B C Z : Mat n} {H : ℕ → Mat n}
    (hH : ∀ i, (H i).PosSemidef)
    (hodd : ∀ i, Odd i → H i = 0)
    (hA : HasSum H A)
    (hZ : HasSum (fun i : ℕ => (i : ℝ) • H i) Z)
    (hC : HasSum (fun i : ℕ => ((i : ℝ) + 1)⁻¹ • H i) C)
    (hB : HasSum (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹ • H i) B)
    (hfrobA : frobSq A = 1) :
    let p := (A * (A - C)).trace
    let q := (A * (C - B)).trace
    let z := (A * Z).trace
    0 ≤ p ∧
      0 ≤ q ∧
      3 * p ≤ z ∧
      p ^ 2 ≤ q * z ∧
      1 - p ≤ Real.sqrt (frobSq C) ∧
      q ^ 2 ≤ frobSq (C - B) ∧
      4 * frobSq (C - B) ≤ ((C - B) * (A - B)).trace := by
  have hAsym : A.IsSymm := posSemidef_isSymm (chaos_posSemidef_A hH hA)
  have hCsym : C.IsSymm := posSemidef_isSymm (chaos_posSemidef_C hH hC)
  have htrA : (A * A).trace = 1 := by rwa [trace_mul_self_eq_frobSq hAsym]
  rw [← trace_mul_self_eq_frobSq hCsym]
  exact chaos_order hH hodd hA hZ hC hB htrA

end SharpSlicing

end
