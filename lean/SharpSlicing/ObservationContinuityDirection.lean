-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ObservationContinuityWidth

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open SharpSlicing.Observation
open scoped Topology

namespace SharpSlicing.ObservationContinuity

variable {n k : ℕ} {f : Density n} {a t : ℝ}

/-- Square of a linear measurement in any direction. -/
def direction (v : Vec n) (x : Vec n) := (dotProduct v x)^2

theorem direction_nonneg (v x : Vec n) : 0 ≤ direction v x := sq_nonneg _

theorem direction_integral {g : Density n}
    (hi : ∀ i j, Integrable (fun x => x i * x j * g x)) (v : Vec n) :
    Integrable (fun x => direction v x * g x) ∧
    avg g (direction v) = dotProduct v ((cov g).mulVec v) := by
  let B (i j : Fin n) (x : Vec n) := (v i * v j) * (x i * x j * g x)
  have hb (i j : Fin n) : Integrable (B i j) := (hi i j).const_mul _
  have hs (i : Fin n) : Integrable (fun x => ∑ j, B i j x) :=
    integrable_finsetSum _ fun j _ => hb i j
  have he (x : Vec n) : direction v x * g x = ∑ i, ∑ j, B i j x := by
    rw [direction, dotProduct, sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold B
    ring
  constructor
  · simp_rw [he]
    exact integrable_finsetSum _ fun i _ => hs i
  · simp_rw [avg, he]
    rw [integral_finsetSum _ (fun i _ => hs i)]
    simp only [dotProduct, Matrix.mulVec, cov, Matrix.of_apply, avg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hb i j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold B
    rw [integral_const_mul]
    ring

theorem direction_test (hf : Law f) (v : Vec n) : Test f (direction v) 2 := by
  refine ⟨?_, ?_, (direction_integral hf.int_coord_pair v).1⟩
  · unfold direction dotProduct
    fun_prop
  · intro r _ x
    simp only [direction, dotProduct_smul, smul_eq_mul, mul_pow]

theorem direction_pos (hf : Law f) {v : Vec n} (hv : v ≠ 0) :
    0 < avg f (direction v) := by
  rw [(direction_integral hf.int_coord_pair v).2]
  simpa only [star_trivial] using hf.posDef.dotProduct_mulVec_pos hv

theorem direction_inverse_width (hf : Law f) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a)
    {j : ℕ} (hj : j < k) (v : Vec n) :
    Integrable (fun x => direction v x / residual f t a x ^ j * cond f k t a x) ∧
    avg (cond f k t a) (fun x => direction v x / residual f t a x ^ j) ≤
      (2:ℝ)^(n+k+2) / a^j * avg (cond f k t a) (direction v) :=
  (direction_test hf v).inverse_width (direction_nonneg v) hf ht ha hj

theorem directional_constants (hf : Law f) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      c ≤ avg f (direction v) ∧ avg f (direction v) ≤ C := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hc : IsCompact S := isCompact_sphere _ _
  have hS (v : EuclideanSpace ℝ (Fin n)) : v ∈ S ↔ ‖v‖ = 1 := by
    simp [S]
  have hp (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ S) :
      0 < avg f (direction v) := by
    apply direction_pos hf
    intro he
    have hv0 : v = 0 := by ext i; exact congrFun he i
    simpa [hv0] using (hS v).mp hv
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin n) => avg f (direction v)) := by
    simp_rw [(direction_integral hf.int_coord_pair _).2]
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  by_cases h : S.Nonempty
  · obtain ⟨v,hv,hmin⟩ := hc.exists_isMinOn h hcont.continuousOn
    obtain ⟨w,hw,hmax⟩ := hc.exists_isMaxOn h hcont.continuousOn
    exact ⟨_,_,hp v hv,hp w hw,fun u hu => ⟨hmin ((hS u).mpr hu), hmax ((hS u).mpr hu)⟩⟩
  · exact ⟨1,1,one_pos,one_pos,fun v hv => (h ⟨v,(hS v).mpr hv⟩).elim⟩

/-- The constants are uniform over the Euclidean unit sphere, including
the moving eigenvectors of the conditional covariance. -/
theorem directional_pathbounds (hf : Law f) (hk : 1 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ a : ℝ, 0 < a →
      ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      c * a^k * (min a 1)^(n+2) ≤ N f k t a (direction v) ∧
      N f k t a (direction v) ≤ C * a^k * (1+a)^(n+2) := by
  obtain ⟨c,_,hc,_,hl⟩ := directional_constants (unit_body hf).uniform_law
  obtain ⟨_,C,_,hC,hu⟩ := directional_constants hf
  refine ⟨_,_,mul_pos (lowerFactor_pos hf k 2) hc,mul_pos (upperFactor_pos hf) hC,
    fun t ht a ha v hv => ?_⟩
  have htest := direction_test hf v
  constructor
  · refine le_trans ?_ (htest.N_lower (direction_nonneg _) hf hk ht ha)
    have h := (hl v hv).1
    have hl0 := lowerFactor_pos hf k 2
    gcongr
  · refine le_trans (htest.N_upper (direction_nonneg _) hf hk ht ha) ?_
    have h := (hu v hv).2
    have hu0 := upperFactor_pos hf
    gcongr

theorem cond_coord_int (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a)
    (i j : Fin n) : Integrable (fun x => x i * x j * cond f k t a x) := by
  simp_rw [cond_eq hf hk, ← mul_div_assoc]
  exact ((coord_test hf i j).int_weight hf hk ht ha).div_const _

theorem cov_hermitian (g : Density n) : (cov g).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, cov, Matrix.of_apply, avg, mul_comm]

theorem eigenvalue_eq (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a)
    (i : Fin n) :
    (cov_hermitian (cond f k t a)).eigenvalues i =
      N f k t a (direction ((cov_hermitian (cond f k t a)).eigenvectorBasis i)) /
        N f k t a (fun _ => 1) := by
  rw [← avg_eq hf hk, (direction_integral (cond_coord_int hf hk ht ha) _).2]
  simpa only [star_trivial, RCLike.re_to_real] using
    (cov_hermitian (cond f k t a)).eigenvalues_eq i

theorem eigenvalue_pos (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a)
    (i : Fin n) :
    0 < (cov_hermitian (cond f k t a)).eigenvalues i := by
  obtain ⟨c,C,hc,_,h⟩ := directional_pathbounds hf hk
  let A := cov_hermitian (cond f k t a)
  rw [eigenvalue_eq hf hk ht ha]
  exact div_pos (lt_of_lt_of_le (mul_pos (mul_pos hc (pow_pos ha _))
    (pow_pos (lt_min ha zero_lt_one) _))
    (h t ht a ha _ (A.eigenvectorBasis.orthonormal.1 i)).1) (N_pos hf hk ht ha)

theorem cov_posDef (hf : Law f) (hk : 1 ≤ k) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    (cov (cond f k t a)).PosDef :=
  (cov_hermitian _).posDef_iff_eigenvalues_pos.mpr (eigenvalue_pos hf hk ht ha)

end SharpSlicing.ObservationContinuity

end
