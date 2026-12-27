-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Gaussian

@[expose] public section
noncomputable section

namespace SharpSlicing.JacobiChaos

open MeasureTheory Tests Gaussian

variable {n : ℕ} {P : ℕ → Scalar n → Scalar n} {J U V : Tests.Field n}

/-- Apply P k to each matrix entry. For the canonical family this is the
degree-k projection. -/
def projected (P : ℕ → Scalar n → Scalar n) (J : Tests.Field n) (k : ℕ) : Tests.Field n :=
  fun x => Matrix.of fun i j => P k (fun y => J y i j) x

/-- For the canonical family this is Aₖ of Section 3. The square is a matrix product. -/
def coefficient (P : ℕ → Scalar n → Scalar n) (J : Tests.Field n) (k : ℕ) : Mat n :=
  Jmean (projected P J k)

theorem projected_entries (hP : Hermite P) (hJ : Entries (normal n) 2 J) (k : ℕ) :
    Entries (normal n) 2 (projected P J k) :=
  fun i j => hP.projection k _ (hJ i j)

theorem projected_symm (P : ℕ → Scalar n → Scalar n) (hs : ∀ x, (J x).IsSymm)
    (k : ℕ) (x : Vec n) : (projected P J k x).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  have he : (fun y => J y j i) = fun y => J y i j := funext fun y => (hs y).apply i j
  simp only [projected, Matrix.of_apply, he]

theorem coefficient_odd (hP : Hermite P) (hJ : Entries (normal n) 2 J)
    (he : ∀ x, J (-x) = J x) (k : ℕ) (hk : Odd k) : coefficient P J k = 0 := by
  have hz (x : Vec n) : projected P J k x = 0 := by
    ext i j
    exact congrFun (hP.even _ (hJ i j) (fun y => by rw [he y]) k hk) x
  ext i j
  simp [coefficient, Jmean, mean, hz]

/- Projected entries are in L², so we need positivity of the mean for L¹
entries of their matrix products, without any uniform bound. -/
private theorem mean_psd_of_integrable (hU : Entries (normal n) 1 U)
    (hp : ∀ x, (U x).PosSemidef) : (mean (normal n) U).PosSemidef := by
  have hs (x : Vec n) := Matrix.isHermitian_iff_isSymm.mp (hp x).isHermitian
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (mean_symm _ hs), ?_⟩
  intro v
  have hi (i j : Fin n) : Integrable (fun x => U x i j * v i * v j) (normal n) :=
    (((memLp_one_iff_integrable.mp (hU i j)).mul_const _).mul_const _)
  have hq : quad (mean (normal n) U) v = ∫ x, quad (U x) v ∂normal n := by
    unfold quad
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => hi i j]
    simp only [integral_mul_const, mean, Matrix.of_apply]
  rw [star_trivial, ← Variance.quad_dot, hq]
  apply integral_nonneg
  intro x
  change 0 ≤ quad (U x) v
  rw [Variance.quad_dot]
  simpa only [star_trivial] using (hp x).dotProduct_mulVec_nonneg v

theorem coefficient_posSemidef (hP : Hermite P) (hJ : Entries (normal n) 2 J)
    (hs : ∀ x, (J x).IsSymm) (k : ℕ) : (coefficient P J k).PosSemidef := by
  have h := projected_entries hP hJ k
  apply mean_psd_of_integrable (h.mul h 1)
  intro x
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, (projected_symm P hs k x).eq]
    using Matrix.posSemidef_self_mul_conjTranspose (projected P J k x)

/-- Expand each entry of a product mean into scalar Gaussian pairings. -/
theorem mean_mul_apply (hU : Entries (normal n) 2 U) (hV : Entries (normal n) 2 V)
    (i j : Fin n) :
    mean (normal n) (fun x => U x * V x) i j =
      ∑ l, Gaussian.inner (fun x => U x i l) (fun x => V x l j) := by
  simp only [mean, Matrix.of_apply, Matrix.mul_apply, Gaussian.inner]
  exact integral_finsetSum _ fun l _ => (hU i l).integrable_mul (hV l j)

theorem resolvent_entries (hP : Hermite P) (hJ : Entries (normal n) 2 J) :
    Entries (normal n) 2 (resolvent J) :=
  fun i j => hP.resolvent_L2 _ (hJ i j)

/-- Self-adjointness moves the resolvent between factors after averaging. -/
theorem right_mean (hP : Hermite P) (hJ : Entries (normal n) 2 J) :
    mean (normal n) (fun x => resolvent J x * J x) =
      mean (normal n) (fun x => J x * resolvent J x) := by
  have hG := resolvent_entries hP hJ
  ext i j
  rw [mean_mul_apply hG hJ, mean_mul_apply hJ hG]
  exact Finset.sum_congr rfl fun l _ => Gaussian.adjoint hP (hJ i l) (hJ l j)

/-- Put the matrix multiplication index outside the sum over derivatives. -/
theorem Zmean_apply (hd : GradL2 (normal n) J) (i j : Fin n) :
    Zmean J i j = ∑ l, Gaussian.energy (fun x => J x i l) (fun x => J x l j) := by
  simp only [Zmean, mean, Matrix.of_apply, squaredJacDerivative, Matrix.sum_apply]
  rw [integral_finsetSum _ fun d _ => memLp_one_iff_integrable.mp
    (((hd d).mul (hd d) 1) i j)]
  unfold Gaussian.energy
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => mean_mul_apply (hd d) (hd d) i j

theorem coefficient_apply (hP : Hermite P) (hJ : Entries (normal n) 2 J) (k : ℕ)
    (i j : Fin n) :
    coefficient P J k i j =
      ∑ l, Gaussian.inner (P k (fun x => J x i l)) (P k (fun x => J x l j)) :=
  mean_mul_apply (projected_entries hP hJ k) (projected_entries hP hJ k) i j

/- Sum the scalar series over the finite matrix multiplication index. This
works for all four multipliers and requires no exchange of infinite sums. -/
private theorem weighted_series (hP : Hermite P) (hJ : Entries (normal n) 2 J)
    (w : ℕ → ℝ) {B : Mat n} (pair : Scalar n → Scalar n → ℝ)
    (hB : ∀ i j, B i j = ∑ l, pair (fun x => J x i l) (fun x => J x l j))
    (hs : ∀ i l j, HasSum (fun k => w k *
        Gaussian.inner (P k (fun x => J x i l)) (P k (fun x => J x l j)))
      (pair (fun x => J x i l) (fun x => J x l j))) :
    HasSum (fun k => w k • coefficient P J k) B := by
  refine Matrix.hasSum_iff.mpr fun i j => ?_
  rw [hB i j]
  simp only [Matrix.smul_apply, smul_eq_mul, coefficient_apply hP hJ, Finset.mul_sum]
  exact hasSum_sum (s := Finset.univ) fun l _ => hs i l j

theorem parseval_series (hP : Hermite P) (hJ : Entries (normal n) 2 J) :
    HasSum (coefficient P J) (Jmean J) := by
  simpa only [one_smul] using
    weighted_series hP hJ (fun _ => 1) (B := Jmean J) Gaussian.inner (mean_mul_apply hJ hJ)
      (fun i l j => by simpa only [one_mul] using hP.parseval _ _ (hJ i l) (hJ l j))

theorem gradient_series (hP : Hermite P) (hJ : ∀ i j, H1 (fun x => J x i j)) :
    HasSum (fun k : ℕ => (k : ℝ) • coefficient P J k) (Zmean J) := by
  have h2 : Entries (normal n) 2 J := fun i j => (hJ i j).square
  have hd : GradL2 (normal n) J := fun d i j => (hJ i j).grad d
  exact weighted_series hP h2 (fun k => k) Gaussian.energy (Zmean_apply hd)
    (fun i l j => hP.gradient _ _ (hJ i l) (hJ l j))

theorem cross_series (hP : Hermite P) (hJ : Entries (normal n) 2 J) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1)⁻¹ • coefficient P J k)
      (mean (normal n) (fun x => J x * resolvent J x)) :=
  weighted_series hP hJ (fun k => ((k : ℝ) + 1)⁻¹)
    (fun u v => Gaussian.inner u (R v)) (mean_mul_apply hJ (resolvent_entries hP hJ))
    (fun i l j => Gaussian.cross_series hP (hJ i l) (hJ l j))

theorem double_series (hP : Hermite P) (hJ : Entries (normal n) 2 J) :
    HasSum (fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹ • coefficient P J k)
      (Jmean (resolvent J)) := by
  have hG := resolvent_entries hP hJ
  exact weighted_series hP hJ (fun k => (((k : ℝ) + 1) ^ 2)⁻¹)
    (fun u v => Gaussian.inner (R u) (R v)) (mean_mul_apply hG hG)
    (fun i l j => Gaussian.double_series hP (hJ i l) (hJ l j))

/-- The four identities of Section 3, equation (chaos). Smoothness is
included in the entrywise H¹ hypothesis. Only the left product mean needs
to be identified with C. -/
theorem expansion (hP : Hermite P) (hs : ∀ x, (J x).IsSymm) (he : ∀ x, J (-x) = J x)
    (hJ : ∀ i j, H1 (fun x => J x i j)) {C : Mat n}
    (hC : mean (normal n) (fun x => J x * resolvent J x) = C) : Tests.Expansion J C := by
  have h2 : Entries (normal n) 2 J := fun i j => (hJ i j).square
  refine ⟨hC, (right_mean hP h2).trans hC, coefficient P J, coefficient_posSemidef hP h2 hs,
    coefficient_odd hP h2 he, parseval_series hP h2, gradient_series hP hJ, ?_,
    double_series hP h2⟩
  rw [← hC]
  exact cross_series hP h2

end SharpSlicing.JacobiChaos

end
