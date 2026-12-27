-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.FieldPair
public import SharpSlicing.Cubic

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Tests
open scoped Matrix
variable {n : ℕ} {J G U : Tests.Field n} {C : Mat n}

local instance normal_center_prob (n : ℕ) : IsProbabilityMeasure (normal n) := by
  unfold normal
  infer_instance

theorem centered_frob (hu : Entries (normal n) ⊤ U) :
    centeredSq (normal n) U =
      (∫ x, frobSq (U x) ∂normal n) - frobSq (mean (normal n) U) := by
  have ht : mean (normal n) (fun x => (U x)ᵀ) = (mean (normal n) U)ᵀ := rfl
  have h := trace_center hu hu.transpose
  rw [ht] at h
  simp only [centeredSq,frob_trace,Matrix.transpose_sub]
  exact h

theorem kernel_frob {J G : Mat n} (hj : J.IsSymm) (hg : G.IsSymm) :
    frobSq (J*G) = (J*J*(G*G)).trace := by
  rw [frob_trace,Matrix.transpose_mul,hj.eq,hg.eq,← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ J]
  simp only [Matrix.mul_assoc]

theorem two_products (hJ : Entries (normal n) ⊤ J) (hG : Entries (normal n) ⊤ G)
    (hj : ∀ x, (J x).IsSymm) (hg : ∀ x, (G x).IsSymm) (hc : C.IsSymm)
    (hmean : mean (normal n) (fun x => J x * G x) = C)
    (h3 : 3 * fluct G / 2 ≤ ∫ x, ((J x - G x) * (G x)^3).trace ∂normal n) :
    let K := ∫ x, frobSq (J x * G x) ∂normal n
    let B := Jmean G
    (C*C).trace ≤ K ∧ K ≤ (Jmean J * B).trace + Real.sqrt (fluct J * fluct G) ∧
    5 * fluct G / 2 ≤ Real.sqrt ((K-(C*C).trace)*fluct G) + ((C-B)*B).trace := by
  have hJG := hJ.mul hG ⊤
  have hw := centered_frob hJG
  rw [hmean,← trace_mul_self_eq_frobSq hc] at hw
  have hnn := centeredSq_nonneg (normal n) (fun x => J x * G x)
  rw [hw] at hnn
  refine ⟨sub_nonneg.mp hnn,?_,?_⟩
  · simp_rw [fun x => kernel_frob (hj x) (hg x)]
    exact trace_upper hJ.square hG.square
  · have hu := trace_upper hJG hG.square
    rw [hw,hmean] at hu
    have hsym (x : Vec n) : (G x * G x).IsSymm := by
      rw [Matrix.IsSymm,Matrix.transpose_mul,(hg x).eq]
    have h4 := center_identity hG.square hsym
    have he (x : Vec n) : ((J x - G x)*G x ^ 3).trace =
        (J x * G x * (G x * G x)).trace - (G x * G x * (G x * G x)).trace := by
      simp only [Matrix.sub_mul,Matrix.trace_sub,pow_succ _ 2, sq,Matrix.mul_assoc]
    simp_rw [he] at h3
    rw [integral_sub ((hJG.mul hG.square ⊤).trace.integrable le_top)
      (hG.square.square.trace.integrable le_top),h4] at h3
    dsimp only [Jmean,fluct] at h3 ⊢
    rw [Matrix.sub_mul,Matrix.trace_sub]
    linarith only [h3,hu]

theorem centered_of_cubic (hJ : Entries (normal n) ⊤ J)
    (hG : Entries (normal n) ⊤ (resolvent J)) (hj : ∀ x, (J x).IsSymm)
    (he : Expansion J C)
    (h3 : 3 * fluct (resolvent J) / 2 ≤
      ∫ x, ((J x - resolvent J x) * (resolvent J x)^3).trace ∂normal n) :
    CenteredBounds J C (∫ x, frobSq (J x * resolvent J x) ∂normal n) := by
  obtain ⟨H,hH,_,_,_,hc,_⟩ := he.series
  exact two_products hJ hG hj (Gaussian.symmetric_resolvent hj)
    (posSemidef_isSymm (chaos_posSemidef_C hH hc)) he.left h3

end Tests

end SharpSlicing

end
