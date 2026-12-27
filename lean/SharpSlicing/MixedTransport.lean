-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.TestAverages

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Tests

variable {n : ℕ}

def Jmean (J : Field n) := mean (normal n) (fun x => J x * J x)
def scale (J : Field n) := (Jmean J * Jmean J).trace
def fluct (J : Field n) := centeredSq (normal n) (fun x => J x * J x)
def massZ (J : Field n) := ∫ x, z (Jmean J) (slots J x) ∂normal n

/-- Transport test hypotheses before choosing the test function. -/
structure TestData (J P : Field n) : Prop where
  smooth : Smooth J
  symm : ∀ x, (J x).IsSymm
  bound : Entries (normal n) ⊤ J
  invBound : Entries (normal n) ⊤ (fun x => (J x)⁻¹)
  curvatureBound : Entries (normal n) ⊤ P
  gradient : GradL2 (normal n) J
  equation : ∀ x, operator J J x = 1 - (P x + gram (J x)⁻¹ (slots J x))
  ibp : CompactIBP J

variable {J P W : Field n}

local instance normal_probability (n : ℕ) : IsProbabilityMeasure (normal n) := by
  unfold normal
  infer_instance

theorem TestData.evaluate (h : TestData J P)
    (hw : Smooth W) (hb : Entries (normal n) ⊤ W) (hd : GradL2 (normal n) W) :
    Integrable (fieldPair J P W) (normal n) ∧
    (∫ x, fieldPair J P W x ∂normal n) = ∫ x, (W x).trace ∂normal n :=
  ⟨fieldPair_int h.invBound h.gradient h.curvatureBound hb hd,
    test_identity h.equation h.ibp h.invBound h.gradient h.curvatureBound hw hb hd⟩

theorem TestData.constant_test (h : TestData J P) :
    Integrable (fun x => constant (J x)⁻¹ (P x) (Jmean J) (slots J x)) (normal n) ∧
    (∫ x, constant (J x)⁻¹ (P x) (Jmean J) (slots J x) ∂normal n) = scale J := by
  simp_rw [constant_eq]
  obtain ⟨hi,he⟩ := h.evaluate (Smooth.const (Jmean J*Jmean J)) (Entries.const _) (GradL2.const _ _)
  exact ⟨hi,by simpa [integral_const,scale] using he⟩

theorem TestData.fourth_test (h : TestData J P) :
    Integrable (fun x => quartic (J x) (J x)⁻¹ (P x) (slots J x)) (normal n) ∧
    (∫ x, quartic (J x) (J x)⁻¹ (P x) (slots J x) ∂normal n) = scale J + fluct J := by
  have hs := h.smooth.mul h.smooth
  have hb := h.bound.square
  have hd := h.gradient.mul h.gradient h.smooth h.smooth h.bound h.bound
  obtain ⟨hi, he⟩ := h.evaluate (hs.mul hs) hb.square (hd.mul hd hs hs hb hb)
  simp_rw [quartic_eq h.smooth]
  have hsym (x : Vec n) : (J x * J x).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul,(h.symm x).eq]
  exact ⟨hi,he.trans (center_identity hb hsym)⟩

theorem TestData.mixed_test (h : TestData J P) :
    Integrable (fun x => mixed (J x) (J x)⁻¹ (P x) (Jmean J) (slots J x)) (normal n) ∧
    (∫ x, mixed (J x) (J x)⁻¹ (P x) (Jmean J) (slots J x) ∂normal n) = scale J := by
  have hB : Entries (normal n) ⊤ (fun _ => Jmean J) := Entries.const _
  have hs := h.smooth.mul h.smooth
  have hb := h.bound.square
  have hd := h.gradient.mul h.gradient h.smooth h.smooth h.bound h.bound
  have hA := Smooth.const (Jmean J)
  obtain ⟨hi,he⟩ := h.evaluate (hA.mul hs) (hB.mul hb ⊤)
    ((GradL2.const _ _).mul hd hA hs hB hb)
  simp_rw [mixed_eq h.smooth]
  exact ⟨hi,he.trans (trace_of_mean hb _)⟩

/-- Lemma 2.2 with the scale left explicit. The hypotheses on the local
matrix inequality and the even Gaussian spectral gap are separate. -/
theorem mixed_transport (h : TestData J P) (ha : 0 < scale J)
    (hlocal : ∀ x, LocalBound (J x) (J x)⁻¹ (P x) (Jmean J) (slots J x))
    (hp : 2*fluct J ≤ ∫ x, energy (J x) (slots J x) ∂normal n) :
    0 ≤ fluct J / scale J ∧ fluct J / scale J ≤ 8/11 ∧
    7/2 * (massZ J / scale J) ≤ 1 + Real.sqrt (1-11*(fluct J / scale J)/8) :=
  integrate (normal n) J P (Jmean J) (slots J) hlocal
    h.constant_test.1 h.fourth_test.1 h.mixed_test.1 (energy_int h.bound h.gradient)
    (z_int _ h.gradient) ha (centeredSq_nonneg _ _) h.constant_test.2 h.fourth_test.2
    h.mixed_test.2 hp

end Tests

end SharpSlicing

end
