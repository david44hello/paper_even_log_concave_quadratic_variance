-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Entries

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff
namespace Tests

variable {n : ℕ} {μ : Measure (Vec n)} {U V : Field n}

theorem Smooth.const (B : Mat n) : Smooth (fun _ => B) := fun _ _ => contDiff_const

theorem Smooth.mul (hu : Smooth U) (hv : Smooth V) : Smooth (fun x => U x * V x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hu i k).mul (hv k j)

theorem slots_const (A : Mat n) (x : Vec n) :
    slots (fun _ => A) x = 0 := by
  funext i
  ext a b
  simp [slots,jacSlot,partialD]

theorem slots_mul (hu : Smooth U) (hv : Smooth V) (x : Vec n) (i : Fin n) :
    slots (fun z => U z * V z) x i = slots U x i * V x + U x * slots V x i := by
  ext a b
  let v : Vec n := Pi.single i 1
  let g := fun t : ℝ => x + t • v
  have hg : HasDerivAt g v 0 := by
    simpa [g] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have h0 : g 0 = x := by simp [g]
  have hd {W : Field n} (hw : Smooth W) (r s : Fin n) :
      HasDerivAt (fun t => W (g t) r s) (slots W x i r s) 0 := by
    have h := (((hw r s).differentiable (by simp)) (g 0)).hasFDerivAt.comp_hasDerivAt
      (0:ℝ) hg
    rw [h0] at h
    exact h
  have h := hd (hu.mul hv) a b
  simp only [Matrix.add_apply,Matrix.mul_apply] at h ⊢
  rw [← Finset.sum_add_distrib]
  apply h.unique
  apply HasDerivAt.fun_sum
  intro k _
  have he := (hd hu a k).mul (hd hv k b)
  rw [h0] at he
  exact he

theorem GradL2.const (μ : Measure (Vec n)) (A : Mat n) : GradL2 μ (fun _ => A) := by
  intro i j k
  simp only [slots_const,Pi.zero_apply,Matrix.zero_apply]
  exact MemLp.zero'

/-- The derivative of a product of bounded fields remains square integrable. -/
theorem GradL2.mul (hdu : GradL2 μ U) (hdv : GradL2 μ V)
    (hu : Smooth U) (hv : Smooth V) (hbu : Entries μ ⊤ U) (hbv : Entries μ ⊤ V) :
    GradL2 μ (fun x => U x * V x) := by
  intro i
  simp_rw [slots_mul hu hv]
  exact ((hdu i).mul hbv 2).add (hbu.mul (hdv i) 2)

theorem dir_const (J : Field n) (A : Mat n) (x : Vec n) :
    dir J (fun _ => A) x = 0 := by
  simp [dir,dirichlet,slots_const]

theorem constant_eq (J P : Field n) (A : Mat n) (x : Vec n) :
    constant (J x)⁻¹ (P x) A (slots J x) = fieldPair J P (fun _ => A*A) x := by
  rw [fieldPair,dir_const, add_zero]
  rfl

theorem slots_sq (hu : Smooth U) (x : Vec n) (i : Fin n) :
    slots (fun z => U z * U z) x i = diff2 (U x) (slots U x i) := by
  rw [slots_mul hu hu]
  rfl

theorem quartic_eq {J : Field n} (hj : Smooth J) (P : Field n) (x : Vec n) :
    quartic (J x) (J x)⁻¹ (P x) (slots J x) =
      fieldPair J P (fun y => J y * J y * (J y * J y)) x := by
  have hh : slots (fun y => J y * J y * (J y * J y)) x =
      fun i => diff4 (J x) (slots J x i) := by
    funext i
    rw [slots_sq (hj.mul hj), slots_sq hj]
    rfl
  rw [fieldPair,dir,hh,quartic,show J x ^ 4 = J x * J x * (J x * J x) by
    rw [show 4 = 2+2 by decide,pow_add,pow_two]]

theorem mixed_eq {J : Field n} (hj : Smooth J) (P : Field n) (A : Mat n) (x : Vec n) :
    mixed (J x) (J x)⁻¹ (P x) A (slots J x) =
      fieldPair J P (fun y => A * (J y * J y)) x := by
  have hh : slots (fun y => A * (J y * J y)) x =
      fun i => A * diff2 (J x) (slots J x i) := by
    funext i
    rw [slots_mul (Smooth.const A) (hj.mul hj),slots_const,Pi.zero_apply,
      Matrix.zero_mul,zero_add,slots_sq hj]
  rw [fieldPair,dir,hh,mixed]

end Tests

end SharpSlicing

end
