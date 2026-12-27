-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Bochner

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Curvature

open Variance
variable {n : ℕ} {u q f W : Density n} {α β B : ℝ}

theorem sq_remainder (hf : Law f) (hq : MemLp q 2 (densityMeasure f))
    (hu : MemLp u 2 (densityMeasure f)) :
    avg f (fun x => (q x - u x)^2) = avg f (fun x => q x^2) -
      2 * avg f (fun x => q x * u x) + avg f (fun x => u x^2) := by
  have h1 := (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).mp hq
  have h2 : Integrable (fun x => q x * u x) (densityMeasure f) := hq.integrable_mul hu
  have h3 := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have h12 : Integrable (fun x => q x^2 - 2 * (q x * u x)) (densityMeasure f) :=
    h1.sub (h2.const_mul _)
  have he (x : Vec n) : (q x-u x)^2 = q x^2 - 2 * (q x * u x) + u x^2 := by ring
  simp_rw [avg_measure hf,he]
  rw [integral_add h12 h3,integral_sub h1 (h2.const_mul _),integral_const_mul]

theorem generator_le (hd : Published.GeneratorDense)
    (hn : 1 ≤ n) (hr : Regular f W α β) (hq : MemLp q 2 (densityMeasure f))
    (h : ∀ u, Test u → 2 * avg f (fun x => (q x - avg f q) * L W u x) ≤
      B + avg f (fun x => L W u x ^ 2)) :
    var f q ≤ B := by
  let _ := WidthDual.prob hr.1
  let Q := fun x => q x - avg f q
  have hQ : MemLp Q 2 (densityMeasure f) := hq.sub (memLp_const _)
  have hq0 : avg f Q = 0 := by
    unfold Q
    rw [avg_measure hr.1,integral_sub (hq.integrable (by norm_num)) (integrable_const _),
      integral_const,probReal_univ,one_smul,avg_measure hr.1,sub_self]
  obtain ⟨v,hv,he⟩ := hd hn f W α β hr Q hQ hq0
  have hbound (m : ℕ) : var f q - B ≤ avg f (fun x => (Q x - L W (v m) x)^2) := by
    rw [sq_remainder hr.1 hQ ((hv m).L_mem hr)]
    change avg f (fun x => Q x ^ 2) - B ≤ _
    have h' : 2 * avg f (fun x => Q x * L W (v m) x) ≤
      B + avg f (fun x => L W (v m) x ^ 2) := h _ (hv m)
    linarith only [h']
  exact sub_nonpos.mp (ge_of_tendsto he (Eventually.of_forall hbound))

theorem generator_pair (hbo : Published.BartheKlartagBochner) (hn : 1 ≤ n)
    (hr : Regular f W α β) (hu : Test u) (hq : MemLp q 2 (densityMeasure f)) :
    avg f (fun x => (q x - avg f q) * L W u x) =
      avg f (fun x => q x * L W u x) := by
  let _ := WidthDual.prob hr.1
  have h0 := (hbo hn f W α β hr u hu).1 (fun _ => 1) contDiff_const
  simp [avg] at h0
  have hz : (∫ x, L W u x ∂densityMeasure f) = 0 := by
    rw [← avg_measure hr.1]
    simpa [avg] using h0
  have h1 : Integrable (fun x => q x * L W u x) (densityMeasure f) :=
    hq.integrable_mul (hu.L_mem hr)
  have h2 := ((hu.L_mem hr).integrable (by norm_num)).const_mul (avg f q)
  simp only [sub_mul]
  rw [avg_measure hr.1,integral_sub h1 h2,integral_const_mul,hz,mul_zero,sub_zero,
    avg_measure hr.1 (fun x => q x * L W u x)]

theorem split_generator (hr : Regular f W α β) (hu : Test u)
    {Q F : Density n} (hQ : MemLp Q 2 (densityMeasure f)) (hF : MemLp F 2 (densityMeasure f)) :
    avg f (fun x => (Q+F) x * L W u x) = avg f (fun x => Q x * L W u x) +
      avg f (fun x => F x * L W u x) := by
  have hL := hu.L_mem hr
  have h1 : Integrable (fun x => Q x * L W u x) (densityMeasure f) := hQ.integrable_mul hL
  have h2 : Integrable (fun x => F x * L W u x) (densityMeasure f) := hF.integrable_mul hL
  simp only [Pi.add_apply,add_mul,avg_measure hr.1]
  exact integral_add h1 h2

end Curvature

end SharpSlicing

end
