-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Bochner

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff
namespace Curvature
open Tests Variance

variable {n : ℕ} {u f W φ : Density n} {α β : ℝ}

theorem young_of_sq {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x^2 ≤ a*b) :
    2*x ≤ a+b := by
  by_contra! hx
  nlinarith only [h, sq_nonneg (a-b),
    mul_pos (sub_pos.mpr hx) (by linarith only [hx,ha,hb] : 0 < 2*x+(a+b))]

theorem quad_pair (hbo : Published.BartheKlartagBochner)
    (hn : 1 ≤ n) (hr : Regular f W α β) (hu : Test u) (D : Mat n) :
    avg f (fun x => quad D x * L W u x) =
      ∑ i, avg f (fun x => partialD (quad D) i x * partialD u i x) := by
  have hq : ContDiff ℝ 1 (quad D) := by unfold quad; fun_prop
  have hqi (i : Fin n) : Continuous (partialD (quad D) i) :=
    (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi (i : Fin n) : Integrable
      (fun x => partialD (quad D) i x * partialD u i x * f x) :=
    compact_int hr.1 ((hqi i).mul (hu.partial i).continuous) (hu.partial_compact i).mul_left
  rw [(hbo hn f W α β hr u hu).1 _ hq]
  have he (x : Vec n) : fderiv ℝ (quad D) x (grad u x) =
      ∑ i, partialD (quad D) i x * partialD u i x := by
    rw [Gaussian.expand_linear]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [he,avg,Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => hi i

theorem quadratic_pairing (hbo : Published.BartheKlartagBochner)
    (hden : Published.BartheKlartagDensity) (hspec : GaussianCalculus)
    (hs : SteinBound) (hn : 1 ≤ n)
    (hr : Regular f W α β) (ht : Transport f α β φ)
    (hu : Test u) {D : Mat n} (hD : D.IsSymm) (ho : D * D.transpose = 1) :
    2 * avg f (fun x => quad D x * L W u x) ≤
      549/100 * (cov f * cov f).trace + hessianCost f u := by
  let _ : IsProbabilityMeasure (normal n) := by unfold normal; infer_instance
  obtain ⟨P,hp⟩ := hspec n hn
  have hJ := (hess_bound ht.1
    (inv_pos.mpr (Real.sqrt_pos.mpr (hr.2.2.2.1.trans_le hr.2.2.2.2.1)))
    ht.2.2.2 (normal n)).1
  have hdir (i : Fin n) :
      2 * avg f (fun x => partialD (quad D) i x * partialD u i x) ≤
        (∫ z, columnCost (grad φ) D i z ∂normal n) +
        avg f (fun x => normSq (grad (partialD u i) x)) := by
    apply young_of_sq _ _ (direction_general hden hp hn hr ht hJ hD i _ (hu.partial_energy hr.1 i))
    · exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact integral_nonneg fun x => mul_nonneg
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hr.1.nonneg x)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdir i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,cost_sum _ ho (cost_integrable hp hJ D)] at hsum
  rw [quad_pair hbo hn hr hu]
  apply hsum.trans
  exact add_le_add_left (by linarith only [hs hn f W α β hr φ ht]) _

end Curvature

end SharpSlicing

end
