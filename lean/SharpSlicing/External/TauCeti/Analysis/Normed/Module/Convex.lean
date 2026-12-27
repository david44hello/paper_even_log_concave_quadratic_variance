/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.Analysis.Normed.Module.Convex. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Closed convex hulls and convex sets containing a ball

Taking the closed convex hull of a set in a real seminormed space preserves both boundedness and
diameter. These are the closed-hull counterparts of `isBounded_convexHull` and `convexHull_diam`.
A norm bound `‖T x‖ ≤ r` for a continuous linear map on a set extends to its closed real convex
hull (`ContinuousLinearMap.norm_le_of_mem_closure_convexHull`).
If a point `p` is within `δ` of a point `q` of a set `s`, the segment from `p` to `q` lies in the
closed `δ`-thickening of `s` (`TauCeti.add_smul_sub_mem_cthickening`).

A set that is star-convex with respect to every point of `ball x r` sends every point `y` of its
closure into its interior along the segment toward `x`: the ball of radius `(1 - t) * r` about
`x + t • (y - x)` lies in `interior s` for every `0 ≤ t ≤ 1`
(`TauCeti.ball_add_smul_sub_subset_interior_of_forall_starConvex`), and for `z` within `r / 2` of
`y` the translated closed ball `closedBall (y + t • (x - z)) (t * (r / 2))` lies in `interior s`
for `0 < t ≤ 1` (`TauCeti.closedBall_add_smul_sub_subset_interior_of_forall_starConvex`); when a
set `K` has its closed `δ`-thickening inside `ball z (r / 2)` and `t * (dist x z + r / 2) ≤ δ`,
that translated closed ball either lies in `interior s` or is disjoint from `K`
(`TauCeti.closedBall_add_smul_sub_subset_interior_or_disjoint_of_forall_starConvex`). For a
convex set containing `ball x r`, this yields `Convex.ball_add_smul_sub_subset`. A set star-convex
at a single point `x` and containing `ball c r` contains the image of that ball under every
homothety with centre `x` and ratio `0 ≤ t ≤ 1` (`StarConvex.ball_add_smul_sub_subset`). For a
convex set `s` containing `ball z ρ` and a point `x ∈ closure s`, the homothety with centre `x`
and ratio `r / R`, for `‖z - x‖ + ρ ≤ R` and `0 ≤ r ≤ R`, sends `ball z ρ` into
`interior s ∩ ball x r` (`Convex.ball_add_smul_sub_subset_interior_inter_ball`), and when `x` is
not interior the homothety with the opposite ratio sends it into `sᶜ ∩ ball x r`
(`Convex.ball_sub_smul_sub_subset_compl_inter_ball`).

Similarly, in a proper real normed space, if a set `Ω` is star-convex about every point of
`Metric.ball x₀ ρ`, then for every strictly smaller radius `r < ρ` and every `x ∈ Ω`, the closed
convex hull `closure (convexHull ℝ (insert x (Metric.closedBall x₀ r)))` is contained in `Ω`
(`TauCeti.closure_convexHull_insert_closedBall_subset_of_forall_starConvex`).

A function compared at nearby points of a closed ball is compared at any two of its points: if
`φ w ≤ C * φ w'` for `w, w' ∈ closedBall x₀ r` at distance at most `2 r / m`, then
`φ z ≤ C ^ m * φ z'` for all `z, z' ∈ closedBall x₀ r`, by convexity of the ball
(`TauCeti.le_pow_mul_of_forall_mem_closedBall`).

In a nontrivial real seminormed space a punctured ball `ball c r \ {c}`, `r > 0`, is not convex
(`TauCeti.not_convex_ball_sdiff_singleton`), so it is neither an open nor a closed ball
(`TauCeti.ball_sdiff_singleton_ne_ball`, `TauCeti.ball_sdiff_singleton_ne_closedBall`), although it
agrees with `ball c r` up to a null set for every measure without atoms.
-/

public section

namespace TauCeti

open Bornology Metric Set

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- If `s` is star-convex with respect to every point of `ball x r`, then for every
`y ∈ closure s` and `0 ≤ t ≤ 1` the ball of radius `(1 - t) * r` about `x + t • (y - x)` lies in
`interior s`. -/
theorem ball_add_smul_sub_subset_interior_of_forall_starConvex {s : Set E} {x y : E} {r t : ℝ}
    (hs : ∀ w ∈ ball x r, StarConvex ℝ w s) (hy : y ∈ closure s) (ht₀ : 0 ≤ t) (ht : t ≤ 1) :
    ball (x + t • (y - x)) ((1 - t) * r) ⊆ interior s := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  intro p hp
  rw [mem_ball] at hp
  have h1t : 0 < 1 - t := sub_pos.2 ht
  set d := dist p (x + t • (y - x))
  set ε := ((1 - t) * r - d) / (2 * (1 + t))
  have hε : 0 < ε := div_pos (sub_pos.2 hp) (by linarith)
  obtain ⟨y', hy's, hyy'⟩ := Metric.mem_closure_iff.1 hy ε hε
  refine mem_interior.2 ⟨ball p ε, fun q hq => ?_, isOpen_ball, mem_ball_self hε⟩
  rw [mem_ball] at hq
  -- Express `q` as `(1 - t) • z + t • y'` with `z ∈ ball x r`.
  let z := x + (1 - t)⁻¹ • ((q - p) + (p - (x + t • (y - x))) + t • (y - y'))
  have hz : z ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
      Real.norm_of_nonneg h1t.le, inv_mul_lt_iff₀ h1t]
    have hle : ‖(q - p) + (p - (x + t • (y - x))) + t • (y - y')‖ ≤
        dist q p + d + t * dist y y' := by
      refine norm_add₃_le.trans (le_of_eq ?_)
      rw [← dist_eq_norm, ← dist_eq_norm, norm_smul, Real.norm_of_nonneg ht₀, ← dist_eq_norm]
    have hε_eq : (1 + t) * ε = ((1 - t) * r - d) / 2 := by
      simp only [ε]
      field_simp
    linarith [mul_le_mul_of_nonneg_left hyy'.le ht₀]
  convert hs z hz hy's h1t.le ht₀ (by ring) using 1
  rw [smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
  module

end TauCeti

/-- A convex set containing the ball `ball x r` and a point `y` contains the ball of radius
`(1 - t) * r` about `x + t • (y - x)` for every `0 ≤ t ≤ 1`. -/
theorem Convex.ball_add_smul_sub_subset {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {x y : E} {r t : ℝ} (hball : Metric.ball x r ⊆ s) (hy : y ∈ s)
    (ht₀ : 0 ≤ t) (ht : t ≤ 1) : Metric.ball (x + t • (y - x)) ((1 - t) * r) ⊆ s :=
  (TauCeti.ball_add_smul_sub_subset_interior_of_forall_starConvex
    (fun _ hz => hs.starConvex (hball hz)) (subset_closure hy) ht₀ ht).trans interior_subset


