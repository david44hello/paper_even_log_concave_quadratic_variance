-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Sublevels

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n k : ℕ} {f : Density n}

def firstBlock (z : Vec (n+k)) : Vec n := fun i => z (Fin.castAdd k i)
def lastBlock (z : Vec (n+k)) : Vec k := fun i => z (Fin.natAdd n i)

theorem first_cont (n k : ℕ) : Continuous (firstBlock (n := n) (k := k)) := by
  unfold firstBlock
  fun_prop

theorem fiber_iff (a : ℝ) (z : Vec (n+k)) :
    z ∈ fiber f k a ↔ 0 < f (firstBlock z) ∧
      ∀ i, potential f (firstBlock z) + |lastBlock z i| ≤ a := Iff.rfl

theorem fiber_closed (hf : Law f) (hk : 1 ≤ k) (a : ℝ) :
    IsClosed (fiber f k a) := by
  let g (i : Fin k) (z : Vec (n+k)) :=
    (firstBlock (n := n) (k := k) z,
      Real.exp (Real.log (f 0) - (a - |lastBlock (n := n) (k := k) z i|)))
  have hg (i : Fin k) : Continuous (g i) := by
    unfold g firstBlock lastBlock
    fun_prop
  have he : fiber f k a = ⋂ i, g i ⁻¹' {p : Vec n × ℝ | p.2 ≤ f p.1} := by
    ext z
    rw [fiber_iff, mem_iInter]
    change _ ↔ ∀ i : Fin k, Real.exp (Real.log (f 0) -
      (a - |lastBlock (n := n) (k := k) z i|)) ≤ f (firstBlock (n := n) (k := k) z)
    simp_rw [← hf.sublevel_eq, le_sub_iff_add_le]
    exact ⟨fun h i => ⟨h.1,h.2 i⟩,fun h => ⟨(h ⟨0,hk⟩).1,fun i => (h i).2⟩⟩
  rw [he]
  exact isClosed_iInter fun i => hf.upper.isClosed_hypograph.preimage (hg i)

theorem fiber_bounded (hf : Law f) (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    Bornology.IsBounded (fiber f k a) := by
  obtain ⟨C,hC⟩ := (hf.sublevel_body ha).compact.isBounded.exists_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max C a,fun z hz => ?_⟩
  rw [fiber_iff] at hz
  have ht := hz.2 ⟨0,hk⟩
  have hh := hC (firstBlock z) ⟨hz.1, (le_add_of_nonneg_right (abs_nonneg _)).trans ht⟩
  have hpot := hf.potential_nonneg hz.1
  apply (pi_norm_le_iff_of_nonneg (le_max_of_le_right ha.le)).mpr
  intro i
  refine Fin.addCases (m := n) (n := k) (fun j => ?_) (fun j => ?_) i
  · exact ((norm_le_pi_norm (firstBlock z) j).trans hh).trans (le_max_left _ _)
  · exact le_max_of_le_right ((le_add_of_nonneg_left hpot).trans (hz.2 j))

theorem fiber_convex (hf : Law f) (k : ℕ) (a : ℝ) : Convex ℝ (fiber f k a) := by
  intro x hx y hy s t hs ht hst
  rw [fiber_iff] at hx hy ⊢
  refine ⟨hf.concave.1 hx.1 hy.1 hs ht hst,?_⟩
  intro i
  have hlog := hf.concave.2 hx.1 hy.1 hs ht hst
  have hnorm := abs_add_le (s * lastBlock x i) (t * lastBlock y i)
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] at hnorm
  have hp := add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) hs)
    (mul_le_mul_of_nonneg_left (hy.2 i) ht)
  rw [← add_mul, hst, one_mul] at hp
  change potential f (s • firstBlock x + t • firstBlock y) +
    |s * lastBlock x i + t * lastBlock y i| ≤ a
  unfold potential at hp ⊢
  simp only [smul_eq_mul] at hlog
  linarith only [hp,hnorm,hlog,congrArg (fun b : ℝ => b * Real.log (f 0)) hst]

theorem fiber_interior (hf : Law f) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (0 : Vec (n+k)) ∈ interior (fiber f k a) := by
  let L := firstBlock (n := n) (k := k)
  have hL : Tendsto L (𝓝 0) (𝓝 0) := (first_cont n k).continuousAt
  have hp : ∀ᶠ z in 𝓝 (0 : Vec (n+k)), 0 < f (L z) :=
    hL (mem_interior_iff_mem_nhds.mp hf.zero_interior)
  have hb (i : Fin k) : ∀ᶠ z in 𝓝 (0 : Vec (n+k)),
      potential f (L z) + |lastBlock z i| ≤ a := by
    have ht : Tendsto (fun z : Vec (n+k) => |lastBlock (n := n) (k := k) z i|)
        (𝓝 0) (𝓝 0) := by
      simpa [lastBlock] using ((continuous_apply (Fin.natAdd n i) :
        Continuous (fun z : Vec (n+k) => z (Fin.natAdd n i))).abs.tendsto 0)
    have hv := (hf.potential_continuous_zero.tendsto.comp hL).add ht
    exact (hv.eventually (gt_mem_nhds (show potential f 0 + 0 < a by simpa [potential]))).mono
      fun _ h => h.le
  exact mem_interior_iff_mem_nhds.mpr (hp.and (eventually_all.mpr hb))

theorem fiber_body (hf : Law f) (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    Body (fiber f k a) where
  compact := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨fiber_closed hf hk a, fiber_bounded hf hk ha⟩
  convex := fiber_convex hf k a
  symm z := by
    rw [fiber_iff, fiber_iff]
    have h : firstBlock (n := n) (k := k) (-z) = -firstBlock z := rfl
    have h' (i : Fin k) : lastBlock (n := n) (k := k) (-z) i = -lastBlock z i := rfl
    simp only [h, h', potential, hf.even, abs_neg]
  full := ⟨0,fiber_interior hf k ha⟩

end SharpSlicing

end
