-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Uniform
public import SharpSlicing.Tilt
public import SharpSlicing.Fiber
public import SharpSlicing.Padding
public import SharpSlicing.Transport

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

theorem cubeFiber_body_eventually {n : ℕ} {f : Density n} (hf : Law f) :
    ∀ᶠ k : ℕ in atTop, Body (Published.cubeFiber f k) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (-Real.log (f 0))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with k hk hk1
  have hpos : 0 < (k:ℝ) + Real.log (f 0) := by
    linarith only [hN, (show (N:ℝ) ≤ k by exact_mod_cast hk)]
  have he : Published.cubeFiber f k = fiber f k ((k:ℝ) + Real.log (f 0)) := by
    ext z
    simp only [Published.cubeFiber, fiber, mem_ofPred_eq, potential]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    constructor <;> intro h <;> linarith
  rw [he]
  exact fiber_body hf hk1 hpos

theorem exp_phi {n : ℕ} {f : Density n} (hf : Law f) :
    Real.exp (phi f) = 12^n * ((cov f).det / Real.exp (2 * entropy f)) := by
  rw [phi, Real.exp_sub,Real.exp_add,Real.exp_log hf.posDef.det_pos,
    Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ)<12),mul_div_assoc]

theorem exp_phi_body {n : ℕ} {K : Set (Vec n)} (hK : Body K) :
    Real.exp (phi (uniform K)) =
      12^n * ((cov (uniform K)).det / volume.real K^2) := by
  rw [exp_phi hK.uniform_law,hK.entropy_uniform,show 2 * Real.log (volume.real K) = Real.log (volume.real K ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (pow_pos hK.vol_pos 2)]

/-- A strict comparison with a density persists for all sufficiently large cube fibers. -/
theorem eventually_body_of_better (hfms : Published.CubeLimit)
    {n m : ℕ} (f : Density n) (hm : 1 ≤ m)
    (g : Density m) (hg : Law g) (hbetter : phi f < phi g) :
    ∀ᶠ N : ℕ in atTop, ∃ K : Set (Vec N), Body K ∧ phi f < phi (uniform K) := by
  have hlim : Tendsto (fun k => Real.exp (phi (uniform (Published.cubeFiber g k))))
      atTop (𝓝 (Real.exp (phi g))) := by
    rw [exp_phi hg]
    refine ((hfms hm g hg).const_mul ((12:ℝ)^m)).congr' ?_
    filter_upwards [cubeFiber_body_eventually hg] with k hk
    rw [exp_phi_body hk,pow_add,mul_assoc]
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp
    ((cubeFiber_body_eventually hg).and (hlim.eventually (lt_mem_nhds (Real.exp_lt_exp.mpr hbetter))))
  refine eventually_atTop.mpr ⟨m + k₀ + 1, fun N hN => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ N by omega)
  obtain ⟨hb,hlt⟩ := hk₀ k (by omega)
  exact ⟨Published.cubeFiber g k,hb,Real.exp_lt_exp.mp hlt⟩

/-- Corollary 1.3 from Theorem 1.2 and the cited cube limit. -/
theorem eventual_strict_of_improvement (hfms : Published.CubeLimit)
    (himprove : StrictImprovement) : EventualStrict := by
  intro n hn f hf hnu
  rcases (himprove hn f hf hnu).1 with ⟨g,hg,hgt⟩ | ⟨g,hg,hgt⟩
  · exact eventually_body_of_better hfms f hn g hg hgt
  · exact eventually_body_of_better hfms f (Nat.succ_pos n) g hg hgt

/-- Applying the functional assertion to uniform bodies needs no passage to another dimension. -/
theorem bodies_of_entropy {n : ℕ} (hf : EntropySlice n)
    :
    Slice n ∧ BodyEquality n := by
  constructor
  · intro K hK
    exact (hK.phi_nonpos_iff (padded_cov_uniform_det_pos hK)).mp (hf _ hK.uniform_law).1
  · intro K hK
    exact (hK.phi_zero_iff (padded_cov_uniform_det_pos hK)).symm.trans
      ((hf _ hK.uniform_law).2.trans hK.box_iff)

/-- Corollary 1.4 from the eventual strict comparison with equality classification. -/
theorem equivalence_of_strict (hstrict : EventualStrict)
    :
    SlicingEquivalence := by
  constructor
  · intro hall n hn f hf
    by_cases hu : UniformLaw f
    · obtain ⟨K,hK,rfl⟩ := hu
      obtain ⟨hs,he⟩ := hall n hn
      exact ⟨(hK.phi_nonpos_iff (padded_cov_uniform_det_pos hK)).mpr (hs K hK),
        (hK.phi_zero_iff (padded_cov_uniform_det_pos hK)).trans ((he K hK).trans hK.box_iff.symm)⟩
    · obtain ⟨N,⟨K,hK,hle⟩,hN⟩ :=
        ((hstrict hn f hf hu).and (eventually_ge_atTop 1)).exists
      have hneg := hle.trans_le ((hK.phi_nonpos_iff (padded_cov_uniform_det_pos hK)).mpr ((hall N hN).1 K hK))
      refine ⟨hneg.le, iff_of_false hneg.ne ?_⟩
      rintro ⟨L,hL,_,he⟩
      exact hu ⟨L,hL,he⟩
  · intro hall n hn
    exact bodies_of_entropy (hall n hn)

end SharpSlicing

end
