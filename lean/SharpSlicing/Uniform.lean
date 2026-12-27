-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

variable {n : ℕ} {K L : Set (Vec n)}

theorem Body.vol_pos (hK : Body K) : 0 < volume.real K :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hK.full).ne'
    hK.compact.measure_lt_top.ne

theorem Body.uniform_pos (hK : Body K) (x : Vec n) :
    0 < uniform K x ↔ x ∈ K := by
  by_cases hx : x ∈ K
  · simp [uniform, hx, hK.vol_pos]
  · simp [uniform, hx]

theorem Body.uniform_eq (hK : Body K) (hL : Body L) (h : uniform K = uniform L) :
    K = L := by
  ext x
  rw [← hK.uniform_pos, ← hL.uniform_pos, h]

theorem Body.uniform_law (hK : Body K) : Law (uniform K) where
  nonneg x := by
    by_cases hx : x ∈ K <;> simp [uniform, hx, hK.vol_pos.le]
  upper := hK.compact.isClosed.upperSemicontinuous_indicator (inv_nonneg.mpr hK.vol_pos.le)
  even x := by
    by_cases hx : x ∈ K
    · simp [uniform, hx, (hK.symm x).mp hx]
    · simp [uniform, hx, mt (hK.symm x).mpr hx]
  concave := by
    have hs : {x | 0 < uniform K x} = K := Set.ext hK.uniform_pos
    rw [hs]
    refine ⟨hK.convex, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [uniform, indicator_of_mem hx, indicator_of_mem hy,
      indicator_of_mem (hK.convex hx hy ha hb hab), smul_eq_mul]
    rw [← add_mul, hab, one_mul]
  mass := by
    rw [uniform, integral_indicator hK.compact.measurableSet, setIntegral_const,
      smul_eq_mul, mul_inv_cancel₀ hK.vol_pos.ne']

theorem Body.entropy_uniform (hK : Body K) : entropy (uniform K) = Real.log (volume.real K) := by
  have he : (fun x => uniform K x * Real.log (uniform K x)) =
      (fun x => uniform K x * Real.log (volume.real K)⁻¹) := by
    funext x
    by_cases hx : x ∈ K <;> simp [uniform, hx]
  unfold entropy
  rw [he, integral_mul_const, hK.uniform_law.mass, one_mul, Real.log_inv, neg_neg]

theorem Body.box_iff (hK : Body K) : BoxLaw (uniform K) ↔ Parallelepiped K := by
  constructor
  · rintro ⟨L, hL, hbox, he⟩
    exact (hK.uniform_eq hL he).symm ▸ hbox
  · exact fun hp => ⟨K, hK, hp, rfl⟩

theorem Body.phi_log (hK : Body K) (hd : 0 < (cov (uniform K)).det) :
    phi (uniform K) = Real.log (12 ^ n * (cov (uniform K)).det) -
      Real.log (volume.real K ^ 2) := by
  rw [phi, hK.entropy_uniform, Real.log_mul (by positivity) hd.ne',
    Real.log_pow, Real.log_pow, Nat.cast_ofNat]

theorem Body.phi_nonpos_iff (hK : Body K) (hd : 0 < (cov (uniform K)).det) :
    phi (uniform K) ≤ 0 ↔ 12 ^ n * (cov (uniform K)).det ≤ volume.real K ^ 2 := by
  have hvol := hK.vol_pos
  rw [hK.phi_log hd, sub_nonpos, Real.log_le_log_iff (by positivity) (by positivity)]

theorem Body.phi_zero_iff (hK : Body K) (hd : 0 < (cov (uniform K)).det) :
    phi (uniform K) = 0 ↔ 12 ^ n * (cov (uniform K)).det = volume.real K ^ 2 := by
  have hvol := hK.vol_pos
  rw [hK.phi_log hd, sub_eq_zero]
  exact Real.strictMonoOn_log.injOn.eq_iff (show 0 < _ by positivity) (show 0 < _ by positivity)

/-- A full-dimensional example in every dimension, including dimension one. -/
theorem cube_body (n : ℕ) : Body (cube n) where
  compact := isCompact_Icc
  convex := convex_Icc _ _
  symm x := by
    simp only [cube, mem_Icc, Pi.le_def, Pi.neg_apply]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> intro i <;>
      linarith [ha i, hb i]
  full := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    apply Metric.mem_nhds_iff.mpr
    refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    have bound (i : Fin n) : |x i| < 1 := (norm_le_pi_norm x i).trans_lt hx
    exact ⟨fun i => (abs_lt.mp (bound i)).1.le, fun i => (abs_lt.mp (bound i)).2.le⟩

theorem cube_example (n : ℕ) : Law (uniform (cube n)) ∧ BoxLaw (uniform (cube n)) := by
  refine ⟨(cube_body n).uniform_law, (cube_body n).box_iff.mpr ?_⟩
  exact ⟨LinearEquiv.refl ℝ _, (Set.image_id (cube n)).symm⟩

end SharpSlicing

end
