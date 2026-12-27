-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.ChaosOrder
public import SharpSlicing.Scale

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

/-- Trace of the centered correction, including the exact loss q²/a.
Only A is normalized in the original calculation. -/
theorem trace_correction {n : ℕ} {A B C : Mat n}
    (ha : A.IsSymm) (hs : 0 < (A*A).trace)
    (hc : 4*frobSq (C-B) ≤ ((C-B)*(A-B)).trace) :
    ((C-B)*B).trace ≤ (A*(C-B)).trace - 4*(A*(C-B)).trace^2 / (A*A).trace := by
  have hq := trace_mul_sq_le_frobSq A (C-B)
  rw [← trace_mul_self_eq_frobSq ha] at hq
  have hq' : 4*(A*(C-B)).trace^2/(A*A).trace ≤ 4*frobSq (C-B) := by
    rw [div_le_iff₀ hs]
    linarith only [hq]
  rw [Matrix.mul_sub,Matrix.trace_sub, Matrix.trace_mul_comm (C-B) A] at hc
  linarith only [hc,hq']

/-- Section 3 after the two centered product estimates and the spectral identities.
No normalization or diagonal commutativity of A, B and C is required. -/
theorem series_bound {n : ℕ} {A B C Z : Mat n} {H : ℕ → Mat n}
    (hH : ∀ i, (H i).PosSemidef) (hodd : ∀ i, Odd i → H i = 0)
    (hA : HasSum H A) (hZ : HasSum (fun i : ℕ => (i : ℝ) • H i) Z)
    (hC : HasSum (fun i : ℕ => ((i : ℝ) + 1)⁻¹ • H i) C)
    (hB : HasSum (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹ • H i) B)
    {u v K : ℝ} (ha : 0 < (A*A).trace)
    (hu : 0 ≤ u) (hu' : u/(A*A).trace ≤ 8/11)
    (hz : 7/2*((A*Z).trace/(A*A).trace) ≤ 1 + Real.sqrt (1-11*(u/(A*A).trace)/8))
    (hv : 0 ≤ v) (hw : (C*C).trace ≤ K)
    (hK : K ≤ (A*B).trace + Real.sqrt (u*v))
    (hG : 5*v/2 ≤ Real.sqrt ((K-(C*C).trace)*v) + ((C-B)*B).trace) :
    K ≤ 549/400 * (C*C).trace := by
  have hs := posSemidef_isSymm (chaos_posSemidef_A hH hA)
  have hcs := posSemidef_isSymm (chaos_posSemidef_C hH hC)
  have hc : 0 ≤ (C*C).trace := by rw [trace_mul_self_eq_frobSq hcs]; exact frobSq_nonneg C
  obtain ⟨hp,hq,hpz,hpq⟩ := chaos_series_weights hH hodd hA hZ hC hB
  have hp' : ((A*A).trace - (A*(A-C)).trace)^2 ≤ (A*A).trace * (C*C).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub,sub_sub_cancel]
    exact trace_mul_sq_le hs hcs
  have hcorr := trace_correction hs ha (chaos_four_frobSq_le_trace hH hodd hA hC hB)
  apply scale_comparison (v := v) ha hc (div_nonneg hu ha.le) hu' hz hp hq hp' hpz hpq
  · have hsq : Real.sqrt (u*v) ≤ u/6+3*v/2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith,by nlinarith only [sq_nonneg (u-9*v)]⟩
    rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub]
    linarith only [hsq,hK]
  · have hsq : Real.sqrt ((K-(C*C).trace)*v) ≤ (K-(C*C).trace)/4 + v := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith,by nlinarith only [sq_nonneg (K-(C*C).trace-4*v)]⟩
    linarith only [hG,hsq,hcorr]

end SharpSlicing

end
