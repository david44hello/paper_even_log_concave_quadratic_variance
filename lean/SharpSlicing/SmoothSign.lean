-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.RankPair
public import SharpSlicing.Generator

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

open scoped ContDiff

namespace Curvature
open Variance

theorem smooth_sign_mixed (hk : Published.KippMilman) (hspec : GaussianCalculus)
    (hden : Published.BartheKlartagDensity)
    (hbo : Published.BartheKlartagBochner) (hd : Published.GeneratorDense)
    (hs : SteinBound) {n k : ℕ} (hn : 1 ≤ n) (hk' : 0 < k)
    {f W w : Density n} {α β : ℝ} (hr : Regular f W α β)
    (hw : BoundedWidth w) (hR : RankOne W w k) {D : Mat n}
    (hD : D.IsSymm) (ho : D * D.transpose = 1) {F : ℝ → ℝ} (hF : WidthDual.IsTest F) :
    var f (quad D + F ∘ w) ≤
      549/100 * (cov f * cov f).trace + WidthDual.energy f w F / k := by
  obtain ⟨φ,ht⟩ := (hk hn f W α β hr).1
  have hQ : MemLp (quad D) 2 (densityMeasure f) :=
    memLp_density hr.1 (by unfold quad; fun_prop) (int_quad_pow hr.1 D 2)
  have hFw := (hw.mem hr.1 hF).1
  have hm := hQ.add hFw
  apply generator_le hd hn hr hm
  intro u hu
  have hq := quadratic_pairing hbo hden hspec hs hn hr ht hu hD ho
  have hw' := rank_one_pairing hbo hn hr hw hF hk' hR hu
  rw [generator_pair hbo hn hr hu hm,split_generator hr hu hQ hFw,
    (hbo hn f W α β hr u hu).2]
  linarith only [hq,hw']

end Curvature

end SharpSlicing

end
