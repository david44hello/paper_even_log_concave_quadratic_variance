-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.JacobiChaos
public import SharpSlicing.SpectralGap

@[expose] public section
noncomputable section

namespace SharpSlicing.JacobiChaos

/-!
## Regularity of the Mehler integral in Section 3

For smooth bounded data, a cutoff lets us differentiate the data locally
and the Gaussian density away from the point. A translation estimate then
gives globally bounded first derivatives. The Hermite identities are used
only for the spectral estimates after this regularity argument.
-/

open MeasureTheory Filter Set Gaussian Tests
open scoped ContDiff Topology

variable {n : ℕ} {P : ℕ → Scalar n → Scalar n} {u : Scalar n} {J : Tests.Field n}

local instance normal_prob (n : ℕ) : IsProbabilityMeasure (normal n) := by
  unfold normal
  infer_instance

section Differentiation

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Vec n → F} {a : X → Vec n} {s b : X → ℝ} {U : Set (Vec n)}

omit [CompleteSpace F] in
private theorem affine_derivative (hf : ContDiff ℝ ∞ f) (a : Vec n) (s b : ℝ) (x : Vec n) :
    HasFDerivAt (fun z => b • f (a + s • z)) ((b*s) • fderiv ℝ f (a + s • x)) x := by
  have hg := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul s).const_add a
  have h := (((hf.differentiable (by simp)) (a + s • x)).hasFDerivAt.comp x hg).const_smul b
  convert h using 1 <;> first | rfl | (ext v; simp [mul_smul])

/- The same parameter integral treats the local data and the Gaussian
kernel after changing variables in the part supported away from the point. -/
private theorem smooth_affine_integral (hf : ContDiff ℝ ∞ f) (ho : IsOpen U)
    (ha : Measurable a) (hs : Measurable s) (hb : Measurable b)
    (hbound : ∀ k : ℕ, ∃ D : X → ℝ, Integrable D μ ∧ ∀ᵐ t ∂μ, ∀ x ∈ U,
      ‖b t‖ * ‖s t‖ ^ k * ‖iteratedFDeriv ℝ k f (a t + s t • x)‖ ≤ D t) :
    ContDiffOn ℝ ∞ (fun x => ∫ t, b t • f (a t + s t • x) ∂μ) U := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing F b with
  | zero =>
    obtain ⟨D, hD, h0⟩ := hbound 0
    rw [Nat.cast_zero, contDiffOn_zero]
    apply continuousOn_of_dominated (bound := D)
    · intro x _
      exact hb.aestronglyMeasurable.smul (hf.continuous.comp_aestronglyMeasurable
        (ha.add (hs.smul measurable_const)).aestronglyMeasurable)
    · intro x hx
      filter_upwards [h0] with t ht
      simpa only [norm_smul, pow_zero, mul_one, norm_iteratedFDeriv_zero] using ht x hx
    · exact hD
    · refine ae_of_all _ fun t => Continuous.continuousOn ?_
      have hc := hf.continuous
      fun_prop
  | succ m ih =>
    have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hb' (k : ℕ) : ∃ D : X → ℝ, Integrable D μ ∧ ∀ᵐ t ∂μ, ∀ x ∈ U,
        ‖b t * s t‖ * ‖s t‖ ^ k *
          ‖iteratedFDeriv ℝ k (fderiv ℝ f) (a t + s t • x)‖ ≤ D t := by
      obtain ⟨D, hD, hk⟩ := hbound (k+1)
      refine ⟨D, hD, ?_⟩
      filter_upwards [hk] with t ht x hx
      simpa only [norm_mul, norm_iteratedFDeriv_fderiv, pow_succ', mul_assoc] using ht x hx
    let g := fun x t => (b t * s t) • fderiv ℝ f (a t + s t • x)
    have hd (x : Vec n) (hx : x ∈ U) :
        HasFDerivAt (fun z => ∫ t, b t • f (a t + s t • z) ∂μ) (∫ t, g x t ∂μ) x := by
      obtain ⟨D, hD, h0⟩ := hbound 0
      obtain ⟨E, hE, h1⟩ := hb' 0
      have hm (z : Vec n) : AEStronglyMeasurable (fun t => b t • f (a t + s t • z)) μ :=
        hb.aestronglyMeasurable.smul (hf.continuous.comp_aestronglyMeasurable
          (ha.add (hs.smul measurable_const)).aestronglyMeasurable)
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := g) (bound := E)
        (ho.mem_nhds hx) (Eventually.of_forall hm) _ _ _ hE
      · exact ae_of_all _ fun t z _ => affine_derivative hf _ _ _ _
      · apply hD.mono' (hm x)
        filter_upwards [h0] with t ht
        simpa only [norm_smul, pow_zero, mul_one, norm_iteratedFDeriv_zero] using ht x hx
      · exact (hb.mul hs).aestronglyMeasurable.smul (hf'.continuous.comp_aestronglyMeasurable
          (ha.add (hs.smul measurable_const)).aestronglyMeasurable)
      · filter_upwards [h1] with t ht z hz
        simpa only [g, norm_smul, pow_zero, mul_one, norm_iteratedFDeriv_zero] using ht z hz
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih hf' (hb.mul hs) hb').congr fun x hx => (hd x hx).fderiv

end Differentiation

section Kernel

open ProbabilityTheory

private def exponent (y : Vec n) : ℝ := -(1/2 : ℝ) * normSq y

private theorem exponent_temperate (n : ℕ) :
    Function.HasTemperateGrowth (exponent (n := n)) := by
  have ht (i : Fin n) : Function.HasTemperateGrowth (fun y : Vec n => y i) :=
    (ContinuousLinearMap.proj i : Vec n →L[ℝ] ℝ).hasTemperateGrowth
  exact (Function.HasTemperateGrowth.const (-(1/2 : ℝ))).mul
    (Function.HasTemperateGrowth.sum (s := Finset.univ)
      (f := fun (i : Fin n) (y : Vec n) => (y i)^2) fun i _ => (ht i).pow 2)

private theorem derivative_temperate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : Vec n → F} (hp : Function.HasTemperateGrowth p) :
    Function.HasTemperateGrowth (fderiv ℝ p) := by
  refine ⟨hp.1.fderiv_right (by simp), fun k => ?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using hp.2 (k+1)

private theorem exp_decay (m : ℕ) (x : Vec n) :
    (1 + ‖x‖)^m * Real.exp (exponent x) ≤ (m.factorial : ℝ) * Real.exp 2 := by
  have hn : 0 ≤ normSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx : ‖x‖ ≤ 1 + normSq x / 2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hi : x i ^ 2 ≤ normSq x :=
      Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (x i), sq_nonneg (|x i| - 1)]
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp
    (Real.pow_div_factorial_le_exp (1 + ‖x‖) (by positivity) m)
  calc
    _ ≤ Real.exp (1 + ‖x‖) * m.factorial * Real.exp (exponent x) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = (m.factorial : ℝ) * Real.exp (1 + ‖x‖ + exponent x) := by
      rw [Real.exp_add (1 + ‖x‖)]
      ring
    _ ≤ _ := by gcongr; unfold exponent; linarith

/- Repeated differentiation preserves a Gaussian factor times a function
of polynomial growth. The bound is uniform even for the sup norm on Vec. -/
private theorem kernel_decay {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : Vec n → F} (hp : Function.HasTemperateGrowth p) (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec n, (1 + ‖x‖)^m *
      ‖iteratedFDeriv ℝ k (fun y => Real.exp (exponent y) • p y) x‖ ≤ C := by
  induction k generalizing F with
  | zero =>
    obtain ⟨l, C, hC, h⟩ := hp.norm_iteratedFDeriv_le_uniform 0
    refine ⟨C * ((m+l).factorial * Real.exp 2), by positivity, fun x => ?_⟩
    have hx := h 0 le_rfl x
    rw [norm_iteratedFDeriv_zero] at hx
    rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ (1+‖x‖)^m * (Real.exp (exponent x) * (C * (1+‖x‖)^l)) := by gcongr
      _ = C * ((1+‖x‖)^(m+l) * Real.exp (exponent x)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_decay _ _) hC
  | succ k ih =>
    let q : Vec n → Vec n →L[ℝ] F := fun x =>
      fderiv ℝ p x + (fderiv ℝ exponent x).smulRight (p x)
    have he := exponent_temperate n
    have hq : Function.HasTemperateGrowth q :=
      (derivative_temperate hp).add
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Vec n) F).bilinear_hasTemperateGrowth
          (derivative_temperate he) hp)
    have hd : fderiv ℝ (fun y => Real.exp (exponent y) • p y) =
        fun x => Real.exp (exponent x) • q x := by
      funext x
      have h := he.1.differentiable (by simp) x
      rw [fderiv_fun_smul h.exp (hp.1.differentiable (by simp) x), fderiv_exp h]
      ext v
      simp [q, smul_add, mul_smul]
    simp_rw [← norm_iteratedFDeriv_fderiv, hd]
    exact ih hq

private def kernel (y : Vec n) := ∏ i, gaussianPDFReal 0 1 (y i)

private theorem kernel_formula :
    (kernel (n := n)) = fun x => Real.exp (exponent x) •
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ n : ℝ) := by
  funext x
  simp only [kernel, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, smul_eq_mul, exponent, normSq, ← Finset.sum_div, Finset.sum_neg_distrib]
  ring_nf

private theorem kernel_smooth (n : ℕ) : ContDiff ℝ ∞ (kernel (n := n)) := by
  rw [kernel_formula]
  exact (exponent_temperate n).1.exp.smul contDiff_const

private theorem kernel_bound (n m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec n, (1 + ‖x‖)^m * ‖iteratedFDeriv ℝ k kernel x‖ ≤ C := by
  rw [kernel_formula]
  exact kernel_decay (Function.HasTemperateGrowth.const _) m k

private theorem kernel_nonneg (x : Vec n) : 0 ≤ kernel x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

private theorem kernel_integrable (n : ℕ) : Integrable (kernel (n := n)) volume :=
  Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1)
    (fun _ => integrable_gaussianPDFReal _ _)

private theorem normal_density (n : ℕ) :
    normal n = volume.withDensity (fun y => ENNReal.ofReal (kernel y)) := by
  apply Measure.pi_eq
  intro s hs
  have hi := kernel_integrable n
  rw [withDensity_apply' _ _, ← ofReal_integral_eq_lintegral_ofReal hi.restrict
    (ae_of_all _ kernel_nonneg), volume_pi, Measure.restrict_pi_pi]
  change ENNReal.ofReal (∫ x : Vec n, ∏ i, gaussianPDFReal 0 1 (x i)
    ∂Measure.pi (fun i => volume.restrict (s i))) = _
  rw [integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1)]
  simp_rw [gaussianReal_apply_eq_integral _ one_ne_zero]
  have hprod (S : Finset (Fin n)) :
      ENNReal.ofReal (∏ i ∈ S, ∫ y in s i, gaussianPDFReal 0 1 y) =
        ∏ i ∈ S, ENNReal.ofReal (∫ y in s i, gaussianPDFReal 0 1 y) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, ENNReal.ofReal_mul
        (integral_nonneg (gaussianPDFReal_nonneg _ _)), ih]
  exact hprod _

private theorem integral_kernel (v : Scalar n) :
    (∫ y, v y ∂normal n) = ∫ y, kernel y * v y := by
  rw [normal_density, integral_withDensity_eq_integral_toReal_smul
    (kernel_smooth n).continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ =>
      ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (kernel_nonneg _), smul_eq_mul]

end Kernel

private abbrev correlations : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private def noise (r : ℝ) := Real.sqrt (1 - r^2)

private theorem noise_cont : Continuous noise := by unfold noise; fun_prop

private theorem corr_ae : ∀ᵐ r ∂correlations, r ∈ Ico (0 : ℝ) 1 := by
  unfold correlations
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
  exact ae_restrict_mem measurableSet_Ico

private theorem noise_bounds {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    0 < noise r ∧ noise r ≤ 1 := by
  unfold noise
  constructor
  · exact Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2])
  · exact Real.sqrt_le_one.mpr (by nlinarith)

private theorem bounded_integrable {C : ℝ} (hc : Continuous u) (hb : ∀ x, ‖u x‖ ≤ C)
    (x : Vec n) : Integrable (fun t : ℝ × Vec n => u (noise t.1 • t.2 + t.1 • x))
      (correlations.prod (normal n)) := by
  have hm : Continuous (fun t : ℝ × Vec n => noise t.1 • t.2 + t.1 • x) :=
    ((noise_cont.comp continuous_fst).smul continuous_snd).add
      (continuous_fst.smul continuous_const)
  exact Integrable.of_bound (hc.comp hm).aestronglyMeasurable C
    (ae_of_all _ fun _ => hb _)

private theorem R_product {C : ℝ} (hc : Continuous u) (hb : ∀ x, ‖u x‖ ≤ C) (x : Vec n) :
    R u x = ∫ t : ℝ × Vec n, u (noise t.1 • t.2 + t.1 • x) ∂correlations.prod (normal n) := by
  rw [integral_prod _ (bounded_integrable hc hb x)]
  simp only [R, noise, correlations, add_comm]

theorem R_smooth_compact (hc : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    ContDiff ℝ ∞ (R u) := by
  obtain ⟨C, hC⟩ := hc.continuous.bounded_above_of_compact_support hk
  have hb : ∀ x, ‖u x‖ ≤ C := hC
  have h := noise_cont
  rw [← contDiffOn_univ, show R u = _ from funext (R_product hc.continuous hb)]
  have h1 := smooth_affine_integral (μ := correlations.prod (normal n))
    (a := fun t => noise t.1 • t.2) (s := Prod.fst) (b := fun _ => 1)
    hc isOpen_univ (by fun_prop) measurable_fst measurable_const
  simp only [one_smul] at h1
  apply h1
  intro k
  obtain ⟨D, _, hd⟩ := hk.exists_bound_iteratedFDeriv hc k
  refine ⟨fun _ => D, integrable_const _, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae corr_ae] with t ht x _
  rw [norm_one, one_mul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2.le)).trans
    (hd k le_rfl _)

private theorem kernel_change (u : Scalar n) (x : Vec n) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    (∫ y, u (r • x + noise r • y) ∂normal n) =
      ∫ z, ((noise r ^ n)⁻¹ * u z) • kernel ((noise r)⁻¹ • z + (-(noise r)⁻¹ * r) • x) := by
  have h := (noise_bounds hr).1
  rw [integral_kernel, ← integral_add_left_eq_self
    (fun z => ((noise r ^ n)⁻¹ * u z) • kernel ((noise r)⁻¹ • z + (-(noise r)⁻¹ * r) • x))
    (r • x)]
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun z => u (r • x + z) * kernel ((noise r)⁻¹ • z)) (noise r) (hR := h.le)
  simp only [inv_smul_smul₀ h.ne', Module.finrank_pi, Fintype.card_fin, smul_eq_mul] at he
  have hcancel (a b : Vec n) : a + b + -a = b := by abel
  simp only [smul_add, neg_mul, neg_smul, mul_smul, hcancel, smul_eq_mul, mul_assoc,
    integral_const_mul]
  simpa only [mul_comm] using he

private theorem decay_integrable (n m : ℕ) (hm : n < m) :
    Integrable (fun z : Vec n => ((1 + ‖z‖)^m)⁻¹) := by
  have h : (Module.finrank ℝ (Vec n) : ℝ) < (m : ℝ) := by simpa [Vec] using hm
  simpa only [fun z : Vec n => Real.rpow_neg (by positivity : 0 ≤ 1 + ‖z‖),
    Real.rpow_natCast] using (integrable_one_add_norm (μ := volume) h)

private theorem far_distance {M r : ℝ} {x z : Vec n} (hr : r ∈ Ico (0 : ℝ) 1)
    (hx : ‖x‖ < M) (hz : 2*M + 1 < ‖z‖) :
    (noise r)⁻¹ * (1 + ‖z‖) ≤
      2 * (1 + ‖(noise r)⁻¹ • z + (-(noise r)⁻¹ * r) • x‖) := by
  have h := (noise_bounds hr).1
  have hx' : ‖r • x‖ < M := by
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hr.2.le) hx
  have hz' : 1 + ‖z‖ ≤ 2 * ‖z - r • x‖ := by
    linarith [norm_sub_norm_le z (r • x)]
  rw [neg_mul, neg_smul, mul_smul, ← sub_eq_add_neg, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
  linarith [mul_le_mul_of_nonneg_left hz' (inv_nonneg.mpr h.le)]

private theorem far_bound {C M : ℝ} (hb : ∀ z, ‖u z‖ ≤ C)
    (hz : ∀ z, ‖z‖ ≤ 2*M + 1 → u z = 0) (k : ℕ) :
    ∃ D : ℝ × Vec n → ℝ, Integrable D (correlations.prod volume) ∧
      ∀ᵐ t ∂correlations.prod (volume : Measure (Vec n)), ∀ x ∈ Metric.ball (0 : Vec n) M,
        ‖(noise t.1 ^ n)⁻¹ * u t.2‖ * ‖-(noise t.1)⁻¹ * t.1‖ ^ k *
          ‖iteratedFDeriv ℝ k kernel
            ((noise t.1)⁻¹ • t.2 + (-(noise t.1)⁻¹ * t.1) • x)‖ ≤ D t := by
  let m := n+k+1
  obtain ⟨B, hB, hb'⟩ := kernel_bound n m k
  have hC := (norm_nonneg _).trans (hb 0)
  refine ⟨fun t => (C * 2^m * B) * ((1 + ‖t.2‖)^m)⁻¹,
    ((decay_integrable n m (by unfold m; omega)).const_mul _).comp_snd _, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae corr_ae] with t ht x hx
  obtain ⟨r, z⟩ := t
  change r ∈ Ico (0 : ℝ) 1 at ht
  simp only
  by_cases hzero : ‖z‖ ≤ 2*M + 1
  · rw [hz z hzero, mul_zero, norm_zero, zero_mul, zero_mul]
    positivity
  obtain ⟨hs, hs'⟩ := noise_bounds ht
  let y := (noise r)⁻¹ • z + (-(noise r)⁻¹ * r) • x
  have ha := far_distance ht (mem_ball_zero_iff.mp hx) (lt_of_not_ge hzero)
  have ht' : ‖-(noise r)⁻¹ * r‖ ≤ (noise r)⁻¹ := by
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_right (by positivity) ht.2.le
  have hpow : (noise r)⁻¹ ^ (n + k) ≤ (noise r)⁻¹ ^ m :=
    pow_le_pow_right₀ (one_le_inv₀ hs |>.mpr hs') (Nat.le_succ _)
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (noise r ^ n)⁻¹), ← inv_pow,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((noise r)⁻¹ ^ n * C * (noise r)⁻¹ ^ k) *
        ‖iteratedFDeriv ℝ k kernel y‖ * (1 + ‖z‖)^m := by gcongr; exact hb z
    _ = C * ((noise r)⁻¹ ^ (n+k) * (1 + ‖z‖)^m) *
        ‖iteratedFDeriv ℝ k kernel y‖ := by rw [pow_add]; ring
    _ ≤ C * ((noise r)⁻¹ ^ m * (1 + ‖z‖)^m) * ‖iteratedFDeriv ℝ k kernel y‖ := by gcongr
    _ ≤ C * (2 * (1 + ‖y‖))^m * ‖iteratedFDeriv ℝ k kernel y‖ := by
      rw [← mul_pow]
      gcongr
    _ = C * 2^m * ((1 + ‖y‖)^m * ‖iteratedFDeriv ℝ k kernel y‖) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb' y) (by positivity)

/- If the data vanish around the ball, move all derivatives onto the
Gaussian kernel. Its decay offsets every inverse power of the noise. -/
private theorem R_smooth_far {C M : ℝ} (hc : Continuous u) (hb : ∀ z, ‖u z‖ ≤ C)
    (hz : ∀ z, ‖z‖ ≤ 2*M + 1 → u z = 0) :
    ContDiffOn ℝ ∞ (R u) (Metric.ball 0 M) := by
  let a := fun t : ℝ × Vec n => (noise t.1)⁻¹ • t.2
  let s := fun t : ℝ × Vec n => -(noise t.1)⁻¹ * t.1
  let b := fun t : ℝ × Vec n => (noise t.1 ^ n)⁻¹ * u t.2
  have hn := noise_cont.measurable
  have ha : Measurable a := (hn.comp measurable_fst).inv.smul measurable_snd
  have hs : Measurable s := (hn.comp measurable_fst).inv.neg.mul measurable_fst
  have hb' : Measurable b :=
    ((hn.comp measurable_fst).pow_const n).inv.mul (hc.measurable.comp measurable_snd)
  have hd := far_bound hb hz
  have he : ContDiffOn ℝ ∞ (fun x =>
      ∫ t, b t • kernel (a t + s t • x) ∂correlations.prod volume) (Metric.ball 0 M) :=
    smooth_affine_integral (kernel_smooth n) Metric.isOpen_ball ha hs hb' hd
  refine he.congr fun x hx => ?_
  obtain ⟨D, hD, h0⟩ := hd 0
  have hi : Integrable (fun t => b t • kernel (a t + s t • x)) (correlations.prod volume) := by
    apply hD.mono' (hb'.aestronglyMeasurable.smul
      ((kernel_smooth n).continuous.comp_aestronglyMeasurable
        (ha.add (hs.smul measurable_const)).aestronglyMeasurable))
    filter_upwards [h0] with t ht
    change ‖b t • kernel (a t + s t • x)‖ ≤ D t
    simpa only [b, a, s, norm_smul, pow_zero, mul_one, norm_iteratedFDeriv_zero] using ht x hx
  rw [integral_prod _ hi]
  exact integral_congr_ae (corr_ae.mono fun r hr => kernel_change u x hr)

/-- The integral representative itself is smooth. Localize near each
point before differentiating, with no growth assumption on derivatives. -/
theorem R_smooth {C : ℝ} (hc : ContDiff ℝ ∞ u) (hb : ∀ z, ‖u z‖ ≤ C) :
    ContDiff ℝ ∞ (R u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let M := ‖x‖ + 1
  let χ : ContDiffBump (0 : Vec n) := ⟨2*M+1, 2*M+2, by unfold M; positivity, by linarith⟩
  let v := fun z => χ z * u z
  let w := fun z => u z - v z
  have hv : ContDiff ℝ ∞ v := χ.contDiff.mul hc
  have hk : HasCompactSupport v := χ.hasCompactSupport.mul_right
  have hw : Continuous w := hc.continuous.sub hv.continuous
  have hvb (z : Vec n) : ‖v z‖ ≤ C := by
    unfold v
    rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hb z)
  have hwb (z : Vec n) : ‖w z‖ ≤ C+C := (norm_sub_le _ _).trans (add_le_add (hb z) (hvb z))
  have hz (z : Vec n) (h : ‖z‖ ≤ 2*M+1) : w z = 0 := by
    have he : χ z = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr h)
    simp [w, v, he]
  have he : R u = fun y => R v y + R w y := by
    funext y
    rw [R_product hc.continuous hb, R_product hv.continuous hvb, R_product hw hwb,
      ← integral_add (bounded_integrable hv.continuous hvb y) (bounded_integrable hw hwb y)]
    simp only [w, add_sub_cancel]
  rw [he]
  apply (R_smooth_compact hv hk).contDiffAt.add
  exact (R_smooth_far hw hwb hz).contDiffAt (Metric.isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr (by unfold M; linarith)))

section FirstDerivative

/- A Gaussian translation through a distance at most one has an integrable
Lipschitz majorant independent of the translation. -/
private theorem kernel_shift (n : ℕ) :
    ∃ D : Vec n → ℝ, Integrable D ∧ (∀ y, 0 ≤ D y) ∧
      ∀ y d, ‖d‖ ≤ 1 → ‖kernel (y+d) - kernel y‖ ≤ D y * ‖d‖ := by
  let m := n+1
  obtain ⟨B, hB, h⟩ := kernel_bound n m 1
  let D := fun y : Vec n => 2^m * B * ((1 + ‖y‖)^m)⁻¹
  refine ⟨D, (decay_integrable n m (Nat.lt_succ_self _)).const_mul _,
    fun y => by unfold D; positivity, ?_⟩
  intro y d hd
  have hb (z : Vec n) (hz : z ∈ Metric.closedBall y 1) :
      ‖fderiv ℝ kernel z‖ ≤ D y := by
    have hy : 1 + ‖y‖ ≤ 2 * (1 + ‖z‖) := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hz
      linarith [norm_sub_norm_le y z, norm_nonneg z]
    unfold D
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← norm_iteratedFDeriv_one]
    calc
      _ ≤ ‖iteratedFDeriv ℝ 1 kernel z‖ * (2 * (1 + ‖z‖))^m := by gcongr
      _ = 2^m * ((1 + ‖z‖)^m * ‖iteratedFDeriv ℝ 1 kernel z‖) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h z) (by positivity)
  have hmem : y + d ∈ Metric.closedBall y 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hd
  have hs := (convex_closedBall y (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (kernel_smooth n).differentiable (by simp) z) hb
    (Metric.mem_closedBall_self zero_le_one) hmem
  simpa only [add_sub_cancel_left] using hs

private def average (u : Scalar n) (r : ℝ) (x : Vec n) :=
  ∫ y, u (r • x + noise r • y) ∂normal n

private theorem average_shift {C : ℝ} (hc : Continuous u) (hb : ∀ y, ‖u y‖ ≤ C)
    {D : Vec n → ℝ} (hD : Integrable D)
    (hd : ∀ y d, ‖d‖ ≤ 1 → ‖kernel (y+d) - kernel y‖ ≤ D y * ‖d‖)
    (r : ℝ) (x z d : Vec n) (he : noise r • d = r • (z-x)) (h : ‖d‖ ≤ 1) :
    ‖average u r x - average u r z‖ ≤ ((∫ y, D y) * C) * ‖d‖ := by
  let v := fun y => u (r • z + noise r • y)
  have hm : Continuous v := hc.comp
    (show Continuous (fun y : Vec n => r • z + noise r • y) by fun_prop)
  have hk := kernel_integrable n
  have hv : ∀ᵐ y ∂volume, ‖v y‖ ≤ C := ae_of_all _ fun _ => hb _
  have ha : average u r x = ∫ y, kernel (y+d) * v y := by
    rw [average, integral_kernel, ← integral_add_right_eq_self
      (fun y => kernel y * u (r • x + noise r • y)) d]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hx : r • x + noise r • (y+d) = r • z + noise r • y := by
      rw [smul_add, he, smul_sub]
      abel
    simp only [hx, v]
  rw [ha, average, integral_kernel, ← integral_sub
    ((hk.comp_add_right d).mul_bdd hm.aestronglyMeasurable hv)
    (hk.mul_bdd hm.aestronglyMeasurable hv)]
  rw [← integral_mul_const, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hD.mul_const C).mul_const _)
  refine ae_of_all _ fun y => ?_
  rw [← sub_mul, norm_mul, mul_right_comm (D y)]
  exact mul_le_mul (hd y d h) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (hd y d h))

private theorem average_lipschitz {C : ℝ} (hc : Continuous u) (hb : ∀ y, ‖u y‖ ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r ∈ Ico (0 : ℝ) 1, ∀ x z,
      ‖average u r x - average u r z‖ ≤ L * (noise r)⁻¹ * ‖x-z‖ := by
  obtain ⟨D, hD, _, hd⟩ := kernel_shift n
  have hC := (norm_nonneg _).trans (hb 0)
  let L := max ((∫ y, D y) * C) (C+C)
  have hL : 0 ≤ L := le_trans (by positivity : 0 ≤ C+C) (le_max_right _ _)
  refine ⟨L, hL, fun r hr x z => ?_⟩
  have h := (noise_bounds hr).1
  let d := (noise r)⁻¹ • r • (z-x)
  have hd' : ‖d‖ ≤ (noise r)⁻¹ * ‖x-z‖ := by
    unfold d
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hr.1,
      norm_sub_rev z]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hr.2.le)
      (by positivity)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd' hL)
  rcases le_total ‖d‖ 1 with hsmall | hbig
  · have he : noise r • d = r • (z-x) := smul_inv_smul₀ h.ne' _
    exact (average_shift hc hb hD hd r x z d he hsmall).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hb' (w : Vec n) : ‖average u r w‖ ≤ C := by
      simpa only [average, probReal_univ, one_mul, mul_one] using
        norm_integral_le_of_norm_le_const (μ := normal n)
          (f := fun y => u (r • w + noise r • y)) (ae_of_all _ fun _ => hb _)
    exact (norm_sub_le _ _).trans ((add_le_add (hb' x) (hb' z)).trans
      ((le_max_right _ _).trans (le_mul_of_one_le_right hL hbig)))

private theorem noise_inv_integrable : Integrable (fun r => (noise r)⁻¹) correlations := by
  have hi : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hi' : Integrable (fun r : ℝ => (1-r) ^ (-(1 / 2 : ℝ))) correlations := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    simpa only [sub_zero, sub_self] using (hi.comp_sub_left 1).symm
  apply hi'.mono' noise_cont.measurable.inv.aestronglyMeasurable
  filter_upwards [corr_ae] with r hr
  have hr' : 0 < 1 - r := sub_pos.mpr hr.2
  change ‖(noise r)⁻¹‖ ≤ _
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (noise_bounds hr).1.le),
    Real.rpow_neg hr'.le, ← Real.sqrt_eq_rpow]
  exact (inv_le_inv₀ (noise_bounds hr).1 (Real.sqrt_pos.mpr hr')).mpr
    (Real.sqrt_le_sqrt (by nlinarith [hr.1, hr.2]))

/-- The apparent singularity of the Lipschitz constant at correlation one
is integrable, since the inverse noise is bounded by (1-r)^(-1/2). -/
theorem R_lipschitz {C : ℝ} (hc : Continuous u) (hb : ∀ y, ‖u y‖ ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x z, ‖R u x - R u z‖ ≤ L * ‖x-z‖ := by
  obtain ⟨L, hL, h⟩ := average_lipschitz hc hb
  have hi (x : Vec n) : Integrable (fun r => average u r x) correlations := by
    simpa only [average, add_comm] using (bounded_integrable hc hb x).integral_prod_left
  refine ⟨∫ r, L * (noise r)⁻¹ ∂correlations,
    integral_nonneg (fun r => mul_nonneg hL (inv_nonneg.mpr (Real.sqrt_nonneg _))), ?_⟩
  intro x z
  change ‖(∫ r, average u r x ∂correlations) - ∫ r, average u r z ∂correlations‖ ≤ _
  rw [← integral_sub (hi x) (hi z), ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((noise_inv_integrable.const_mul L).mul_const _)
    (corr_ae.mono fun r hr => h r hr x z)

theorem R_memLp_top {C : ℝ} (hc : ContDiff ℝ ∞ u) (hb : ∀ y, ‖u y‖ ≤ C) :
    MemLp (R u) ⊤ (normal n) :=
  MemLp.of_bound (R_smooth hc hb).continuous.aestronglyMeasurable C
    (ae_of_all _ (Gaussian.R_bounded hb))

theorem R_partial_memLp_top {C : ℝ} (hc : ContDiff ℝ ∞ u) (hb : ∀ y, ‖u y‖ ≤ C)
    (i : Fin n) : MemLp (partialD (R u) i) ⊤ (normal n) := by
  obtain ⟨L, hL, h⟩ := R_lipschitz hc.continuous hb
  apply MemLp.of_bound (continuous_partial (R_smooth hc hb) i).aestronglyMeasurable
    (L * ‖(Pi.single i 1 : Vec n)‖)
  refine ae_of_all _ fun x => ?_
  have hd : ‖fderiv ℝ (R u) x‖ ≤ L :=
    norm_fderiv_le_of_lip' ℝ hL (Eventually.of_forall fun y => h y x)
  exact ((fderiv ℝ (R u) x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

/-- For smooth bounded data the integral representative lies in Gaussian
H¹, even if no integrability of the derivatives of the data is assumed. -/
theorem R_H1 {C : ℝ} (hc : ContDiff ℝ ∞ u) (hb : ∀ y, ‖u y‖ ≤ C) : H1 (R u) :=
  ⟨R_smooth hc hb, (R_memLp_top hc hb).mono_exponent le_top,
    fun i => (R_partial_memLp_top hc hb i).mono_exponent le_top⟩

end FirstDerivative

section Spectral

private theorem R_energy_term (hP : Hermite P) (hu : MemLp u 2 (normal n)) (k : ℕ) :
    (k : ℝ) * Gaussian.inner (P k (R u)) (P k (R u)) =
      (k : ℝ) / ((k : ℝ) + 1)^2 * Gaussian.inner (P k u) (P k u) := by
  rw [hP.mehler _ hu, left_multiple, right_multiple, div_eq_mul_inv, ← inv_pow]
  ring

private theorem multiplier_bound (k : ℕ) : (k : ℝ) / ((k : ℝ) + 1)^2 ≤ 1/4 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((k : ℝ) - 1)]

/-- Summability of the number-operator quadratic form of the resolvent.
This only uses square integrability of the data. -/
theorem R_energy_summable (hP : Hermite P) (hu : MemLp u 2 (normal n)) :
    Summable (fun k : ℕ => (k : ℝ) * Gaussian.inner (P k (R u)) (P k (R u))) := by
  apply Summable.of_nonneg_of_le _ _ ((hP.parseval _ _ hu hu).mul_left (1/4 : ℝ)).summable
  · intro k
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => mul_self_nonneg _)
  · intro k
    rw [R_energy_term hP hu]
    exact mul_le_mul_of_nonneg_right (multiplier_bound k) (integral_nonneg fun _ =>
      mul_self_nonneg _)

/-- The series sums to the actual Dirichlet energy of the integral representative. -/
theorem R_energy_series (hP : Hermite P) {C : ℝ} (hu : H1 u) (hb : ∀ z, ‖u z‖ ≤ C) :
    HasSum (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)^2 * Gaussian.inner (P k u) (P k u))
      (Gaussian.energy (R u) (R u)) := by
  have hr := R_H1 hu.smooth hb
  simpa only [R_energy_term hP hu.square] using hP.gradient _ _ hr hr

/-- The multiplier k/(k+1)² is at most 1/4 in every degree. -/
theorem R_energy_le (hP : Hermite P) {C : ℝ} (hu : H1 u) (hb : ∀ z, ‖u z‖ ≤ C) :
    Gaussian.energy (R u) (R u) ≤ (1/4 : ℝ) * Gaussian.inner u u := by
  apply hasSum_le _ (R_energy_series hP hu hb) ((hP.parseval _ _ hu.square hu.square).mul_left _)
  intro k
  exact mul_le_mul_of_nonneg_right (multiplier_bound k) (integral_nonneg fun _ =>
    mul_self_nonneg _)

end Spectral

section MatrixRegularity

theorem resolvent_bounded {C : ℝ} (hb : ∀ x i j, ‖J x i j‖ ≤ C)
    (x : Vec n) (i j : Fin n) : ‖resolvent J x i j‖ ≤ C :=
  Gaussian.R_bounded (u := fun y => J y i j) (fun y => hb y i j) x

theorem resolvent_H1 {C : ℝ} (hs : Smooth J) (hb : ∀ x i j, ‖J x i j‖ ≤ C)
    (i j : Fin n) : H1 (fun x => resolvent J x i j) :=
  R_H1 (hs i j) (fun y => hb y i j)

theorem resolvent_regular_of_bounds (hs : Smooth J)
    (hb : ∀ i j, ∃ C : ℝ, ∀ x, ‖J x i j‖ ≤ C) :
    Entries (normal n) ⊤ (resolvent J) ∧ GradL2 (normal n) (resolvent J) ∧
      Smooth (resolvent J) := by
  choose C hC using hb
  have hr (i j : Fin n) : H1 (fun x => resolvent J x i j) := R_H1 (hs i j) (hC i j)
  exact ⟨fun i j => R_memLp_top (hs i j) (hC i j),
    fun d i j => (hr i j).grad d, fun i j => (hr i j).smooth⟩

/-- Regularity needed for the resolvent matrix products in Section 3. -/
theorem resolvent_regular {C : ℝ} (hJ : ∀ i j, H1 (fun x => J x i j))
    (hb : ∀ x i j, ‖J x i j‖ ≤ C) :
    Entries (normal n) ⊤ (resolvent J) ∧ GradL2 (normal n) (resolvent J) ∧
      Smooth (resolvent J) :=
  resolvent_regular_of_bounds (fun i j => (hJ i j).smooth) (fun i j => ⟨C, fun x => hb x i j⟩)

private theorem pointwise_bound (hc : Continuous u) (h : MemLp u ⊤ (normal n)) :
    ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C := by
  have ha : (volume : Measure (Vec n)) ≪ normal n := by
    rw [normal_density]
    apply withDensity_absolutelyContinuous'
      (kernel_smooth n).continuous.measurable.ennreal_ofReal.aemeasurable
    refine ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr ?_).ne'
    simp only [kernel_formula, smul_eq_mul]
    positivity
  let _ := ha.isOpenPosMeasure
  have he := h.eLpNorm_lt_top
  rw [eLpNorm_exponent_top h.aestronglyMeasurable, eLpNormEssSup_lt_top_iff_isBoundedUnder] at he
  obtain ⟨C, hC⟩ := he
  have hb : ∀ᵐ x ∂normal n, ‖u x‖ ≤ (C : ℝ) := hC
  refine ⟨C, fun x => ?_⟩
  exact le_on_closure (fun y hy => hy) hc.norm.continuousOn continuous_const.continuousOn
    (Measure.dense_of_ae hb x)

/-- A version using the essential bounds already present in `Tests.TestData`.
Continuity and full support turn those bounds into pointwise bounds. -/
theorem resolvent_regular_of_entries (hs : Smooth J) (hb : Entries (normal n) ⊤ J) :
    Entries (normal n) ⊤ (resolvent J) ∧ GradL2 (normal n) (resolvent J) ∧
      Smooth (resolvent J) :=
  resolvent_regular_of_bounds hs (fun i j => pointwise_bound (hs i j).continuous (hb i j))

/-- Entrywise H¹ for use in `Gaussian.weak_equation` with the same data. -/
theorem resolvent_H1_of_entries (hs : Smooth J) (hb : Entries (normal n) ⊤ J)
    (i j : Fin n) : H1 (fun x => resolvent J x i j) := by
  obtain ⟨C, hC⟩ := pointwise_bound (hs i j).continuous (hb i j)
  exact R_H1 (hs i j) hC

end MatrixRegularity

end SharpSlicing.JacobiChaos

end
