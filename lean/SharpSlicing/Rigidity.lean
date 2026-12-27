-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Uniform

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

/-!
# Rigidity of cube-padded convex bodies

Given an origin-symmetric convex body `K : Set (Vec n)`, padding `K` with the standard cube
`cube k` produces an origin-symmetric convex body `padCube k K : Set (Vec (n + k))`.
We prove that `padCube k K` is a `Body`, and that `Parallelepiped (padCube k K)` implies
`Parallelepiped K` (in particular for `k = 11`, giving `pad_body` and `pad_rigid`).
-/

/-! ### Standard cube properties -/

lemma mem_cube_iff {n : ℕ} {x : Vec n} :
    x ∈ cube n ↔ ∀ i : Fin n, -1 ≤ x i ∧ x i ≤ 1 := by
  simp only [cube, mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma zero_mem_cube (n : ℕ) : (0 : Vec n) ∈ cube n := by
  rw [mem_cube_iff]
  intro _
  simp only [Pi.zero_apply]
  constructor <;> norm_num

lemma one_mem_cube (n : ℕ) : (fun _ : Fin n => (1 : ℝ)) ∈ cube n := by
  rw [mem_cube_iff]
  intro _
  constructor <;> norm_num

lemma neg_mem_cube {n : ℕ} {x : Vec n} (hx : x ∈ cube n) : -x ∈ cube n := by
  rw [mem_cube_iff] at hx ⊢
  intro i
  obtain ⟨h1, h2⟩ := hx i
  simp only [Pi.neg_apply]
  constructor <;> linarith

lemma neg_mem_cube_iff {n : ℕ} {x : Vec n} : -x ∈ cube n ↔ x ∈ cube n :=
  ⟨fun h => by simpa using neg_mem_cube h, neg_mem_cube⟩

lemma isCompact_cube (n : ℕ) : IsCompact (cube n) :=
  isCompact_Icc

lemma convex_cube (n : ℕ) : Convex ℝ (cube n) :=
  convex_Icc _ _

lemma zero_mem_interior_cube (n : ℕ) : (0 : Vec n) ∈ interior (cube n) := by
  rw [mem_interior]
  refine ⟨Metric.ball 0 (1 / 2), ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [mem_cube_iff]
  intro i
  have hi : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
  have hlt : |x i| < 1 / 2 := by
    simpa [Real.norm_eq_abs] using lt_of_le_of_lt hi hx
  rw [abs_lt] at hlt
  constructor <;> linarith

/-! ### Coordinate projections and block splitting -/

def fstProj (n k : ℕ) : Vec (n + k) →ₗ[ℝ] Vec n where
  toFun z i := z (Fin.castAdd k i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sndProj (n k : ℕ) : Vec (n + k) →ₗ[ℝ] Vec k where
  toFun z j := z (Fin.natAdd n j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma fstProj_apply (n k : ℕ) (z : Vec (n + k)) (i : Fin n) :
    fstProj n k z i = z (Fin.castAdd k i) := rfl

@[simp]
lemma sndProj_apply (n k : ℕ) (z : Vec (n + k)) (j : Fin k) :
    sndProj n k z j = z (Fin.natAdd n j) := rfl

def splitLinearEquiv (n k : ℕ) : Vec (n + k) ≃ₗ[ℝ] Vec n × Vec k where
  toFun z := (fstProj n k z, sndProj n k z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := Fin.addCases (motive := fun _ => ℝ) p.1 p.2
  left_inv z := by
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;> simp
  right_inv p := by
    refine Prod.ext ?_ ?_
    · ext i; simp
    · ext j; simp

lemma mem_cube_add_iff {n k : ℕ} {z : Vec (n + k)} :
    z ∈ cube (n + k) ↔ fstProj n k z ∈ cube n ∧ sndProj n k z ∈ cube k := by
  simp only [mem_cube_iff, fstProj_apply, sndProj_apply]
  constructor
  · intro h
    exact ⟨fun i => h (Fin.castAdd k i), fun j => h (Fin.natAdd n j)⟩
  · rintro ⟨h1, h2⟩ idx
    exact Fin.addCases (fun i => h1 i) (fun j => h2 j) idx

/-! ### Cube-padded sets and `Body` preservation -/

/-- Padding `K ⊆ ℝ^n` with the standard cube `[-1, 1]^k` in `ℝ^(n + k)`. -/
def padCube {n : ℕ} (k : ℕ) (K : Set (Vec n)) : Set (Vec (n + k)) :=
  {z : Vec (n + k) |
    (fun i : Fin n => z (Fin.castAdd k i)) ∈ K ∧
    (fun i : Fin k => z (Fin.natAdd n i)) ∈ cube k}

/-- Padding an origin-symmetric convex body `K` with `cube k` produces a `Body` in `ℝ^(n + k)`. -/
theorem padCube_body {n k : ℕ} {K : Set (Vec n)} (hK : Body K) :
    Body (padCube k K) where
  compact := by
    have hcont : Continuous (splitLinearEquiv n k).symm.toLinearMap :=
      (splitLinearEquiv n k).symm.toLinearMap.continuous_of_finiteDimensional
    have himg : padCube k K = (splitLinearEquiv n k).symm '' (K ×ˢ cube k) := by
      ext z
      constructor
      · intro hz
        refine ⟨(fstProj n k z, sndProj n k z), hz, ?_⟩
        exact (splitLinearEquiv n k).symm_apply_apply z
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        have hx' : (fun i : Fin n => (splitLinearEquiv n k).symm (x, y) (Fin.castAdd k i)) = x := by
          ext i; simp [splitLinearEquiv]
        have hy' : (fun j : Fin k => (splitLinearEquiv n k).symm (x, y) (Fin.natAdd n j)) = y := by
          ext j; simp [splitLinearEquiv]
        show (fun i : Fin n => (splitLinearEquiv n k).symm (x, y) (Fin.castAdd k i)) ∈ K ∧
          (fun j : Fin k => (splitLinearEquiv n k).symm (x, y) (Fin.natAdd n j)) ∈ cube k
        rw [hx', hy']
        exact ⟨hx, hy⟩
    rw [himg]
    exact (hK.compact.prod (isCompact_cube k)).image hcont
  convex :=
    (hK.convex.linear_preimage (fstProj n k)).inter
      ((convex_cube k).linear_preimage (sndProj n k))
  symm z := by
    show (fstProj n k z ∈ K ∧ sndProj n k z ∈ cube k) ↔
      (fstProj n k (-z) ∈ K ∧ sndProj n k (-z) ∈ cube k)
    rw [map_neg, map_neg, ← hK.symm, neg_mem_cube_iff]
  full := by
    obtain ⟨x₀, hx₀⟩ := hK.full
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀
    obtain ⟨ε, hε, hball⟩ := hx₀
    let z₀ : Vec (n + k) := Fin.addCases (motive := fun _ => ℝ) x₀ 0
    refine ⟨z₀, mem_interior.mpr ?_⟩
    let δ : ℝ := min ε (1 / 2)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    refine ⟨Metric.ball z₀ δ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hlt_ε : δ ≤ ε := min_le_left _ _
    have hlt_half : δ ≤ 1 / 2 := min_le_right _ _
    constructor
    · apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      rw [pi_norm_lt_iff hε]
      intro i
      have hi : ‖(z - z₀) (Fin.castAdd k i)‖ ≤ ‖z - z₀‖ :=
        norm_le_pi_norm (z - z₀) (Fin.castAdd k i)
      have hzi : ((fun i' : Fin n => z (Fin.castAdd k i')) - x₀) i =
          (z - z₀) (Fin.castAdd k i) := by
        simp [z₀]
      rw [hzi]
      exact lt_of_le_of_lt hi (lt_of_lt_of_le hz hlt_ε)
    · rw [mem_cube_iff]
      intro j
      have hj : ‖(z - z₀) (Fin.natAdd n j)‖ ≤ ‖z - z₀‖ :=
        norm_le_pi_norm (z - z₀) (Fin.natAdd n j)
      have hzj : (z - z₀) (Fin.natAdd n j) = z (Fin.natAdd n j) := by
        simp [z₀]
      rw [hzj, Real.norm_eq_abs] at hj
      have habs : |z (Fin.natAdd n j)| < 1 / 2 :=
        lt_of_le_of_lt hj (lt_of_lt_of_le hz hlt_half)
      rw [abs_lt] at habs
      constructor <;> linarith

def liftFirstEquiv {n : ℕ} (k : ℕ) (A₀ : Vec n ≃ₗ[ℝ] Vec n) :
    Vec (n + k) ≃ₗ[ℝ] Vec (n + k) where
  toFun z := Fin.addCases (motive := fun _ => ℝ) (A₀ (fstProj n k z)) (sndProj n k z)
  map_add' z₁ z₂ := by
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;> simp [map_add]
  map_smul' r z := by
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;> simp [map_smul]
  invFun z := Fin.addCases (motive := fun _ => ℝ) (A₀.symm (fstProj n k z)) (sndProj n k z)
  left_inv z := by
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;> simp [fstProj, sndProj]
  right_inv z := by
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;> simp [fstProj, sndProj]

/-- Padding a centered parallelepiped with `cube k` yields a centered parallelepiped. -/
theorem padCube_parallelepiped {n k : ℕ} {K : Set (Vec n)} (h : Parallelepiped K) :
    Parallelepiped (padCube k K) := by
  obtain ⟨A₀, rfl⟩ := h
  refine ⟨liftFirstEquiv k A₀, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨v, hv, hAv⟩, hz2⟩
    refine ⟨(liftFirstEquiv k A₀).symm z, ?_, (liftFirstEquiv k A₀).apply_symm_apply z⟩
    rw [mem_cube_add_iff]
    refine ⟨?_, ?_⟩
    · have h1 : fstProj n k ((liftFirstEquiv k A₀).symm z) = A₀.symm (fstProj n k z) := by
        ext i; simp [liftFirstEquiv]
      rw [h1]
      have hv' : A₀.symm (fstProj n k z) = v := by
        have hAv' : fstProj n k z = A₀ v := hAv.symm
        rw [hAv']
        exact A₀.symm_apply_apply v
      rwa [hv']
    · have h2 : sndProj n k ((liftFirstEquiv k A₀).symm z) = sndProj n k z := by
        ext j; simp [liftFirstEquiv]
      rwa [h2]
  · rintro ⟨w, hw, rfl⟩
    rw [mem_cube_add_iff] at hw
    refine ⟨⟨fstProj n k w, hw.1, ?_⟩, ?_⟩
    · ext i; simp [liftFirstEquiv]
    · have h2 : (fun j : Fin k => liftFirstEquiv k A₀ w (Fin.natAdd n j)) = sndProj n k w := by
        ext j; simp [liftFirstEquiv]
      rw [h2]
      exact hw.2

/-! ### Maximizing faces on `padCube` and `cube` -/

private lemma eq_of_sum_eq_of_le {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (hle : ∀ i, f i ≤ g i) (hsum : ∑ i, f i = ∑ i, g i) (i : ι) : f i = g i := by
  by_contra hne
  have hlt : f i < g i := lt_of_le_of_ne (hle i) hne
  have : ∑ j, f j < ∑ j, g j :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
  linarith

def sumLast (n k : ℕ) : Vec (n + k) →ₗ[ℝ] ℝ where
  toFun z := ∑ j : Fin k, z (Fin.natAdd n j)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

lemma sumLast_le_of_mem_padCube {n k : ℕ} {K : Set (Vec n)} {z : Vec (n + k)}
    (hz : z ∈ padCube k K) : sumLast n k z ≤ (k : ℝ) := by
  have h2 := mem_cube_iff.mp hz.2
  calc sumLast n k z
      = ∑ j : Fin k, z (Fin.natAdd n j) := rfl
    _ ≤ ∑ _ : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => (h2 j).2
    _ = (k : ℝ) := by simp

lemma mem_padCube_and_sumLast_eq_iff {n k : ℕ} {K : Set (Vec n)} {z : Vec (n + k)} :
    (z ∈ padCube k K ∧ sumLast n k z = (k : ℝ)) ↔
      (fstProj n k z ∈ K ∧ ∀ j : Fin k, z (Fin.natAdd n j) = 1) := by
  constructor
  · rintro ⟨hz, hsum⟩
    refine ⟨hz.1, fun j => ?_⟩
    have h2 := mem_cube_iff.mp hz.2
    have hsum' : ∑ j' : Fin k, z (Fin.natAdd n j') = ∑ _ : Fin k, (1 : ℝ) := by
      simpa [sumLast] using hsum
    exact eq_of_sum_eq_of_le (fun j' => (h2 j').2) hsum' j
  · rintro ⟨hx, hy⟩
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · rw [mem_cube_iff]
      intro j
      rw [hy j]
      constructor <;> norm_num
    · simp [sumLast, hy]

lemma fstProj_image_maxFace {n k : ℕ} {K : Set (Vec n)} :
    fstProj n k '' {z ∈ padCube k K | sumLast n k z = (k : ℝ)} = K := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz.1.1
  · intro hx
    let z : Vec (n + k) := Fin.addCases (motive := fun _ => ℝ) x (fun _ => 1)
    refine ⟨z, ?_, ?_⟩
    · change z ∈ padCube k K ∧ sumLast n k z = (k : ℝ)
      rw [mem_padCube_and_sumLast_eq_iff]
      refine ⟨?_, fun j => by simp [z]⟩
      have hxz : fstProj n k z = x := by ext i; simp [z]
      rwa [hxz]
    · ext i; simp [z]

private def sgnVal (a : ℝ) : ℝ :=
  if 0 < a then 1 else if a < 0 then -1 else 0

private lemma sgnVal_bounds (a : ℝ) : -1 ≤ sgnVal a ∧ sgnVal a ≤ 1 := by
  unfold sgnVal
  split_ifs <;> constructor <;> norm_num

private lemma mul_sgnVal (a : ℝ) : a * sgnVal a = |a| := by
  unfold sgnVal
  split_ifs with h1 h2
  · rw [mul_one, abs_of_pos h1]
  · rw [mul_neg_one, abs_of_neg h2]
  · have ha : a = 0 := by linarith
    simp [ha]

private lemma mul_le_abs_of_Icc {a t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    a * t ≤ |a| := by
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha]; nlinarith
  · rw [abs_of_neg ha]; nlinarith

private lemma eq_sgnVal_of_mul_eq_abs {a t : ℝ} (ha : a ≠ 0) (hmul : a * t = |a|) :
    t = sgnVal a := by
  unfold sgnVal
  split_ifs with h1 h2
  · rw [abs_of_pos h1] at hmul
    nlinarith
  · rw [abs_of_neg h2] at hmul
    nlinarith
  · exfalso
    apply ha
    linarith

private lemma sgnVal_zero : sgnVal 0 = 0 := by
  simp [sgnVal]

private lemma linear_apply_eq_sum {d : ℕ} (ψ : Vec d →ₗ[ℝ] ℝ) (w : Vec d) :
    ψ w = ∑ i : Fin d, ψ (Pi.single i 1) * w i := by
  have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- The maximizing face of a linear functional on `cube d` fixes coordinates with nonzero
coefficients to their signs and lets the remaining `m` coordinates vary freely over `cube m`. -/
lemma cube_maxFace_repr {d : ℕ} (ψ : Vec d →ₗ[ℝ] ℝ) {M : ℝ}
    (hle : ∀ w ∈ cube d, ψ w ≤ M) (hatt : ∃ w₀ ∈ cube d, ψ w₀ = M) :
    ∃ (m : ℕ) (w_fix : Vec d) (E : Vec m →ₗ[ℝ] Vec d),
      Function.Injective E ∧
      {w ∈ cube d | ψ w = M} = (fun v => w_fix + E v) '' cube m := by
  classical
  let c : Fin d → ℝ := fun i => ψ (Pi.single i 1)
  let w_fix : Vec d := fun i => sgnVal (c i)
  have hw_fix_cube : w_fix ∈ cube d := by
    rw [mem_cube_iff]
    intro i
    exact sgnVal_bounds (c i)
  have hψ_w_fix : ψ w_fix = ∑ i : Fin d, |c i| := by
    rw [linear_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact mul_sgnVal (c i)
  have hM_eq : M = ∑ i : Fin d, |c i| := by
    have h1 : ∑ i : Fin d, |c i| ≤ M := hψ_w_fix ▸ hle w_fix hw_fix_cube
    obtain ⟨w₀, hw₀_cube, hw₀_eq⟩ := hatt
    have hw₀_bds := mem_cube_iff.mp hw₀_cube
    have h2 : M ≤ ∑ i : Fin d, |c i| := by
      rw [← hw₀_eq, linear_apply_eq_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_abs_of_Icc (hw₀_bds i).1 (hw₀_bds i).2
    linarith
  let Z := {i : Fin d // c i = 0}
  let m := Fintype.card Z
  let e : Z ≃ Fin m := Fintype.equivFin Z
  let E : Vec m →ₗ[ℝ] Vec d :=
    { toFun := fun v i => if h : c i = 0 then v (e ⟨i, h⟩) else 0
      map_add' := fun v₁ v₂ => by
        ext i; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun r v => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  have hE_inj : Function.Injective E := by
    intro v₁ v₂ hv
    ext j
    let z : Z := e.symm j
    have h1 := congrFun hv z.1
    have hej : e z = j := e.apply_symm_apply j
    simpa [E, z.2, hej] using h1
  refine ⟨m, w_fix, E, hE_inj, ?_⟩
  ext w
  constructor
  · rintro ⟨hw_cube, hψw⟩
    have hw_bds := mem_cube_iff.mp hw_cube
    have h_each : ∀ i : Fin d, c i * w i = |c i| := by
      have hsum : ∑ i : Fin d, c i * w i = ∑ i : Fin d, |c i| := by
        rw [← linear_apply_eq_sum ψ w, hψw, hM_eq]
      exact eq_of_sum_eq_of_le
        (fun i => mul_le_abs_of_Icc (hw_bds i).1 (hw_bds i).2) hsum
    let v : Vec m := fun j => w (e.symm j).1
    refine ⟨v, ?_, ?_⟩
    · rw [mem_cube_iff]
      intro j
      exact hw_bds (e.symm j).1
    · ext i
      simp only [Pi.add_apply, w_fix, E, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hi : c i = 0
      · simp [hi, sgnVal_zero, v]
      · simp [hi, eq_sgnVal_of_mul_eq_abs hi (h_each i)]
  · rintro ⟨v, hv_cube, rfl⟩
    have hv_bds := mem_cube_iff.mp hv_cube
    have hw_in_cube : w_fix + E v ∈ cube d := by
      rw [mem_cube_iff]
      intro i
      simp only [Pi.add_apply, w_fix, E, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hi : c i = 0
      · simpa [hi, sgnVal_zero] using hv_bds (e ⟨i, hi⟩)
      · simpa [hi] using sgnVal_bounds (c i)
    refine ⟨hw_in_cube, ?_⟩
    rw [linear_apply_eq_sum, hM_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change c i * (w_fix i + E v i) = |c i|
    by_cases hi : c i = 0
    · simp [hi]
    · have hEv : E v i = 0 := by simp [E, hi]
      rw [hEv, add_zero]
      exact mul_sgnVal (c i)

/-! ### Removing translation and upgrading to a linear equivalence -/

/-- If an origin-symmetric convex body `K` is a translate of the linear image of a cube,
central symmetry and convexity eliminate the translation so `K = L '' cube m`. -/
lemma eq_linear_image_cube_of_translate {m n : ℕ} {K : Set (Vec n)}
    (hK : Body K) (x₀ : Vec n) (L : Vec m →ₗ[ℝ] Vec n)
    (hrepr : K = (fun v => x₀ + L v) '' cube m) :
    K = L '' cube m := by
  ext x
  constructor
  · intro hx
    have hnx : -x ∈ K := (hK.symm x).mp hx
    rw [hrepr] at hx hnx
    obtain ⟨v₁, hv₁, hx₁⟩ := hx
    obtain ⟨v₂, hv₂, hx₂⟩ := hnx
    let v : Vec m := (1 / 2 : ℝ) • (v₁ - v₂)
    refine ⟨v, ?_, ?_⟩
    · rw [mem_cube_iff] at hv₁ hv₂ ⊢
      intro j
      obtain ⟨h11, h12⟩ := hv₁ j
      obtain ⟨h21, h22⟩ := hv₂ j
      simp only [v, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      constructor <;> linarith
    · have hLv : L v = (1 / 2 : ℝ) • (L v₁ - L v₂) := by
        simp [v, map_smul, map_sub]
      rw [hLv]
      ext i
      have h1i := congrFun hx₁ i
      have h2i := congrFun hx₂ i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1i h2i ⊢
      linarith
  · rintro ⟨v, hv, rfl⟩
    have hnv : -v ∈ cube m := neg_mem_cube hv
    have hp₁ : x₀ + L v ∈ K := by
      rw [hrepr]; exact ⟨v, hv, rfl⟩
    have hp₂' : x₀ + L (-v) ∈ K := by
      rw [hrepr]; exact ⟨-v, hnv, rfl⟩
    have hp₂ : -(x₀ + L (-v)) ∈ K := (hK.symm _).mp hp₂'
    have hmid : (1 / 2 : ℝ) • (x₀ + L v) + (1 / 2 : ℝ) • (-(x₀ + L (-v))) ∈ K :=
      hK.convex hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
    have heq : (1 / 2 : ℝ) • (x₀ + L v) + (1 / 2 : ℝ) • (-(x₀ + L (-v))) = L v := by
      rw [map_neg]
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [heq] at hmid

/-- Any linear map whose range contains a set with nonempty interior is surjective. -/
lemma surjective_of_interior_nonempty_subset_range {m n : ℕ} {K : Set (Vec n)}
    (hfull : (interior K).Nonempty) (L : Vec m →ₗ[ℝ] Vec n)
    (hsub : K ⊆ Set.range L) :
    Function.Surjective L := by
  obtain ⟨x₁, hx₁⟩ := hfull
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₁
  obtain ⟨ε, hε, hball⟩ := hx₁
  have hx₁_mem : x₁ ∈ LinearMap.range L := hsub (hball (Metric.mem_ball_self hε))
  intro y
  let t : ℝ := ε / (2 * (1 + ‖y‖))
  have hdenom : 0 < 2 * (1 + ‖y‖) := by positivity
  have ht_pos : 0 < t := div_pos hε hdenom
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hball_y : x₁ + t • y ∈ Metric.ball x₁ ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht_pos]
    have hfrac : ‖y‖ / (2 * (1 + ‖y‖)) < 1 :=
      (div_lt_one hdenom).mpr (by linarith [norm_nonneg y])
    calc t * ‖y‖
        = ε * (‖y‖ / (2 * (1 + ‖y‖))) := by dsimp [t]; ring
      _ < ε * 1 := mul_lt_mul_of_pos_left hfrac hε
      _ = ε := mul_one ε
  have hxy_mem : x₁ + t • y ∈ LinearMap.range L := hsub (hball hball_y)
  have hty_mem : t • y ∈ LinearMap.range L := by
    have hsub_mem := Submodule.sub_mem (LinearMap.range L) hxy_mem hx₁_mem
    simpa using hsub_mem
  have hy_mem : y ∈ LinearMap.range L := by
    have hsmul_mem := Submodule.smul_mem (LinearMap.range L) t⁻¹ hty_mem
    rwa [inv_smul_smul₀ ht_ne] at hsmul_mem
  exact hy_mem

/-- If `K ⊆ ℝ^n` is the image of `cube m` under a linear equivalence `Vec m ≃ₗ[ℝ] Vec n`,
dimension equality forces `m = n`, so `K` is a centered parallelepiped. -/
lemma parallelepiped_of_linearEquiv_cube {m n : ℕ} {K : Set (Vec n)}
    (L : Vec m ≃ₗ[ℝ] Vec n) (hK : K = L '' cube m) :
    Parallelepiped K := by
  have hmn : m = n := by
    have h := L.finrank_eq
    simpa [Vec, Module.finrank_fintype_fun_eq_card] using h
  subst hmn
  exact ⟨L, hK⟩

/-! ### Main rigidity theorems -/

/-- Rigidity under cube padding: if `padCube k K` is a centered parallelepiped for a `Body K`,
then `K` itself is a centered parallelepiped. -/
theorem padCube_rigid {n k : ℕ} {K : Set (Vec n)} (hK : Body K)
    (h : Parallelepiped (padCube k K)) :
    Parallelepiped K := by
  obtain ⟨A, hA⟩ := h
  let φ : Vec (n + k) →ₗ[ℝ] ℝ := sumLast n k
  let ψ : Vec (n + k) →ₗ[ℝ] ℝ := φ.comp A.toLinearMap
  have hψ_le : ∀ w ∈ cube (n + k), ψ w ≤ (k : ℝ) := by
    intro w hw
    have hAw : A w ∈ padCube k K := by
      rw [hA]; exact ⟨w, hw, rfl⟩
    exact sumLast_le_of_mem_padCube hAw
  have hKne : K.Nonempty := hK.full.mono interior_subset
  have hψ_att : ∃ w₀ ∈ cube (n + k), ψ w₀ = (k : ℝ) := by
    obtain ⟨x₀, hx₀⟩ := hKne
    let z₀ : Vec (n + k) := Fin.addCases (motive := fun _ => ℝ) x₀ (fun _ => 1)
    have hz₀ : z₀ ∈ padCube k K ∧ φ z₀ = (k : ℝ) := by
      rw [mem_padCube_and_sumLast_eq_iff]
      refine ⟨?_, fun j => by simp [z₀]⟩
      have hxz : fstProj n k z₀ = x₀ := by ext i; simp [z₀]
      rwa [hxz]
    have hz₀_img : z₀ ∈ A '' cube (n + k) := hA ▸ hz₀.1
    obtain ⟨w₀, hw₀, hAw₀⟩ := hz₀_img
    exact ⟨w₀, hw₀, by simp [ψ, hAw₀, hz₀.2]⟩
  obtain ⟨m, w_fix, E, hE_inj, hG⟩ := cube_maxFace_repr ψ hψ_le hψ_att
  have hAG : A '' {w ∈ cube (n + k) | ψ w = (k : ℝ)} =
      {z ∈ padCube k K | φ z = (k : ℝ)} := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hψw⟩, rfl⟩
      refine ⟨?_, hψw⟩
      rw [hA]; exact ⟨w, hw, rfl⟩
    · rintro ⟨hz, hφz⟩
      rw [hA] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨w, ⟨hw, hφz⟩, rfl⟩
  let x₀ : Vec n := fstProj n k (A w_fix)
  let L : Vec m →ₗ[ℝ] Vec n := (fstProj n k).comp (A.toLinearMap.comp E)
  have hK_trans : K = (fun v => x₀ + L v) '' cube m := by
    calc K
        = fstProj n k '' {z ∈ padCube k K | φ z = (k : ℝ)} :=
            fstProj_image_maxFace.symm
      _ = fstProj n k '' (A '' {w ∈ cube (n + k) | ψ w = (k : ℝ)}) := by
            rw [hAG]
      _ = fstProj n k '' (A '' ((fun v => w_fix + E v) '' cube m)) := by
            rw [hG]
      _ = (fun v => x₀ + L v) '' cube m := by
            ext y
            simp [x₀, L, map_add]
  have hK_lin : K = L '' cube m :=
    eq_linear_image_cube_of_translate hK x₀ L hK_trans
  have hw_fix_G : w_fix ∈ {w ∈ cube (n + k) | ψ w = (k : ℝ)} := by
    rw [hG]
    exact ⟨0, zero_mem_cube m, by simp⟩
  have hAw_fix_F : A w_fix ∈ padCube k K ∧ φ (A w_fix) = (k : ℝ) := by
    have : A w_fix ∈ {z ∈ padCube k K | φ z = (k : ℝ)} := by
      rw [← hAG]; exact ⟨w_fix, hw_fix_G, rfl⟩
    exact this
  have hAw_fix_snd : ∀ j : Fin k, (A w_fix) (Fin.natAdd n j) = 1 :=
    (mem_padCube_and_sumLast_eq_iff.mp hAw_fix_F).2
  have hAE_snd : ∀ v : Vec m, ∀ j : Fin k, (A (E v)) (Fin.natAdd n j) = 0 := by
    intro v j
    let D : ℝ := 1 + ∑ l : Fin m, |v l|
    have hsum_nonneg : 0 ≤ ∑ l : Fin m, |v l| :=
      Finset.sum_nonneg fun l _ => abs_nonneg (v l)
    have hD_pos : 0 < D := by dsimp [D]; linarith
    let r : ℝ := D⁻¹
    have hr_pos : 0 < r := inv_pos.mpr hD_pos
    have hrv_cube : r • v ∈ cube m := by
      rw [mem_cube_iff]
      intro l
      have hl_le : |v l| ≤ ∑ l' : Fin m, |v l'| :=
        Finset.single_le_sum (fun l' _ => abs_nonneg (v l')) (Finset.mem_univ l)
      have habs : |r * v l| ≤ 1 := by
        rw [abs_mul, abs_of_pos hr_pos]
        have hdiv : r * |v l| = |v l| / D := by dsimp [r]; ring
        rw [hdiv, div_le_one hD_pos]
        dsimp [D]; linarith
      have hbounds := abs_le.mp habs
      simpa [Pi.smul_apply, smul_eq_mul] using hbounds
    have hw_rv_G : w_fix + E (r • v) ∈ {w ∈ cube (n + k) | ψ w = (k : ℝ)} := by
      rw [hG]; exact ⟨r • v, hrv_cube, rfl⟩
    have hA_rv_F : A (w_fix + E (r • v)) ∈ padCube k K ∧
        φ (A (w_fix + E (r • v))) = (k : ℝ) := by
      have : A (w_fix + E (r • v)) ∈ {z ∈ padCube k K | φ z = (k : ℝ)} := by
        rw [← hAG]; exact ⟨w_fix + E (r • v), hw_rv_G, rfl⟩
      exact this
    have hj1 : (A (w_fix + E (r • v))) (Fin.natAdd n j) = 1 :=
      (mem_padCube_and_sumLast_eq_iff.mp hA_rv_F).2 j
    have hj_exp : (A (w_fix + E (r • v))) (Fin.natAdd n j) =
        (A w_fix) (Fin.natAdd n j) + r * (A (E v)) (Fin.natAdd n j) := by
      simp [map_add, map_smul]
    rw [hj_exp, hAw_fix_snd j] at hj1
    have hmul0 : r * (A (E v)) (Fin.natAdd n j) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hr_pos)
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hAEv : A (E v) = 0 := by
      ext idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · exact congrFun hv i
      · exact hAE_snd v j
    have hEv : E v = 0 := A.injective (by simpa using hAEv)
    exact hE_inj (by simpa using hEv)
  have hK_sub : K ⊆ Set.range L := by
    rw [hK_lin]
    exact Set.image_subset_range L (cube m)
  have hL_surj : Function.Surjective L :=
    surjective_of_interior_nonempty_subset_range hK.full L hK_sub
  let L_equiv : Vec m ≃ₗ[ℝ] Vec n := LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
  exact parallelepiped_of_linearEquiv_cube L_equiv hK_lin

theorem padCube_parallelepiped_iff {n k : ℕ} {K : Set (Vec n)} (hK : Body K) :
    Parallelepiped (padCube k K) ↔ Parallelepiped K :=
  ⟨padCube_rigid hK, padCube_parallelepiped⟩

/-! ### Dimension `n + 11` instantiations -/

/-- Padding a `Body K` in dimension `n` with `cube 11` produces a `Body` in dimension `n + 11`. -/
theorem pad_body {n : ℕ} {K : Set (Vec n)} (hK : Body K) :
    Body {z : Vec (n + 11) |
      (fun i : Fin n => z (Fin.castAdd 11 i)) ∈ K ∧
      (fun i : Fin 11 => z (Fin.natAdd n i)) ∈ cube 11} :=
  padCube_body hK

/-- Rigidity in dimension `n + 11`: if `K × [-1, 1]^11` is a centered parallelepiped for a
`Body K`, then `K` is a centered parallelepiped. -/
theorem pad_rigid {n : ℕ} {K : Set (Vec n)} (hK : Body K)
    (h : Parallelepiped {z : Vec (n + 11) |
      (fun i : Fin n => z (Fin.castAdd 11 i)) ∈ K ∧
      (fun i : Fin 11 => z (Fin.natAdd n i)) ∈ cube 11}) :
    Parallelepiped K :=
  padCube_rigid hK h

/-- Converse of `pad_rigid`: padding a centered parallelepiped with `cube 11` gives a
centered parallelepiped. -/
theorem pad_parallelepiped {n : ℕ} {K : Set (Vec n)} (h : Parallelepiped K) :
    Parallelepiped {z : Vec (n + 11) |
      (fun i : Fin n => z (Fin.castAdd 11 i)) ∈ K ∧
      (fun i : Fin 11 => z (Fin.natAdd n i)) ∈ cube 11} :=
  padCube_parallelepiped h

/-- Equivalence of `Parallelepiped` before and after padding a `Body K` with `cube 11`. -/
theorem pad_parallelepiped_iff {n : ℕ} {K : Set (Vec n)} (hK : Body K) :
    Parallelepiped {z : Vec (n + 11) |
      (fun i : Fin n => z (Fin.castAdd 11 i)) ∈ K ∧
      (fun i : Fin 11 => z (Fin.natAdd n i)) ∈ cube 11} ↔ Parallelepiped K :=
  padCube_parallelepiped_iff hK

/-- Existential packaging of the `n + 11` cube-padded body and its rigidity property. -/
theorem exists_pad_body_rigid {n : ℕ} {K : Set (Vec n)} (hK : Body K) :
    ∃ B : Set (Vec (n + 11)),
      B = {z : Vec (n + 11) |
        (fun i : Fin n => z (Fin.castAdd 11 i)) ∈ K ∧
        (fun i : Fin 11 => z (Fin.natAdd n i)) ∈ cube 11} ∧
      Body B ∧ (Parallelepiped B → Parallelepiped K) :=
  ⟨_, rfl, pad_body hK, pad_rigid hK⟩

end SharpSlicing

end
