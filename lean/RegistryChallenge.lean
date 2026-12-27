-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

/-!
# Quadratic variance and slicing for even log-concave densities

The seven statements use the conclusion predicates below.
Each analytic input is a named proposition supplied as a theorem argument.
Throughout, each law uses the upper semicontinuous representative.
Bodies are compact, convex, origin-symmetric and have nonempty interior.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

/-! ## Densities, convex bodies and the gamma observation -/

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Density (n : ℕ) := Vec n → ℝ

variable {n : ℕ}

/-- Upper semicontinuous representative of an even log-concave probability density.
Concavity is imposed only where the density is strictly positive. -/
structure Law (f : Density n) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  upper : UpperSemicontinuous f
  even : ∀ x, f (-x) = f x
  concave : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x))
  mass : (∫ x, f x) = 1

/-- An origin-symmetric convex body has nonempty interior. -/
structure Body (K : Set (Vec n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  symm : ∀ x, x ∈ K ↔ -x ∈ K
  full : (interior K).Nonempty

def cube (n : ℕ) : Set (Vec n) := Icc (fun _ => -1) (fun _ => 1)

def Parallelepiped (K : Set (Vec n)) : Prop :=
  ∃ A : Vec n ≃ₗ[ℝ] Vec n, K = A '' cube n

def uniform (K : Set (Vec n)) : Density n :=
  K.indicator (fun _ => (volume.real K)⁻¹)

def UniformLaw (f : Density n) : Prop :=
  ∃ K, Body K ∧ f = uniform K

def BoxLaw (f : Density n) : Prop :=
  ∃ K, Body K ∧ Parallelepiped K ∧ f = uniform K

def avg (f : Density n) (g : Vec n → ℝ) := ∫ x, g x * f x

def var (f : Density n) (g : Vec n → ℝ) :=
  avg f (fun x => (g x - avg f g)^2)

/-- Under `Law f` the moments are finite and the mean is zero by symmetry.
These second moments are then the covariance entries. -/
def cov (f : Density n) : Mat n :=
  Matrix.of fun i j => avg f (fun x => x i * x j)

def quad (M : Mat n) (x : Vec n) := ∑ i, ∑ j, M i j * x i * x j

def entropy (f : Density n) := -(∫ x, f x * Real.log (f x))

def phi (f : Density n) : ℝ :=
  n * Real.log 12 + Real.log (cov f).det - 2 * entropy f

def gap (f : Density n) := -phi f

/-- Potential on the positive set. Values off it are ignored in expectations.
The fiber excludes zeros of f. The interval density vanishes there. -/
def potential (f : Density n) (x : Vec n) := Real.log (f 0) - Real.log (f x)

def meanV (f : Density n) := avg f (potential f)
def varV (f : Density n) := var f (potential f)
def centered (f : Density n) (x : Vec n) := -Real.log (f x) - entropy f

def powerLaw (f : Density n) (t : ℝ) : Density n :=
  fun x => f x ^ t / (∫ u, f u ^ t)

def width (f : Density n) (s : ℝ) (x : Vec n) := max (1 - s * centered f x) 0

def intervalLaw (f : Density n) (s : ℝ) : Density (n+1) :=
  fun z =>
    let x := fun i : Fin n => z i.castSucc
    if |z (Fin.last n)| + s * centered f x ≤ 1 then
      f x / (2 * avg f (width f s)) else 0

def Slice (n : ℕ) : Prop :=
  ∀ K : Set (Vec n), Body K →
    12 ^ n * (cov (uniform K)).det ≤ volume.real K ^ 2

def BodyEquality (n : ℕ) : Prop :=
  ∀ K : Set (Vec n), Body K →
    (12 ^ n * (cov (uniform K)).det = volume.real K ^ 2 ↔ Parallelepiped K)

def EntropySlice (n : ℕ) : Prop :=
  ∀ f : Density n, Law f → phi f ≤ 0 ∧ (phi f = 0 ↔ BoxLaw f)

def gammaDensity (k : ℕ) := ProbabilityTheory.gammaPDFReal ((k : ℝ) + 1) 1

/-- Density of an independent unit-rate gamma variable of shape k+1 plus tV(X). -/
def observation (f : Density n) (k : ℕ) (t a : ℝ) :=
  avg f (fun x => gammaDensity k (a - t * potential f x))

def entropyR (p : ℝ → ℝ) := -(∫ x, p x * Real.log (p x))

def information (f : Density n) (k : ℕ) (t : ℝ) :=
  entropyR (observation f k t) - entropyR (gammaDensity k)

def fiber (f : Density n) (k : ℕ) (a : ℝ) : Set (Vec (n+k)) :=
  {z | let x := fun i : Fin n => z (Fin.castAdd k i)
       0 < f x ∧ ∀ i : Fin k, potential f x + |z (Fin.natAdd n i)| ≤ a}

def expectedGap (f : Density n) (k : ℕ) :=
  ∫ a in Ioi (0 : ℝ), gap (uniform (fiber f k a)) * observation f k 1 a

/-! ## Conclusions in Sections 1 and 6 -/

/-- Theorem 1.1. -/
def VarianceBound : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f → cov f = 1 →
    ∀ M : Mat n, M.IsSymm → var f (quad M) ≤ (549 / 100) * (M * M).trace

def Improved {n : ℕ} (f : Density n) : Prop :=
  (∃ g : Density n, Law g ∧ phi f < phi g) ∨
  (∃ g : Density (n+1), Law g ∧ phi f < phi g)

def HasMarginal {n : ℕ} (f : Density n) (s : ℝ) : Prop :=
  ∀ x : Vec n, (∫ y : ℝ, intervalLaw f s (Fin.snoc x y)) =
    f x * width f s x / avg f (width f s)

/-- Theorem 1.2, including the side of the power perturbation and the marginal. -/
def StrictImprovement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f → ¬ UniformLaw f →
    Improved f ∧ ∃ d : ℝ, HasDerivAt (fun t => phi (powerLaw f t)) d 1 ∧
      (d ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ |t - 1| < ε ∧
        0 < (t - 1) * d ∧ Law (powerLaw f t) ∧ phi f < phi (powerLaw f t)) ∧
      (d = 0 → ∀ᶠ s in 𝓝[>] (0 : ℝ), Law (intervalLaw f s) ∧
        phi f < phi (intervalLaw f s) ∧ HasMarginal f s)

/-- Corollary 1.3. -/
def EventualStrict : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f → ¬ UniformLaw f →
    ∀ᶠ N : ℕ in atTop, ∃ K : Set (Vec N), Body K ∧ phi f < phi (uniform K)

/-- Corollary 1.4. Each side quantifies over all positive dimensions. -/
def SlicingEquivalence : Prop :=
  (∀ n : ℕ, 1 ≤ n → Slice n ∧ BodyEquality n) ↔
  (∀ n : ℕ, 1 ≤ n → EntropySlice n)

/-- Theorem 6.1. One positive constant works for all positive dimensions
and all even log-concave probability densities in the stated class. -/
def QuantitativeLift : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f →
    ∃ B : Set (Vec (n+11)), Body B ∧
      c * (meanV f / n + Real.log (1 + varV f)) ≤ gap f - gap (uniform B)

def Rigidity (n : ℕ) : Prop :=
  ∀ K : Set (Vec n), Body K →
    12 ^ n * (cov (uniform K)).det = volume.real K ^ 2 → Parallelepiped K

/-- Corollary 6.2. Only the equality claim assumes rigidity in the larger dimension. -/
def Transfer : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → Slice (n+11) → ∀ f : Density n, Law f →
    0 ≤ gap f ∧ (¬ UniformLaw f → 0 < gap f) ∧
      (Rigidity (n+11) → (gap f = 0 ↔ BoxLaw f))

/-- Theorem 6.3. The observation is at time one. -/
def GammaComparison : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f → ∀ k : ℕ, 11 ≤ k →
    information f k 1 / 100 ≤ gap f - expectedGap f k

/-! ## Transport and negative Sobolev norms -/

section TransportData

open ProbabilityTheory
open scoped ContDiff Matrix

def normal (n : ℕ) : Measure (Vec n) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

def densityMeasure (f : Density n) : Measure (Vec n) :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

def partialD (u : Vec n → ℝ) (i : Fin n) (x : Vec n) :=
  fderiv ℝ u x (Pi.single i 1)

def grad (u : Vec n → ℝ) (x : Vec n) : Vec n := fun i => partialD u i x

def jac (T : Vec n → Vec n) (x : Vec n) : Mat n :=
  Matrix.of fun i j => partialD (fun z => T z i) j x

def hessian (V : Vec n → ℝ) := jac (grad V)

def jacSlot (J : Vec n → Mat n) (i : Fin n) (x : Vec n) : Mat n :=
  Matrix.of fun a b => partialD (fun y => J y a b) i x

def normSq (v : Vec n) : ℝ := ∑ i, v i ^ 2
def frobSq (A : Mat n) : ℝ := ∑ i, ∑ j, A i j ^ 2

def hessianBounds (V : Vec n → ℝ) (α β : ℝ) : Prop :=
  ∀ x v : Vec n, α * normSq v ≤ quad (hessian V x) v ∧
    quad (hessian V x) v ≤ β * normSq v

def Regular (f : Density n) (V : Vec n → ℝ) (α β : ℝ) : Prop :=
  Law f ∧ (∀ x, f x = Real.exp (-V x)) ∧ ContDiff ℝ ∞ V ∧
  0 < α ∧ α ≤ β ∧ hessianBounds V α β

/-- The weighted operator in the transport identity acts on the derivative index.
It is different from the unweighted Gaussian number operator. -/
def weightedL (J : Vec n → Mat n) (u : Vec n → ℝ) (x : Vec n) :=
  ∑ i, (x i * ((J x)⁻¹ *ᵥ grad u x) i -
    partialD (fun y => ((J y)⁻¹ *ᵥ grad u y) i) i x)

def curvature (V : Vec n → ℝ) (T : Vec n → Vec n) (x : Vec n) :=
  jac T x * hessian V (T x) * jac T x

def thirdGram (J : Vec n → Mat n) (x : Vec n) : Mat n :=
  Matrix.of fun i j => ((J x)⁻¹ * jacSlot J i x * (J x)⁻¹ * jacSlot J j x).trace

def TransportEquation (V : Vec n → ℝ) (T : Vec n → Vec n) : Prop :=
  ∀ x : Vec n, ∀ i j : Fin n,
    (1 : Mat n) i j - weightedL (jac T) (fun z => jac T z i j) x =
      curvature V T x i j + thirdGram (jac T) x i j

def Transport (f : Density n) (α β : ℝ) (φ : Vec n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ConvexOn ℝ univ φ ∧
  (normal n).map (grad φ) = densityMeasure f ∧
  hessianBounds φ (Real.sqrt β)⁻¹ (Real.sqrt α)⁻¹

/-- Negative Sobolev test class for a probability density. -/
def SobolevTest (f : Density n) (u : Vec n → ℝ) : Prop :=
  LocallyLipschitz u ∧ Integrable (fun x => u x ^ 2 * f x) ∧
  Integrable (fun x => normSq (grad u x) * f x) ∧ avg f (fun x => normSq (grad u x)) ≤ 1

def negSobolevSqLe (f : Density n) (b : Vec n → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ u, SobolevTest f u → (avg f (fun x => b x * u x))^2 ≤ B

def RegularLaw (f : Density n) := ∃ V α β, Regular f V α β

end TransportData

open scoped ContDiff

/-! ## Scalar Gaussian calculus -/

namespace Gaussian

abbrev Scalar (n : ℕ) := Vec n → ℝ

def inner (u v : Scalar n) : ℝ := ∫ x, u x * v x ∂normal n

def R (u : Scalar n) (x : Vec n) : ℝ :=
  ∫ r in Icc (0:ℝ) 1,
    ∫ y, u (r • x + Real.sqrt (1-r^2) • y) ∂normal n

def energy (u v : Scalar n) :=
  ∑ j, inner (partialD u j) (partialD v j)

structure H1 (u : Scalar n) : Prop where
  smooth : ContDiff ℝ ∞ u
  square : MemLp u 2 (normal n)
  grad : ∀ j, MemLp (partialD u j) 2 (normal n)

/-- The scalar Gaussian chaos expansion, written for the real pairing.
The intended P k projects onto total degree k. Only the identities below
are required. Compare Nourdin and Peccati,
§2 (2.27)–(2.30), and Remark 3.6 (3.46). The number operator here is positive.
No transport map or matrix field occurs in these scalar identities. -/
structure Hermite (P : ℕ → Scalar n → Scalar n) : Prop where
  projection : ∀ k u, MemLp u 2 (normal n) → MemLp (P k u) 2 (normal n)
  even : ∀ u, MemLp u 2 (normal n) → (∀ x, u (-x) = u x) →
    ∀ k, Odd k → P k u = 0
  zero : ∀ u, MemLp u 2 (normal n) → P 0 u = fun _ => ∫ x, u x ∂normal n
  parseval : ∀ u v, MemLp u 2 (normal n) → MemLp v 2 (normal n) →
    HasSum (fun k => inner (P k u) (P k v)) (inner u v)
  gradient : ∀ u v, H1 u → H1 v →
    HasSum (fun k : ℕ => (k:ℝ) * inner (P k u) (P k v)) (energy u v)
  shift : ∀ u v, H1 u → H1 v → ∀ k : ℕ,
    (∑ i, inner (P k (partialD u i)) (P k (partialD v i))) =
    ((k:ℝ) + 1) * inner (P (k+1) u) (P (k+1) v)
  mehler : ∀ u, MemLp u 2 (normal n) → ∀ k : ℕ,
    P k (R u) = fun x => ((k:ℝ)+1)⁻¹ * P k u x
  resolvent_L2 : ∀ u, MemLp u 2 (normal n) → MemLp (R u) 2 (normal n)

end Gaussian

open Gaussian in
/-- Each positive dimension has a family satisfying the scalar Hermite identities
above, independent of the target law. The intended witnesses are the total-degree
projections. -/
def GaussianCalculus : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ P : ℕ → Scalar n → Scalar n, Hermite P

/-! ## Transport and weighted Sobolev inputs -/

def FiniteEnergy {n : ℕ} (f u : Density n) : Prop :=
  LocallyLipschitz u ∧ Integrable (fun x => u x ^ 2 * f x) ∧
    Integrable (fun x => normSq (grad u x) * f x)

namespace Published

/-- Kipp and Milman §2 (2.1)–(2.2), Lemma 2.2 (2.6)–(2.9) and Appendix A.1.
Gradient integrability here is for the Jacobian, not either polynomial test. -/
def KippMilman : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (f : Density n) (V : Vec n → ℝ) (α β : ℝ),
    Regular f V α β →
      (∃ φ, Transport f α β φ) ∧
      ∀ φ, Transport f α β φ → TransportEquation V (grad φ) ∧
        Integrable (fun z => ∑ i, frobSq (jacSlot (jac (grad φ)) i z)) (normal n)

/-- Barthe and Klartag, Proposition 10, applied to the subclass of even
probability densities. Each B i is any upper bound on the squared dual norm. -/
def BartheKlartag : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f → ∀ Q : Vec n → ℝ,
    LocallyLipschitz Q → Integrable (fun x => Q x ^ 2 * f x) →
    (∀ i, Integrable (fun x => partialD Q i x ^ 2 * f x)) →
    (∀ i, avg f (partialD Q i) = 0) →
    ∀ B : Fin n → ℝ, (∀ i, negSobolevSqLe f (partialD Q i) (B i)) →
    var f Q ≤ ∑ i, B i

/-- Even approximation and common exponential envelope from Kipp and Milman,
Appendix A.2. No fourth-moment convergence or whitening is part of this input. -/
def KippMilmanApprox : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, Law f →
    ∃ (p : ℕ → Density n) (a b : ℝ), 0 < a ∧ 0 < b ∧
    (∀ j, RegularLaw (p j)) ∧
    (∀ᵐ x ∂volume, Tendsto (fun j => p j x) atTop (𝓝 (f x))) ∧
    (∀ j x, p j x ≤ a * Real.exp (-b * ‖x‖))

/-- Barthe and Klartag, Proposition 27. We use the L² convergence and
convergence of gradient norms from H¹ convergence of the approximants.
The target here is a regular even log-concave probability density. -/
def BartheKlartagDensity : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ f : Density n, RegularLaw f → ∀ u, FiniteEnergy f u →
    ∃ g : ℕ → Density n, (∀ m, ContDiff ℝ ∞ (g m) ∧ HasCompactSupport (g m)) ∧
      Tendsto (fun m => avg f (fun x => (g m x - u x)^2)) atTop (𝓝 0) ∧
      Tendsto (fun m => avg f (fun x => normSq (grad (g m) x))) atTop
        (𝓝 (avg f (fun x => normSq (grad u x))))

end Published

/-! ## Weighted Laplacian and generator range -/

namespace Curvature

def Test (u : Density n) : Prop := ContDiff ℝ 2 u ∧ HasCompactSupport u

/-- The positive weighted Laplacian of the target, with opposite sign to
the generator in Barthe and Klartag. -/
def L (W u : Density n) (x : Vec n) :=
  ∑ i, (partialD W i x * partialD u i x - partialD (partialD u i) i x)

end Curvature

namespace Published
open Curvature

/-- Cordero-Erausquin, Fradelizi and Maurey, Lemma 3, used in Barthe and
Klartag (6). Density of the range of the weighted Laplacian on C² tests
in the space of mean-zero square-integrable functions. -/
def GeneratorDense : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (f W : Density n) (α β : ℝ), Regular f W α β →
    ∀ q : Density n, MemLp q 2 (densityMeasure f) → avg f q = 0 →
    ∃ u : ℕ → Density n, (∀ m, Test (u m)) ∧
      Tendsto (fun m => avg f (fun x => (q x - L W (u m) x)^2)) atTop (𝓝 0)

end Published

/-! ## Compared statements -/

/-- Theorem 1.1. For every positive dimension, an isotropic upper semicontinuous even log-concave
probability density satisfies the quadratic variance bound with constant 5.49
for all real symmetric matrices.
Given KippMilman, GaussianCalculus, BartheKlartag,
BartheKlartagDensity and KippMilmanApprox. -/
theorem theorem_1_1 (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hb : Published.BartheKlartag) (hden : Published.BartheKlartagDensity)
    (ha : Published.KippMilmanApprox) : VarianceBound := by sorry

/-- Theorem 1.2. In each positive dimension a nonuniform upper semicontinuous even log-concave
probability density admits a strict increase of Phi by a power perturbation or
the stated lift with one additional coordinate. For nonzero derivative it
gives the side to perturb. At stationarity it gives the lift and its marginal
for every sufficiently small positive parameter.
Given KippMilman, GaussianCalculus, BartheKlartag,
BartheKlartagDensity and KippMilmanApprox. -/
theorem theorem_1_2 (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hb : Published.BartheKlartag) (hden : Published.BartheKlartagDensity)
    (ha : Published.KippMilmanApprox) : StrictImprovement := by sorry

/-- Corollary 1.3. Each nonuniform upper semicontinuous even log-concave probability density in positive
dimension admits a strict improvement by an origin-symmetric convex body in
every dimension above a threshold that may depend on the density.
Given KippMilman, GaussianCalculus, BartheKlartag,
BartheKlartagDensity and KippMilmanApprox. -/
theorem corollary_1_3 (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hb : Published.BartheKlartag) (hden : Published.BartheKlartagDensity)
    (ha : Published.KippMilmanApprox) : EventualStrict := by sorry

/-- Corollary 1.4. Sharp slicing for origin-symmetric convex bodies and its entropy
form for upper semicontinuous even log-concave probability densities are
equivalent over all positive dimensions. Their conjectured equality cases
are centered parallelepipeds and their uniform laws, respectively.
Given KippMilman, GaussianCalculus, BartheKlartag,
BartheKlartagDensity and KippMilmanApprox. -/
theorem corollary_1_4 (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hb : Published.BartheKlartag) (hden : Published.BartheKlartagDensity)
    (ha : Published.KippMilmanApprox) : SlicingEquivalence := by sorry

/-- Theorem 6.1. For every upper semicontinuous even log-concave probability density of positive
dimension n, one origin-symmetric convex body of dimension n + 11 gives the
quantitative gap improvement with a universal positive constant.
Given KippMilman, GaussianCalculus, BartheKlartagDensity,
GeneratorDense and KippMilmanApprox. -/
theorem theorem_6_1 (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hden : Published.BartheKlartagDensity)
    (hd : Published.GeneratorDense) (ha : Published.KippMilmanApprox) : QuantitativeLift := by sorry

/-- Corollary 6.2. For positive n, the geometric inequality for origin-symmetric
convex bodies in dimension n + 11 implies the entropy inequality for
upper semicontinuous even log-concave probability densities in dimension n, strictly for nonuniform laws. Equality classification also assumes
rigidity in dimension n + 11.
Given KippMilman, GaussianCalculus, BartheKlartagDensity,
GeneratorDense and KippMilmanApprox. -/
theorem corollary_6_2 (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hden : Published.BartheKlartagDensity)
    (hd : Published.GeneratorDense) (ha : Published.KippMilmanApprox) : Transfer := by sorry

/-- Theorem 6.3. For every upper semicontinuous even log-concave probability density in positive
dimension and integer k at least eleven, the expected gap improvement at
time one is at least one hundredth of the information.
Given KippMilman, GaussianCalculus, BartheKlartagDensity,
GeneratorDense and KippMilmanApprox. -/
theorem theorem_6_3 (hk : Published.KippMilman)
    (hspec : GaussianCalculus)
    (hden : Published.BartheKlartagDensity)
    (hd : Published.GeneratorDense) (ha : Published.KippMilmanApprox) : GammaComparison := by sorry

end SharpSlicing

end
