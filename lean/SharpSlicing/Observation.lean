-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.GammaMass

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Observation

variable {n : ℕ}

/-- Conditional density at observation a, normalized by its marginal density. -/
def cond (f : Density n) (k : ℕ) (t a : ℝ) : Density n :=
  fun x => gammaDensity k (a - t * potential f x) * f x / observation f k t a

def residual (f : Density n) (t a : ℝ) (x : Vec n) := a - t * potential f x

def widthMean (f : Density n) (k : ℕ) (t a : ℝ) :=
  avg (cond f k t a) (residual f t a)

def widthSecond (f : Density n) (k : ℕ) (t a : ℝ) :=
  avg (cond f k t a) (fun x => residual f t a x ^ 2)

def normWidth (f : Density n) (k : ℕ) (t a : ℝ) (x : Vec n) :=
  residual f t a x / widthMean f k t a

def moment (g : Density n) (u : Vec n → ℝ) : Mat n :=
  Matrix.of fun i j => avg g (fun x => x i * x j * (u x - avg g u))

/-- Frobenius product of the two centered moment matrices after whitening.
The inverse covariance factors stay in their cyclic order. -/
def pairing (g : Density n) (u y : Vec n → ℝ) : ℝ :=
  ((cov g)⁻¹ * moment g u * (cov g)⁻¹ * moment g y).trace

def zValue (g : Density n) (w : Vec n → ℝ) :=
  avg g (fun x => (w x - 1) - (1 - (w x)⁻¹))

def dValue (g : Density n) (w : Vec n → ℝ) :=
  avg g (fun x => (w x - 1)^2)

def cross (g : Density n) (w : Vec n → ℝ) :=
  avg g (fun x => w x ^ 2 * (w x - 1))

def pairValue (g : Density n) (w : Vec n → ℝ) :=
  pairing g (fun x => w x - 1) (fun x => 1 - (w x)⁻¹)

def bracket (g : Density n) (w : Vec n → ℝ) (k : ℕ) :=
  let z := zValue g w
  let S := 1 + dValue g w
  2*z - pairValue g w + (2-k*(S*(1+z)-1)) * cross g w / S^2

def observable (f : Density n) (k : ℕ) (t : ℝ)
    (H : Density n → (Vec n → ℝ) → ℝ) (a : ℝ) :=
  H (cond f k t a) (normWidth f k t a) * observation f k t a

def horizontal (f : Density n) (k : ℕ) (t : ℝ) :=
  ∫ a in Ioi (0:ℝ), Real.log (cov (cond f k t a)).det * observation f k t a

def vertical (f : Density n) (k : ℕ) (t : ℝ) :=
  ∫ a in Ioi (0:ℝ), Real.log (widthSecond f k t a) * observation f k t a

def flow (f : Density n) (k : ℕ) (t : ℝ) :=
  2 * information f k t + horizontal f k t - Real.log (cov f).det +
    k * vertical f k t - 2*k*(∫ r : ℝ, Real.log r * gammaDensity k r)

/-- Independence at time zero. -/
theorem density_zero {f : Density n} (hf : Law f) (k : ℕ) (a : ℝ) :
    observation f k 0 a = gammaDensity k a := by
  simp only [observation, avg, zero_mul, sub_zero, integral_const_mul, hf.mass, mul_one]

theorem information_zero {f : Density n} (hf : Law f) (k : ℕ) :
    information f k 0 = 0 := by
  rw [information, funext (density_zero hf k), sub_self]

theorem conditional_zero {f : Density n} (hf : Law f) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    cond f k 0 a = f := by
  have h : 0 < gammaDensity k a :=
    ProbabilityTheory.gammaPDFReal_pos (by positivity) zero_lt_one ha
  funext x
  simp only [cond, zero_mul, sub_zero, density_zero hf, mul_div_cancel_left₀ _ h.ne']

theorem second_zero {f : Density n} (hf : Law f) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    widthSecond f k 0 a = a^2 := by
  simp only [widthSecond, conditional_zero hf k ha, avg, residual, zero_mul, sub_zero,
    integral_const_mul, hf.mass, mul_one]

end Observation

end SharpSlicing

end
