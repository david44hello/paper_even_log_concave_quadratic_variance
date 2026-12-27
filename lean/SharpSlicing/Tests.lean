-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SharpSlicing.Transport

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SharpSlicing

namespace Tests

variable {n : ℕ}

def Symmetric (H : Tensor n) :=
  (∀ i j k, H k i j = H k j i) ∧ (∀ i j k, H k i j = H j i k)

def gram (R : Mat n) (H : Tensor n) : Mat n :=
  Matrix.of fun i j => (R * H i * R * H j).trace

def diff2 (J X : Mat n) := X*J + J*X
def diff4 (J X : Mat n) := diff2 (J*J) (diff2 J X)

def quartic (J R P : Mat n) (H : Tensor n) :=
  ((J^4)*(P + gram R H)).trace + dirichlet R H (fun i => diff4 J (H i))

def constant (R P A : Mat n) (H : Tensor n) :=
  (A*A*(P + gram R H)).trace

def mixed (J R P A : Mat n) (H : Tensor n) :=
  (A*(J*J)*(P + gram R H)).trace + dirichlet R H (fun i => A * diff2 J (H i))

def z (A : Mat n) (H : Tensor n) := ∑ i, (A * H i * H i).trace

def energy (J : Mat n) (H : Tensor n) :=
  ∑ i, (diff2 J (H i) * diff2 J (H i)).trace

/-- A single inequality after completing the square, for any nonnegative multiplier.
The expressions under integration are independent of the chosen eigenbasis. -/
def LocalBound (J R P A : Mat n) (H : Tensor n) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    19/16 * energy J H + 7*t*z A H ≤
      quartic J R P H + t^2 * constant R P A H + 2*t * mixed J R P A H

def rotate (U B : Mat n) := U.transpose * B * U
def rotateTensor (U : Mat n) (H : Tensor n) : Tensor n :=
  fun i => ∑ j, U j i • rotate U (H j)

def DiagonalBound : Prop :=
  ∀ {m : ℕ}, ∀ (d : Fin m → ℝ), (∀ i, 0 < d i) → ∀ P A : Mat m,
    P.PosSemidef → A.PosSemidef → ∀ H : Tensor m, Symmetric H →
    LocalBound (Matrix.diagonal d) (Matrix.diagonal fun i => (d i)⁻¹) P A H

end Tests

end SharpSlicing

end
