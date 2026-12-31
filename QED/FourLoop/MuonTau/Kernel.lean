module

public import QED.Frozen.ThreeLoop.PiHatTwo
public import QED.Frozen.ThreeLoop.PiHatFour
public import QED.Frozen.ThreeLoop.KappaFour

/-! Renormalized vacuum-polarization integrals in units of the fourth power of α/π.
The vector lists only heavy ratios, with one entry per physical species. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace QED.FourLoop.MuonTau

open ThreeLoop

/-- One-loop insertion for the ratio of the electron mass to the loop mass. -/
def bubble (y x : ℝ) : ℝ := piHatTwo (y ^ 2 * (x ^ 2 / (1 - x)))

/-- Two-loop insertion for the same ratio. -/
def polarization (y x : ℝ) : ℝ := piHatFour (y ^ 2 * (x ^ 2 / (1 - x)))

/-- Remove the same-photon electron chain already included in the vertex kernel. -/
def vertexWeight (x : ℝ) : ℝ :=
  kappaFour x - 2 * (1 - x) * piHatTwo (x ^ 2 / (1 - x))

variable {n : ℕ}

/-- One-loop sum including the electron. -/
def sumP (y : Fin n → ℝ) (x : ℝ) : ℝ :=
  bubble 1 x + ∑ i, bubble (y i) x

/-- Two-loop sum including the electron. -/
def sumQ (y : Fin n → ℝ) (x : ℝ) : ℝ :=
  polarization 1 x + ∑ i, polarization (y i) x

/-- Group I(a), three ordered one-loop insertions. -/
def integralIa (y : Fin n → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (1 - x) * sumP y x ^ 3

/-- Group I(b), both orders of the one- and two-loop insertions. -/
def integralIb (y : Fin n → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, 2 * (1 - x) * sumP y x * sumQ y x

/-- Group II(a), one two-loop insertion. -/
def integralIIa (y : Fin n → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, vertexWeight x * sumQ y x

/-- Group II(c), two one-loop insertions on the same photon. -/
def integralIIc (y : Fin n → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, vertexWeight x * sumP y x ^ 2

/-- Group I(a) with at least one loop of the indicated heavy species. -/
def singleIa (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (1 - x) *
    (3 * bubble 1 x ^ 2 * bubble y x + 3 * bubble 1 x * bubble y x ^ 2 + bubble y x ^ 3)

/-- Group I(a) with both heavy species, including repeated heavy loops. -/
def mixedIa (y z : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (1 - x) *
    (6 * bubble 1 x * bubble y x * bubble z x +
      3 * bubble y x ^ 2 * bubble z x + 3 * bubble y x * bubble z x ^ 2)

/-- Group I(b) with at least one loop of the indicated heavy species. -/
def singleIb (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, 2 * (1 - x) *
    (bubble 1 x * polarization y x + bubble y x * polarization 1 x +
      bubble y x * polarization y x)

/-- Group I(b) with the two heavy species in either order. -/
def mixedIb (y z : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, 2 * (1 - x) *
    (bubble y x * polarization z x + bubble z x * polarization y x)

/-- Group II(a) with a heavy two-loop insertion. -/
def singleIIa (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, vertexWeight x * polarization y x

/-- The only cycle of II(a) cannot contain two distinct species. -/
def mixedIIa (_y _z : ℝ) : ℝ := ∫ _x in (0 : ℝ)..1, (0 : ℝ)

/-- Group II(c) with at least one heavy insertion. -/
def singleIIc (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, vertexWeight x * (2 * bubble 1 x * bubble y x + bubble y x ^ 2)

/-- Group II(c) with the two heavy insertions in either order. -/
def mixedIIc (y z : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, vertexWeight x * (2 * bubble y x * bubble z x)

/-- Signed sum of the twelve differences, converted to the electron anomaly. -/
def subtotal (y z aInv : ℝ) : ℝ :=
  (1 / (aInv * Real.pi)) ^ 4 *
    ((singleIa y + singleIa z + mixedIa y z) + (singleIb y + singleIb z + mixedIb y z) +
      (singleIIa y + singleIIa z + mixedIIa y z) + (singleIIc y + singleIIc z + mixedIIc y z))

end QED.FourLoop.MuonTau

end

end
