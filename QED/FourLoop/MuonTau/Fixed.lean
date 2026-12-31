module

public import QED.FourLoop.MuonTau.Regulators
public import QED.FourLoop.MuonTau.Kernel
public import QED.FourLoop.SetTwo.MarkedFrameReal
public import QED.FourLoop.Shares.PortionA
public import QED.GradedProof.RPi4AsmJoint

/-! Fixed-regulator expressions in physical squared momentum K.
The open-line functional includes both the open graphs and their shell subtraction. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open GradedProof.RPi4 (qPair)
open TwoLoop.UnitVPLink (photonD)
open ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame (host)

variable {n : ℕ}

/-- Sum complete blocks before forming products. The argument is in mass units squared. -/
def regulatedP (P : Params) (H : Fin n → HeavyLepton) (K : ℝ) : ℝ :=
  let Φ := leptonFlavors P H
  ∑ f, Φ.coeff f * ThreeLoop.piHatTwo (K / Φ.mass f ^ 2)

/-- Subtract at zero momentum in the same theory and remove the charge normalization. -/
def regulatedQ (P : Params) (H : Fin n → HeavyLepton) (K : ℝ) : ℝ :=
  let q := qPair (leptonFlavors P H) Graded.leptonRep P.e P.mγ P.Λ
  16 * Real.pi ^ 4 / P.e ^ 4 * (q K - q 0).re

/-- A photon with one renormalized two-loop insertion. -/
def lineA (P : Params) (H : Fin n → HeavyLepton) (K : ℝ) : ℝ :=
  if 0 < K then regulatedQ P H K * K * photonD P.mγ P.Λ K ^ 2 else 0

/-- Two one-loop insertions on a single photon. -/
def lineC (P : Params) (H : Fin n → HeavyLepton) (K : ℝ) : ℝ :=
  K ^ 2 * regulatedP P H K ^ 2 * photonD P.mγ P.Λ K ^ 3

/-- The level-two electron triple in each group II family. -/
def Family.share (G : Family) (P : Params) (H : Fin n → HeavyLepton) : ℝ × ℝ × ℝ :=
  match G with
  | .Ia | .Ib => 0
  | .IIa => Shares.shareOf P (lineA P H)
  | .IIc => Shares.shareOf P (lineC P H)

/-- The counterterms to be used by the selected vertex. -/
def Family.terms (G : Family) (P : Params) (H : Fin n → HeavyLepton) (D : Terms n) : Terms n :=
  match G with
  | .Ia | .Ib => D
  | .IIa | .IIc => D.withLevel 2 (fun _ => G.share P H) (D.d₃ 2)

/-- The normalized Pauli projection at zero transfer before either regulator limit. -/
def Family.fixed (G : Family) (P : Params) (H : Fin n → HeavyLepton) : ℝ :=
  let K := fun x : ℝ => P.m ^ 2 * (x ^ 2 / (1 - x))
  let r := fun x => K x * photonD P.mγ P.Λ (K x)
  match G with
  | .Ia => ∫ x in (0 : ℝ)..1, (1 - x) * r x ^ 4 * regulatedP P H (K x) ^ 3
  | .Ib => ∫ x in (0 : ℝ)..1, 2 * (1 - x) * r x ^ 3 *
      regulatedP P H (K x) * regulatedQ P H (K x)
  | .IIa => host P (lineA P H)
  | .IIc => host P (lineC P H)

end QED.FourLoop.MuonTau

end

end
