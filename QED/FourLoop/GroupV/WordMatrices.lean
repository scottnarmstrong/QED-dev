/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Words
public import QED.DimReg.FormalTraceMatrix

/-!
# Momenta and matrices of a word at `d = 4`

The momentum of each line of a word, and the products of Dirac matrices that belong to the word in
the momentum integrals of the reference. Only definitions.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Set
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF)
open QED.FourLoop.ProperTime (pairings gaussianExponent integral_exp_neg_sum
  integral_gaussian_multilinear)
open QED.FourLoop.GroupV.Reference (ComplexMomentum PhotonMomenta shifted photonWeight)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- Every line lies under a photon. -/
def IsCovered {n : ℕ} (v : List (Point n)) : Prop := ∀ e < lineCount v, (photonsOver v e).Nonempty

/-- `v` has both ends of each photon of `T` and no other photon. -/
def HasEnds (T : Finset Photon) (v : List (Point 4)) : Prop := ∀ i, v.count (.photon i) =
    if i ∈ T then 2 else 0

/-! ### Combinatorics -/

/-- The momentum of line `e` of the word `v` with the photon momenta `ξ`. -/
def lineMomentum (v : List (Point 4)) (z : ℝ) (ξ : Photon → ComplexMomentum) (e : ℕ) :
    ComplexMomentum :=
  (Pi.single (0 : Fin 4) (z : ℂ) : ComplexMomentum) - ∑ i ∈ photonsOver v e, ξ i

/-- The momenta of the reference; a photon that is not in `w` gets `0`. -/
def extendMomenta {w : List Photon} (x : PhotonMomenta w) : Photon → ComplexMomentum := fun i =>
    if h : i ∈ w.toFinset then shifted (x ⟨i, h⟩) else 0

/-- The vector of the external momentum. -/
def restMomentum : ComplexMomentum := Pi.single 0 1

/-- Four matrices with square `-1` that anticommute. The first one is `-i gamma 0`. -/
def euclideanGamma : Fin 4 → SeSpinMatrix := Fin.cons (-Complex.I • gamma 0) fun b => gamma b.succ

/-- The matrix of a factor for values `i` of the indices. The external momentum is `-gamma 0`. -/
def factorMatrix (i : ℕ → Fin 4) : Factor ℝ → SeSpinMatrix
  | .prop x => 1 + (x : ℂ) • gamma 0
  | .site (.vec x) => -((x : ℂ) • gamma 0)
  | .site (.idx q) => euclideanGamma (i q)

/-- The sum over the three directions, as in `spatial`. -/
def spatialTrace (f : SeSpinMatrix → ℂ) : ℂ := ∑ a : Fin 4, f (euclideanGamma a) + f (-gamma 0)

/-- The matrices of a word, outgoing end first, for given matrices of the lines. -/
def wordMatrix {𝔄 : Type*} [Monoid 𝔄] (v : List (Point 4)) (S : ℕ → 𝔄) (G : Point 4 → 𝔄) : 𝔄 :=
  (List.ofFn fun k : Fin v.length => (if k.val < lineCount v then S k.val else 1) *
      G (v.get k)).reverse.prod

/-- The matrices of the points; a photon has the index `2 + i`. -/
def pointMatrix (i : ℕ → Fin 4) (pr ki : Letter ℝ) : Point 4 → SeSpinMatrix
  | .photon l => euclideanGamma (i (2 + l.val))
  | .external => factorMatrix i (.site pr)
  | .unit => 1
  | .transfer => factorMatrix i (.site ki)

/-- A line of the reference: `-1/(1 + slash q)`. -/
def propagator (q : ComplexMomentum) : SeSpinMatrix := -((dotV q q + 1)⁻¹ • sdUnitNumerator q)

/-- The matrices of the points in the reference, for values `r` of the photon indices. -/
def referenceMatrix (r : Photon → Fin 4) (pr ki : SeSpinMatrix) : Point 4 → SeSpinMatrix
  | .photon l => gamma (r l)
  | .external => pr
  | .unit => 1
  | .transfer => ki

end

end QED.FourLoop.GroupV.Word

end
