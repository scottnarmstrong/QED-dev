/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TriplePath

/-!
# The loop transformation, its determinant and frozen chord labels
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Spectral
noncomputable section

open QED.ChainPilot.Words QED.ChainProof.Enum QED.TwoLoop.Routing QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration

namespace Path

variable {N n d : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
  {S : Shape n d}

variable {X : Data C n d}

/-- With frozen chords r₀, r₁, …, rₙ use k = p − r₀ and qᵢ = rᵢ − k.
The linear part has diagonal −1, 1, …, 1. -/
def shiftMatrix (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  Matrix.of fun i j => if j = 0 then (if i = 0 then -1 else 1) else if i = j then 1 else 0

theorem det_shift (n : ℕ) : (shiftMatrix n).det = -1 := by
  have h : (shiftMatrix n).IsLowerTriangular := by
    intro i j hij
    have hj : j ≠ 0 := fun h => by subst j; exact (Fin.not_lt_zero i) hij
    simp [shiftMatrix, hj, (show i < j from hij).ne]
  rw [Matrix.det_of_isLowerTriangular _ h,Fin.prod_univ_succ]
  simp [shiftMatrix]

def offset (p : Vec) (i : Fin (n+1)) := if i = 0 then p else -p

def transform (p : Vec) (r : Fin (n+1) → Vec) :=
  (fun i => ∑ j, shiftMatrix n i j • r j) + offset p

theorem transform_zero (p : Vec) (r : Fin (n+1) → Vec) :
    transform p r 0 = p - r 0 := by
  simp [transform,offset,Fin.sum_univ_succ,shiftMatrix,fun i : Fin n => Ne.symm i.succ_ne_zero]
  abel

theorem transform_succ (p : Vec) (r : Fin (n+1) → Vec) (i : Fin n) :
    transform p r i.succ = r i.succ - (p - r 0) := by
  simp [transform,offset,Fin.sum_univ_succ,shiftMatrix,ite_smul]
  abel

theorem reroute (p : Vec) (F : (Fin (n+1) → Vec) → ℂ) :
    TwoLoop.jointEnergyFirstIntegral (n+1) (fun r => F (transform p r)) =
    TwoLoop.jointEnergyFirstIntegral (n+1) F :=
  TwoLoop.JointIntegralInvariance.jointEnergyFirstIntegral_comp_matrix_add _ F (shiftMatrix n)
    (by rw [det_shift]; simp) (offset p)

namespace Valid
variable (h : Valid X S)
include h

theorem chord_momentum (r : Fin (n+1) → Vec) (i : Fin (n+1)) :
    chordMomentum r (X.chord i) = r i := by
  classical
  have inj : Function.Injective X.chord := by
    have hh : StrictMono (fun j => (X.chord j).label) := fun a b hlt =>
      (h.ordered a b).mpr hlt
    exact fun _ _ e => hh.injective (congrArg Line.label e)
  have hf : (Finset.univ.filter fun g : Line C =>
      IsChord g ∧ g.label < (X.chord i).label) = (Finset.Iio i).image X.chord := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,h.cycle,Finset.mem_image,Finset.mem_Iio]
    constructor
    · rintro ⟨⟨j,rfl⟩,hlt⟩
      exact ⟨j,(h.ordered _ _).mp hlt,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,rfl⟩,(h.ordered _ _).mpr hj⟩
  have hc := congrArg Finset.card hf
  rw [Finset.card_image_of_injective _ inj,Fin.card_Iio] at hc
  unfold chordMomentum
  split_ifs with hh
  · congr 1
    exact Fin.ext (by convert hc)
  · exact absurd (by convert i.isLt using 2; convert hc) hh
end Valid

end Path

end
end QED.ChainPilot.Spectral
end
