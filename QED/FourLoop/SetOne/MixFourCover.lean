/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixCover

/-!
# An explicit integrable majorant for each of the three routings
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.TwoLoop.Bridge
open Energy (Mom arg rotate)
noncomputable section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


variable {X : Type} [NormedAddCommGroup X]


namespace Diagram

def low (k : X) (q : Fin 2 → X) :=
  min (floor2 (-k) (q 0)) (floor2 k (q 1))

def size (T : Diagram) (k : X) (q : Fin 2 → X) :=
  height (T.points k q 0) * height (T.points k q 1) *
    height (T.points k q 2) * height (T.points k q 3)

def control (T : Diagram) (k : X) (q : Fin 2 → X) :=
  sepWeight (-k) k (T.shift k) (q 0,q 1)

theorem low_one (k : X) (q : Fin 2 → X) : 1 ≤ low k q :=
  le_min (floor2_one ..) (floor2_one ..)

theorem low_le (T : Diagram) (k : X) (q : Fin 2 → X) (i : Id) :
    low k q ≤ height (T.points k q i) := by
  have a : low k q ≤ height (q 0) := (min_le_left _ _).trans (min_le_left _ _)
  have b : low k q ≤ height (q 1) := (min_le_right _ _).trans (min_le_left _ _)
  have c : low k q ≤ height (q 0-k) := by
    rw [sub_eq_add_neg]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have d : low k q ≤ height (q 1+k) := (min_le_right _ _).trans (min_le_right _ _)
  cases T <;> fin_cases i <;> first | exact a | exact b | exact c | exact d

theorem size_le (T : Diagram) (k : X) (q : Fin 2 → X) :
    floor2 (-k) (q 0) * floor2 k (q 1) ≤ T.size k q := by
  have a : floor2 (-k) (q 0) ≤ height (T.points k q 0) := by
    cases T <;> exact min_le_left _ _
  have b (i : Id) := height_one (T.points k q i)
  have e := zero_lt_one.trans_le (floor2_one (-k) (q 0))
  have f := zero_lt_one.trans_le (floor2_one k (q 1))
  have g := e.trans_le a
  unfold size
  refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg
    (mul_nonneg g.le (height_pos (T.points k q 1)).le) (height_pos (T.points k q 2)).le) (b 3))
  have h : floor2 k (q 1) ≤ height (T.points k q 1) ∨
      floor2 k (q 1) ≤ height (T.points k q 2) := by
    cases T
    · exact .inl (min_le_left _ _)
    · exact .inr (min_le_left _ _)
    · exact .inr (min_le_left _ _)
  rw [mul_assoc]
  refine mul_le_mul a ?_ f.le g.le
  rcases h with h|h
  · exact h.trans (le_mul_of_one_le_right (height_pos _).le (b _))
  · exact h.trans (le_mul_of_one_le_left (height_pos _).le (b _))

theorem cover (T : Diagram) (k : X) (q : Fin 2 → X) :
    1 ≤ low k q ^ 4 * T.size k q * height (T.photon k q)^4 * T.control k q := by
  refine (cover_product (-k) k (q 0) (q 1) (T.photon k q)).trans ?_
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (T.size_le k q)
      (pow_nonneg (zero_le_one.trans (low_one k q)) 4))
        (pow_nonneg (height_pos (T.photon k q)).le 4)) (sepWeight_pos (-k) k (T.shift k) (q 0,q 1))

@[fun_prop] theorem control_cont (T : Diagram) :
    Continuous (fun p : X × (Fin 2 → X) => T.control p.1 p.2) := by
  cases T <;> unfold control sepWeight either shift <;> fun_prop


variable [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]

theorem control_profile (T : Diagram) (hd : Module.finrank ℝ X < 5) :
    Profile (T.control (X:=X)) 0 := sep_profile hd Neg.neg id T.shift

end Diagram
end

end QED.ChainPilot.Mixed
end
