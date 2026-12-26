/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixFourCover

/-!
# Uniform control for compatible real and complex momentum assignments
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


variable {Y : Type}

def asRadius (x : Y → X) : Radius Y := ⟨fun j => height (x j),fun _ => height_one _⟩

structure Track (P : Params) (Y X : Type) [NormedAddCommGroup X] where
  rel : (Y → X) → (Y → Mom) → Prop
  plus : ∀ {x y X' Y'}, rel x X' → rel y Y' → rel (fun j => x j+y j) (fun j => X' j+Y' j)
  neg : ∀ {x X'}, rel x X' → rel (fun j => -x j) (fun j => -X' j)
  est : ∀ {x X'}, rel x X' → Estimates P (asRadius x) X'

namespace Track
variable (B : Track P Y X)

theorem sub {x y : Y → X} {a b : Y → Mom} (h : B.rel x a) (g : B.rel y b) :
    B.rel (fun j => x j-y j) (fun j => a j-b j) := by
  simp only [sub_eq_add_neg]
  exact B.plus h (B.neg g)

variable {k : Y → X} {q : Y → Fin 2 → X} {K : Y → Mom} {Q : Y → Fin 2 → Mom}

theorem points (hk : B.rel k K) (hq : ∀ i, B.rel (fun j => q j i) (fun j => Q j i))
    (T : Diagram) (i : Id) :
    B.rel (fun j => T.points (k j) (q j) i) (fun j => T.points (K j) (Q j) i) := by
  cases T <;> fin_cases i <;>
    first | exact hq 0 | exact hq 1 | exact B.sub (hq 0) hk | exact B.plus (hq 1) hk

theorem photon (hk : B.rel k K) (hq : ∀ i, B.rel (fun j => q j i) (fun j => Q j i))
    (T : Diagram) :
    B.rel (fun j => T.photon (k j) (q j)) (fun j => T.photon (K j) (Q j)) := by
  have ht := B.sub (hq 0) (hq 1)
  cases T
  · simp only [Diagram.photon,Diagram.shift,sub_zero]
    exact ht
  · exact B.sub ht hk
  · exact B.sub ht hk

end Track

theorem dominate {F U : Y → ℂ} {W : Y → ℝ}
    (h : Uniform (fun j => U j * F j)) (hw : ∀ j, 0 ≤ W j) (hu : ∀ j, 1 ≤ ‖U j‖ * W j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖F j‖ ≤ C * W j := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun j => ?_⟩
  refine le_trans (le_mul_of_one_le_right (norm_nonneg _) (hu j)) ?_
  rw [← mul_assoc,mul_comm ‖F j‖,← norm_mul]
  exact mul_le_mul_of_nonneg_right (h j) (hw j)

theorem track_two (B : Track P Y X) (hp : Energy.Regular P)
    {k q : Y → X} {K Q : Y → Mom} (hk : B.rel k K) (hq : B.rel q Q)
    (a : Duo) (c : Extra) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖twoC P a c (Q j + K j) (Q j)‖ ≤ C * either (k j) (q j) := by
  let R : Radius Y := ⟨fun j => floor2 (k j) (q j), fun _ => floor2_one ..⟩
  have h := two_bound (R:=R) hp (B.est (B.plus hq hk)) (B.est hq)
    (fun j => min_le_right _ _) (fun j => min_le_left _ _) a c
  refine dominate h (fun j => either_pos ..) (fun j => ?_)
  simp only [norm_mul,norm_pow,Radius.norm]
  exact cover_two (k j) (q j)

theorem track_four (B : Track P Y X) (hp : Energy.Regular P)
    {k : Y → X} {q : Y → Fin 2 → X} {K : Y → Mom} {Q : Y → Fin 2 → Mom}
    (hk : B.rel k K) (hq : ∀ i, B.rel (fun j => q j i) (fun j => Q j i))
    (T : Diagram) (a : Duo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖T.doubleC P a (K j) (Q j)‖ ≤ C * T.control (k j) (q j) := by
  let R : Radius Y := ⟨fun j => Diagram.low (k j) (q j), fun _ => Diagram.low_one ..⟩
  let S : Id → Radius Y := fun i => asRadius (fun j => T.points (k j) (q j) i)
  have h := four_bound (S:=S) (R:=R) (x:=fun j => T.points (K j) (Q j)) hp
    (fun i => B.est (B.points hk hq T i)) (B.est (B.photon hk hq T))
    (fun i j => T.low_le (k j) (q j) i) (T.labels a)
  refine dominate h (fun j => sepWeight_pos _ _ _ _) (fun j => ?_)
  simp only [scale4,norm_mul,norm_pow,Radius.norm]
  exact T.cover (k j) (q j)

end

end QED.ChainPilot.Mixed
end
