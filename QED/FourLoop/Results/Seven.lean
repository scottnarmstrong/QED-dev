/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Results.Precision
import Mathlib.Tactic.Linarith

/-!
# Which seven bare representatives enter the certified pair?

The open path is numbered from the endpoint with no outgoing fermion step.
Closed paths are read along the directed cycle. Photon partner -1 denotes
the external probe. Numbers in these lists are zero based.
-/

@[expose] public section

open QED.ChainPilot.KS QED.WickModel QED.ChainPilot QED.ChainProof.SetALink
namespace QED.OrderNine.Seven


def label (p : List (Fin 9)) : ℤ :=
  match p with
  | [] => -1
  | [i] => i.val
  | _ => -2

structure Diagram where
  kinds : List Wick.VertexKind
  first : List (Fin 9)
  fermions : List ℤ
  photons : List ℤ
  deriving DecidableEq

def read {κ : Fin 9 → Wick.VertexKind} (C : Contraction 1 1 κ) (π : Equiv.Perm (Fin 9)) :
    Diagram where
  kinds := (List.finRange 9).map fun i => κ (π.symm i)
  first := (fvt (C.1.1 (.inl 0))).map π
  fermions := (List.finRange 9).map fun i => label ((fstep C (π.symm i)).map π)
  photons := (List.finRange 9).map fun i => label ((pstep C (π.symm i)).map π)

def renumber : Equiv.Perm (Fin 9) :=
  ⟨![0,1,2,5,6,8,7,4,3], ![0,1,2,8,7,3,4,6,5], by intro i; revert i; decide +kernel,
    by intro i; revert i; decide +kernel⟩

def ia := (Eight.table.entries 9).map fun v => read v.rep renumber
def ib := (Mixed.table.rows 9).map fun v => read v.row.rep 1

def diagram (σ τ : List ℤ) : Diagram := ⟨List.replicate 9 .gauge,[2],σ,τ⟩
def f222 : List ℤ := [-1,0,1,4,3,6,5,8,7]
def f24 : List ℤ := [-1,0,1,4,3,6,7,8,5]
def f42 : List ℤ := [-1,0,1,4,5,6,3,8,7]

/-- The incidence data of rows 2 through 8 of the diagram atlas. -/
def atlas : List Diagram :=
  [diagram f222 [3,-1,5,0,7,2,8,4,6],
   diagram f24 [3,-1,5,0,6,2,4,8,7],
   diagram f24 [3,-1,5,0,7,2,8,4,6],
   diagram f24 [3,-1,5,0,8,2,7,6,4],
   diagram f42 [3,-1,7,0,5,4,8,2,6],
   diagram f42 [3,-1,7,0,6,8,4,2,5],
   diagram f42 [3,-1,7,0,8,6,5,2,4]]

theorem incidence : ia ++ ib = atlas := by decide +kernel

theorem counts :
    ia.length = 1 ∧ ib.length = 6 ∧ (ia ++ ib).Nodup ∧
    ((List.range 10).map fun n => (Eight.table.entries n).length).sum = 27 ∧
    ((List.range 10).map fun n => (Mixed.table.rows n).length).sum = 54 := by
  rw [incidence]
  decide +kernel

theorem certified {P : Params} (he : P.e ≠ 0) (hm : 0 < P.m) :
    (ia ++ ib).length = 7 ∧ (ia ++ ib).Nodup ∧
    (∃! A : ℝ, VertexValue knownPart P A) ∧
    ∀ A, VertexValue knownPart P A →
      |A - 0.01620214876090337154| < (1:ℝ)/10^20 ∧ Block knownPart A := by
  obtain ⟨ha,hb,hc,_⟩ := counts
  obtain ⟨hx,hh⟩ := Precision.pair he hm
  refine ⟨by rw [List.length_append,ha,hb],hc,hx,fun A hA => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,hd⟩ := hh A hA
  exact ⟨by rw [abs_lt];constructor <;> linarith only [h₁,h₂],hd⟩

end QED.OrderNine.Seven
end
