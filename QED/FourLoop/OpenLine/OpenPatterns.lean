/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenLayout

/-!
# Physical photon incidence and probe position for all directed parents
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open Families OpenPilot OpenPilot.Examples

structure Index where
  w : List ℕ
  s : Fin 7
  deriving DecidableEq

namespace Index

def field (a : Index) : List ℕ := a.w.insertIdx (a.s.val+1) 4
def probe (a : Index) : Fin 9 := a.s.castSucc.succ
def tag (a : Index) (v : Fin 9) : Fin 4 := ⟨a.field[v.val]?.getD 4 % 4, Nat.mod_lt _ (by decide)⟩
def beginAt (a : Index) (j : Fin 4) : Fin 9 :=
  ⟨a.field.idxOf j.val % 9, Nat.mod_lt _ (by decide)⟩
def endAt (a : Index) (j : Fin 4) : Fin 9 :=
  ⟨8 - a.field.reverse.idxOf j.val, by omega⟩

def key (a : Index) : List ℕ := child a.w a.s

/-- Slot numbers on the electron skeleton increase from the outgoing end. -/
def slot (a : Index) (i : Fin 8) : Fin 7 :=
  if h : i.val ≤ a.s.val then ⟨i.val, by omega⟩ else ⟨i.val-1, by omega⟩

def incoming (a : Index) (i : Fin 8) : Bool := decide (a.s.val < i.val)
def bit (a : Index) (i : Fin 8) (j : Fin 4) : ℤ :=
  if crosses a.w (a.slot i) j then 1 else 0

def correct (a : Index) : Prop :=
  a.key[a.probe.val]? = some 9 ∧
  (∀ j, a.beginAt j < a.endAt j ∧ a.tag (a.beginAt j) = j ∧ a.tag (a.endAt j) = j ∧
    a.key[(a.beginAt j).val]? = some (a.endAt j).val ∧ a.key[(a.endAt j).val]? = some (a.beginAt j).val) ∧
  (∀ i, i = a.probe ∨ ∃ j, i = a.beginAt j ∨ i = a.endAt j) ∧
  (∀ i : Fin 8, ∀ j, tube (a.beginAt j) (a.endAt j) i.castSucc = a.bit i j)

instance (a : Index) : Decidable (correct a) := by unfold correct;infer_instance

def catalogue : List Index := parents.flatMap fun w => (List.finRange 7).map (Index.mk w)

theorem orders : catalogue.map key = children := by
  simp only [catalogue,children,List.map_flatMap,List.map_map]
  apply congrArg (fun g : List ℕ → List (List ℕ) => parents.flatMap g)
  funext w
  change (List.finRange 7).map ((child w) ∘ Fin.val) = _
  rw [← List.map_map,show (List.finRange 7).map Fin.val = List.range 7 by decide +kernel]

theorem mem (a : Index) : a ∈ catalogue ↔ a.w ∈ parents := by
  cases a
  simp [catalogue]

theorem all : catalogue.all (fun a => decide a.correct) = true := by decide +kernel

theorem correct_of_mem {a : Index} (h : a ∈ catalogue) : a.correct :=
  of_decide_eq_true (List.all_eq_true.mp all _ h)

end Index

end
end QED.OpenCatalogue.Routing
end
