/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourceSheet
public import QED.FourLoop.Roster.PlanInsert
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All allowed probe insertions in a two-point graph
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign.Source


open Layout QED.ChainProof.SetCLink
namespace Probe

variable {k n : ℕ}

abbrev Parent (k n : ℕ) := Entry 1 0 k n

def original (v : Fin n) := v.val+1

/-- The two photon slots of a contact are ordered even at the same vertex. -/
def first (e : Photon) :=
  decide (e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2))

def layout (e : Parent k n) : Plan :=
  ⟨(List.finRange n).map (fun i => (e.kinds i,OpenCatalogue.cost e.grad i)),
    fpairs original e.rep,(ppairs original e.rep).filter first⟩

def Accurate (e : Parent k n) := Represents (layout e) original e.rep e.grad
instance (e : Parent k n) : Decidable (Accurate e) := by unfold Accurate; infer_instance

def Oriented (T : Table 1 0 k) :=
  ∀ n ∈ List.range (k+1), ∀ e ∈ T.rows n, Accurate e

instance (T : Table 1 0 k) : Decidable (Oriented T) := by unfold Oriented; infer_instance

/-- A zero destination is reserved for a local contact. -/
abbrev Mark := Edge

def interior (a : Edge) := a.1 != 0 && a.2 != 0

def contacts (M : Plan) : List Mark :=
  (M.sites.zipIdx 1).filterMap fun v =>
    if v.1.1 = .fermionCt then some (v.2,0) else none

def places (M : Plan) := M.paths.filter interior ++ contacts M

theorem eligible (M : Plan) (i j : ℕ) :
    (i,j) ∈ places M ↔
    ((i,j) ∈ M.paths ∧ i ≠ 0 ∧ j ≠ 0) ∨
      (j = 0 ∧ ∃ d, ((Wick.VertexKind.fermionCt,d),i) ∈ M.sites.zipIdx 1) := by
  rw [places,List.mem_append,List.mem_filter,interior,Bool.and_eq_true,bne_iff_ne,bne_iff_ne]
  apply or_congr_right
  rw [contacts,List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨a,b⟩,x⟩,hx,he⟩
    dsimp only at he
    split at he <;> simp_all
    exact ⟨b,hx⟩
  · rintro ⟨rfl,d,hd⟩
    exact ⟨_,hd,by simp⟩

def promote (M : Plan) (i : ℕ) : Kind :=
  let d := (M.sites[i-1]?.getD A).2
  (.gaugeCt, d+1)

def marked (M : Plan) (a : Mark) : Plan :=
  if a.2 = 0 then
    ⟨M.sites.set (a.1-1) (promote M a.1),M.paths,gauge (0,a.1) :: M.lights⟩
  else
    let j := M.sites.length+1
    ⟨M.sites ++ [A],(a.1,j)::(j,a.2)::M.paths.erase a,gauge (0,j)::M.lights⟩

structure Request where
  serial : ℕ
  parent : Plan
  sign : ℤ
  odd : Bool
  mark : Mark
  deriving DecidableEq

def request (e : Parent k n) (a : Mark) : Request :=
  ⟨e.serial,layout e,e.sign,e.discard,a⟩

def requests (e : Parent k n) := (places (layout e)).map (request e)

def expected (T : Table 1 0 k) :=
  (List.range (k+1)).flatMap fun n => (T.rows n).flatMap requests

def Request.rank (q : Request) := (q.serial * 10 + q.mark.1) * 10 + q.mark.2
def Request.result (q : Request) := marked q.parent q.mark
def Request.contact (q : Request) := q.mark.2 == 0

theorem source {T : Table 1 0 k} (h : Oriented T) {q : Request} (hq : q ∈ expected T) :
    ∃ m ≤ k, ∃ e ∈ T.rows m, Accurate e ∧
      q.mark ∈ places (layout e) ∧ q = request e q.mark := by
  obtain ⟨m,hm,hz⟩ := List.mem_flatMap.mp hq
  obtain ⟨e,he,hu⟩ := List.mem_flatMap.mp hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  exact ⟨m,Nat.le_of_lt_succ (List.mem_range.mp hm),e,he,h m hm e he,ha,rfl⟩

end Probe
end Campaign.Source

end
end QED.OrderNine
end
