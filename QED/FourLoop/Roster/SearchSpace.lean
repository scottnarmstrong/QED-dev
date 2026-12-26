/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignDecode
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite search of graded contractions by exposing paired fields
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink
namespace Search


abbrev SortKey := Wick.VertexKind × ℕ

/-- The external fields are numbered 0, then ordinary vertices from 1.
Slot 0 is the argument of the fermion permutation. Slot 1 is the
corresponding target, and slots 2 and 3 are photon positions. -/
abbrev Port := ℕ × ℕ
abbrev Link := Port × Port

def fields : Wick.VertexKind → List ℕ
  | .gauge | .gaugeCt => [0,2,1]
  | .fermionCt => [0,1]
  | .photonCt => [2,3]

def kinds : List SortKey :=
  [(.gauge,1),(.fermionCt,2),(.gaugeCt,3),(.fermionCt,4),(.gaugeCt,5),
   (.fermionCt,6),(.gaugeCt,7),(.fermionCt,8),(.gaugeCt,9),
   (.photonCt,2),(.photonCt,4),(.photonCt,6),(.photonCt,8)]

def compatible (x y : ℕ) : Bool := (x+y == 1) || (2 ≤ x && 2 ≤ y)

structure State where
  n : ℕ
  remaining : ℕ
  tags : ℕ → SortKey
  todo : List Port
  links : List Link

def boundary (nf na : ℕ) :=
  let lights := (List.range na).map (· + 2)
  if nf = 0 then lights else 0 :: (lights ++ [1])

def start (nf na k : ℕ) : State :=
  ⟨0,k,fun _ => (.gauge,1),(boundary nf na).map (0,·),[]⟩

def initial : State := start 1 1 9

def extend (s : State) (k : SortKey) : State :=
  ⟨s.n+1,s.remaining-k.2,fun i => if i=s.n+1 then k else s.tags i,
    ((fields k.1).map (fun a => (s.n+1,a))) ++ s.todo,s.links⟩

def link (s : State) (x y : Port) : State :=
  {s with todo:=s.todo.filter (fun a => a != x && a != y),links:=(x,y)::s.links}

def fresh (a budget : ℕ) : List (SortKey × ℕ) :=
  kinds.flatMap fun k => if k.2 ≤ budget then
    ((fields k.1).filter (compatible a)).map (fun b => (k,b)) else []

def old (x y : Port) :=
  (x != y) && (x.1+y.1 != 0) && compatible x.2 y.2

def branchAt (s : State) (x : Port) : List State :=
  ((s.todo.filter (old x)).map fun y => link s x y) ++
    ((fresh x.2 s.remaining).map fun b => link (extend s b.1) x (s.n+1,b.2))

def branch (s : State) : List State :=
  match s.todo with
  | [] => [s]
  | x::_ => branchAt s x

/-- Expand to a fixed depth. Ended branches with unused budget are
disconnected. The finite certificate must show each surviving leaf is ready. -/
def leaves : ℕ → State → List State
  | 0, s => [s]
  | m+1, s => match s.todo with
    | [] => if s.remaining = 0 then [s] else []
    | x::_ => (branchAt s x).flatMap (leaves m)

/-- A cut test is only a sufficient test for exclusion. A missing or
invalid certificate would have to pay for an additional leaf. -/
def side (mask i : ℕ) := mask.testBit (i-1)
def crosses (mask : ℕ) (e : Link) :=
  (e.1.1 != 0) && (e.2.1 != 0) && (side mask e.1.1 != side mask e.2.1)
def cut (mask : ℕ) (s : State) : Bool :=
  ((List.range s.n).any (fun i => side mask (i+1))) &&
  ((List.range s.n).any (fun i => !side mask (i+1))) &&
  ((s.links.filter (crosses mask)).length ≤ 1)

def pointCost (s : State) (mask : ℕ) : ℕ :=
  if s.todo.isEmpty then if mask != 0 && cut mask s then 0 else 1 else 4265

def bill : List State → List ℕ → ℕ
  | [],_ => 0
  | _::_,[] => 4265
  | s::ss,m::ms => pointCost s m + bill ss ms

end Search
end Campaign

end
end QED.OrderNine
end
