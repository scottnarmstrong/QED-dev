/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.PlanEdges
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Build a finite order-nine template by inserting two-point components on specified lines
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

namespace Layout

abbrev A : Kind := (.gauge,1)
def F (r : ℕ) : Kind := (.fermionCt,2+2*r)
def G (r : ℕ) : Kind := (.gaugeCt,3+2*r)
def D (r : ℕ) : Kind := (.photonCt,2+2*r)

def gauge (e : Edge) : Photon := ((e.1,0),(e.2,0))
def joinEnds (p : List ℕ) : List Edge := p.zip (p.drop 1 ++ p.take 1)

/-- The open sites have labels 1 to h. The permutation starts at
the external fermion and travels down the list h, ..., 1. -/
def along (h : ℕ) := joinEnds (0 :: (List.range' 1 h).reverse)

structure Outer where
  kinds : List Kind
  probe : ℕ
  edges : List Edge
  deriving DecidableEq, Inhabited

def Outer.plan (o : Outer) : Plan :=
  ⟨o.kinds,along o.kinds.length,(gauge (0,o.probe)) :: o.edges.map gauge⟩

/-- A subgraph has its own local numbering starting at one and two
distinguished photon slots to be connected to the host. -/
structure Part where
  unit : Plan
  src : Slot
  dst : Slot
  deriving DecidableEq

def localD (r s : ℕ) : Part :=
  ⟨⟨[D r],[],[]⟩,(1,s),(1,1-s)⟩

def cycle (v : List Kind) (j : ℕ) (edges : List Edge) : Part :=
  ⟨⟨v,joinEnds (List.range' 1 v.length),edges.map gauge⟩,(1,0),(j,0)⟩

def move (d : ℕ) (i : Slot) : Slot := (d+i.1,i.2)
def slide (d : ℕ) (e : Edge) : Edge := (d+e.1,d+e.2)
def shift (d : ℕ) (e : Photon) : Photon := (move d e.1,move d e.2)

/-- Replaces exactly the named, oriented edge in the plan. The two
slots of a photon counterterm are always distinguished. -/
def add (M : Plan) (e : Photon) (v : Part) : Plan :=
  let d := M.sites.length
  ⟨M.sites ++ v.unit.sites,M.paths ++ v.unit.paths.map (slide d),
    (M.lights.erase e) ++ v.unit.lights.map (shift d) ++
      [(e.1,move d v.src),(move d v.dst,e.2)]⟩

def two (M : Plan) (e : Photon) (a b : Part) :=
  add (add M e a) (move M.sites.length a.dst,e.2) b

def separate (M : Plan) (e f : Photon) (a b : Part) := add (add M e a) f b

/-- The two basic polarization alphabets, in the order of the tables. -/
def one : ℕ → Part
  | 0 => cycle [A,A] 2 []
  | i+1 => localD 0 i

def next : ℕ → Part
  | 0 => cycle [A,A,A,A] 4 [(3,2)]
  | 1 => cycle [A,A,A,A] 3 [(4,2)]
  | 2 => cycle [A,A,A,A] 2 [(4,3)]
  | 3 => cycle [A,G 0] 2 []
  | 4 => cycle [G 0,A] 2 []
  | 5 => cycle [A,F 0,A] 3 []
  | 6 => cycle [A,A,F 0] 2 []
  | i+7 => localD 1 i

def schwinger : Outer := ⟨[A,A,A],2,[(1,3)]⟩
def nested (i j : ℕ) : Plan :=
  let v := next i
  let e := v.unit.lights.head?.getD ((0,0),(0,0))
  add (add schwinger.plan (gauge (1,3)) v) (shift 3 e) (one j)

/-- A four-current family is fixed by one orientation of the closed
cycle, the probe position, and its other photon contacts. -/
def box (h z probe : ℕ) (edges : List Edge) : Plan :=
  ⟨List.replicate (h+z) A,along h ++ joinEnds (List.range' (h+1) z),
    (gauge (0,probe)) :: edges.map gauge⟩

def withVertex (M : Plan) (i : ℕ) : Plan :=
  { M with sites := M.sites.set (i-1) (G 0) }

def withFermion (M : Plan) (i : ℕ) : Plan :=
  let t := M.sites.length+1
  let j := ((M.paths.find? (fun a => a.1 == i)).map Prod.snd).getD 0
  { M with sites := M.sites ++ [F 0],paths := M.paths.erase (i,j) ++ [(i,t),(t,j)] }

end Layout
end Campaign

end
end QED.OrderNine
end
