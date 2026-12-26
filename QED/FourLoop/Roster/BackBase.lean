/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripAssemble
public import QED.FourLoop.Roster.FeedTransfer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The partition of the 67 shared responses into lower-order families
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open QED.CyclePilot
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Charge
noncomputable section


open VertexReduction Ledger
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {g : Graded.Grading κ}


namespace Return
open ChainPilot

inductive Part
  | single | slot | high | chain | light | av | af | cb | cd | fb | fd
  deriving DecidableEq

def Part.ids : Part → List ℕ
  | .single => [13]
  | .slot => [4,8]
  | .high => [5,9]
  | .chain => [15,17,24,26,38,40,47,77,96]
  | .light => [127,128,135,136,137,138]
  | .av => [95,97,98]
  | .af => [37,39]
  | .cb => [89,92,99,105,107,114,120,125,140,146,149,152]
  | .cd => [30,31,33,35,41,43,48,49,52,55,56,62,64,65,66,67,68,69,78,79,80,81,82,83]
  | .fb => [46,75]
  | .fd => [16,23,25,27]

def parts : List Part := [.single,.slot,.high,.chain,.light,.av,.af,.cb,.cd,.fb,.fd]

theorem covers : (parts.flatMap Part.ids).Perm shared ∧ shared.Nodup := by decide +kernel

structure Point where
  P : Params
  q : Momentum
  p : Momentum
  μ : Fin 4
  a : Fin 4
  b : Fin 4

namespace Point

variable (y : Point) (D : Ct)

def val (z : Core) := BaseValue z y.P D y.q y.p y.μ y.a y.b

def over (l : List Core) := (1/I) * (l.map (y.val D)).sum
def group (s : Part) := y.over D (s.ids.map basisAt)
def x (k : ℕ) := (VertexReduction.delta y.P.e D electron k : ℂ)
def aux (f d : ℕ) := Change.patch ⟨f,d⟩ y.P.e D

def extra (j : Job) :=
  (1/I) * (called j y.P D y.q y.p y.μ y.a y.b + passed j y.P D y.q y.p y.μ y.a y.b)

def directPart (j : Job) :=
  (1/I) * todo j y.P D y.q y.p y.μ y.a y.b

theorem base {X : Params} (hd : through X D) (j : Job) :
    signed roster j y.P D y.q y.p y.P.ε y.μ y.a y.b = y.directPart D j + y.extra D j := by
  have hg : signed roster j y.P D y.q y.p y.P.ε = grouped j y.P D y.q y.p y.P.ε := by
    funext μ
    ext a b
    rw [signed,grouped,Matrix.of_apply,Matrix.of_apply,direct,← settled hd,← Finset.sum_add_distrib]
    refine congrArg ((1/I)*·) (Finset.sum_congr rfl fun n _ => ?_)
    rw [left,right,←cases_list,byJob,List.map_map]
    refine congrArg List.sum (List.map_inj_left.mpr fun e _ => ?_)
    rw [Function.comp_apply,term,e.actual]
  rw [hg]
  change (1/I) * (direct j y.P D y.q y.p y.μ y.a y.b + passed j y.P D y.q y.p y.μ y.a y.b) = _
  rw [direct_eq,add_assoc,mul_add]
  rfl

theorem match_sum {l u : List Core} (h : (l.map Core.key).Perm (u.map Core.key)) :
    y.over D l = y.over D u := by
  unfold over
  congr 1
  exact Source.Reduction.total_key
    (fun a b hh => same y.P D y.q y.p y.μ y.a y.b a.valid b hh) h

theorem append (l u : List Core) : y.over D (l++u) = y.over D l + y.over D u := by
  rw [over,List.map_append,List.sum_append,mul_add]; rfl

end Point

end Return
end
end QED.OrderNine.Campaign.Charge
end
