/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripCores
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The four possible charge polynomials and their multiplicities
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open QED.CyclePilot
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Charge
noncomputable section


open VertexReduction
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {g : Graded.Grading κ}


/-- Ordered levels of the erased vertices. In degree three there are three ways
to put level one before level zero and three to put it after level zero. -/
def words (k n : ℕ) : List (List ℕ) :=
  match k with
  | 1 => [[3]]
  | 3 => [[2],[2],[2],[0,1],[0,1],[0,1],[1,0],[1,0],[1,0],[0,0,0]]
  | 5 => List.replicate n [1] ++ List.replicate (n.choose 2) [0,0]
  | 7 => List.replicate n [0]
  | _ => []

def polynomial (x : ℕ → ℂ) (k n : ℕ) : ℂ :=
  match k with
  | 1 => x 3
  | 3 => 3 * x 2 + 6 * x 0 * x 1 + x 0 ^ 3
  | 5 => n * x 1 + n.choose 2 * x 0 ^ 2
  | 7 => n * x 0
  | _ => 0

def weight (P : Params) (D : Ct) (z : Core) :=
  polynomial (fun j => (VertexReduction.delta P.e D (OrderNine.flavors P).openLine j : ℂ)) z.grade z.gauges

theorem words_sum (P : Params) (D : Ct) (z : Core) :
    ((words z.grade z.gauges).map (scalar P.e D (OrderNine.flavors P).openLine)).sum =
      weight P D z := by
  unfold weight
  generalize z.grade = k
  match k with
  | 0 | 2 | 4 | 6 | _+8 => rfl
  | 1 | 3 | 5 | 7 =>
    simp [words,polynomial,scalar,List.sum_replicate,nsmul_eq_mul]
    all_goals ring_nf
    all_goals simp

def wanted := ids.flatMap fun i =>
  (words (basisAt i).grade (basisAt i).gauges).map (i,·)

def rank (q : Request) := q.1 * 1000 + q.2.foldl (fun a x => 5*a+x+1) 0

def sort : ℕ → List Request → List Request
  | 0,xs => xs
  | i+1,xs =>
    let r := sort i xs
    r.filter (fun q => (rank q).testBit i) ++ r.filter (fun q => !(rank q).testBit i)

theorem sorted (xs : List Request) (m : ℕ) : (sort m xs).Perm xs := by
  induction m with
  | zero => exact List.Perm.refl _
  | succ m ih => exact (List.filter_append_perm (fun q => (rank q).testBit m) _).trans ih

end
end QED.OrderNine.Campaign.Charge
end
