/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripLive
public import QED.FourLoop.Roster.StripPolynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum charge insertions once per lower coefficient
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


def price (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4) (q : Request) :=
  scalar P.e D (OrderNine.flavors P).openLine q.2 * term P D p' p μ a b (basisAt q.1).row

variable {P : Params} {D : Ct}
variable (p' p : Momentum) (μ a b : Fin 4)

theorem one {r : RepC N} {q : Request}
    (hi : Genuine r) (he : identify r = ref basisAt q)
    {X : Params} (hd : through X D) :
    term P D p' p μ a b r = price P D p' p μ a b q := by
  have hk : code (reduced r) = (basisAt q.1).key := congrArg Prod.fst he
  have hj : labels r.grad = q.2 := congrArg Prod.snd he
  have hi' : IsOnePI (reduced r).rep := (irreducible r.rep).mpr hi.1
  rw [price,← same P D p' p μ a b hi' _ hk,← hj,← labels_product]
  have h := ninth hd hi.1 hi.2.le (OrderNine.flavors P)
  rw [term,term,reduced]
  simp only [sign,(reduction P _ D (fun _ => a) (fun _ => b) (fun _ => μ) hi.1 h
    (pOut:=fun _ => p') (pIn:=fun _ => p) (kIn:=fun _ => p'-p) (by simp)).1]
  ring

theorem batch {X : Params} (hd : through X D) (l : List (RepC N)) (rs : List Request)
    (h : ∀ r ∈ l, Genuine r) (he : l.map identify = rs.map (ref basisAt)) :
    (l.map (term P D p' p μ a b)).sum = (rs.map (price P D p' p μ a b)).sum := by
  induction l generalizing rs with
  | nil => cases rs <;> simp_all
  | cons r xs ih =>
    cases rs with
    | nil => simp at he
    | cons q qs =>
      obtain ⟨hq,hqs⟩ := List.cons.inj he
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
        one _ _ _ _ _ (h r List.mem_cons_self) hq hd,ih _ _ hqs]
      exact fun _ hr => h _ (List.mem_cons_of_mem _ hr)

theorem unroll {ι κ' : Type} (l : List ι) (g : ι → List κ') (f : κ' → ℂ) :
    ((l.flatMap g).map f).sum = (l.map fun i => ((g i).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

def amount (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4) (z : Core) :=
  weight P D z * term P D p' p μ a b z.row

theorem packed (P : Params) (D : Ct) :
    (wanted.map (price P D p' p μ a b)).sum =
      (basis.map (amount P D p' p μ a b)).sum := by
  rw [wanted,unroll,← read,List.map_map]
  refine congrArg List.sum (List.map_inj_left.mpr fun i _ => ?_)
  simp only [List.map_map,Function.comp_def,price,amount,←words_sum]
  rw [List.sum_map_mul_right]

end
end QED.OrderNine.Campaign.Charge
end
