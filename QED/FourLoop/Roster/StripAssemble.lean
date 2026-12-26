/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripWorker
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A family assembler accepting evaluations of just its own direct rows and requested cores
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


open ChainPilot

def Needs (j : Job) (i : ℕ) : Prop :=
  (∃ x ∈ accounts j, x.index = i) ∨ ∃ u ∈ calls j, u.index = i

instance (j : Job) (i : ℕ) : Decidable (Needs j i) := by unfold Needs; infer_instance

theorem relevant {j : Job} {i : ℕ} (h : Needs j i) : i ∈ shared := by
  rcases h with ⟨x,hx,rfl⟩|⟨u,hu,rfl⟩
  · exact shared_entries j x hx
  · exact (valid_calls j u hu).1

abbrev Rows := ∀ n : ℕ, RepC n → Response
abbrev Library := ℕ → Response

structure Done (j : Job) (f : Rows) (g : Library) : Prop where
  direct : ∀ {n} (E : Campaign.Entry n), E ∈ roster.rows n → E.job = j →
    E.row ∈ plainRows j n → Bridge E (f n E.row)
  lower : ∀ i, Needs j i → Evaluates i (g i)

def tabulate (j : Job) (f : Rows) (g : Library) : Response := fun P D p' p μ a b =>
  (1/I) * ((∑ n ∈ Finset.range 10, ((plainRows j n).map fun r => f n r P D p' p μ a b).sum)
    + ((calls j).map fun u => atData u.change (g u.index) P D p' p μ a b).sum
    + ((accounts j).map fun x => x.cost P D * g x.index P D p' p μ a b).sum)

variable {j : Job} {f : Rows} {g : Library} {P : Params} {D : Ct}

theorem Done.valid (h : Done j f g) {E : Campaign.Entry N} (he : E ∈ roster.rows N)
    (hj : E.job = j) : Regular E := by
  by_cases hd : E.row ∈ plainRows j N
  · exact (h.direct E he hj hd).regular
  · rw [←hj] at hd
    rcases plan he hd with ⟨_,_,_,hc⟩|⟨_,_,_,hc⟩ <;> exact hc.regular

theorem Done.out (h : Done j f g) (hd : through P D) (hp : Mixed.PositiveData P D)
    (hj : j ≠ .unassigned) (hv : j ≠ .V)
    (p' p : Momentum) (μ a b : Fin 4) :
    raw (lookup roster) j P D p' p P.ε μ a b = tabulate j f g P D p' p μ a b := by
  rw [by_rows _ hj hv,original_eq hd]
  change (1/I)*(todo j P D p' p μ a b + called j P D p' p μ a b + passed j P D p' p μ a b) = _
  unfold todo called passed tabulate
  congr 2
  · congr 1
    · refine Finset.sum_congr rfl fun n _ => congrArg List.sum (List.map_inj_left.mpr fun r hr => ?_)
      obtain ⟨e,he,hj',rfl⟩ := input_row (List.mem_filter.mp hr).1
      exact (h.direct e he hj' hr).eval hp p' p μ a b
    · refine congrArg List.sum (List.map_inj_left.mpr fun u hu => ?_)
      exact h.lower _ (.inr ⟨u,hu,rfl⟩) (Reuse.ready (valid_calls j u hu) hp) p' p μ a b
  · refine congrArg List.sum (List.map_inj_left.mpr fun x hx => ?_)
    exact congrArg (x.cost P D * ·) (h.lower _ (.inl ⟨x,hx,rfl⟩) (conditions hp) p' p μ a b)

end
end QED.OrderNine.Campaign.Charge
end
