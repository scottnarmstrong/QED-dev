/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SpectatorKeys
public import QED.FourLoop.Roster.SpectatorStable
public import QED.FourLoop.Roster.BackBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Extract precisely the affected terms of the signed III sum
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetCPauli
open QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.GradedProof.VP2 QED.OrderNine.VertexReduction
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Spectator
noncomputable section
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D E : Ct} {p' p : Momentum} {μ i j : Fin 4}
open Ledger QED.Graded

theorem clean {r : RepC N} (h : r ∈ picked N) : IsOnePI r.rep :=
  (Charge.good (List.mem_filter.mp h).1).1

def deck (n : ℕ) : List Core :=
  (picked n).attach.map fun r => ⟨n,r.1,clean r.2⟩

variable (P : Params) (p' p : Momentum) (μ i j : Fin 4)

def price (D : Ct) (z : Core) := term P D p' p μ i j z.row

theorem read (D : Ct) (n : ℕ) :
    ((picked n).map (term P D p' p μ i j)).sum =
      ((bills n).map (price P p' p μ i j D)).sum := by
  have he : ((deck n).map Core.key).Perm ((bills n).map Core.key) := by
    simpa [deck,Function.comp_def,Core.key,confirmed] using match_key n
  have h := Source.Reduction.total_key (f:=price P p' p μ i j D)
    (fun a b hab => same P D p' p μ i j a.valid b hab) he
  simpa [deck,Function.comp_def,price] using h

theorem row (ho : Only D E) (n : ℕ) :
    ((Charge.byJob .III n).map (term P D p' p μ i j)).sum -
    ((Charge.byJob .III n).map (term P E p' p μ i j)).sum =
    ((bills n).map (price P p' p μ i j D)).sum -
    ((bills n).map (price P p' p μ i j E)).sum := by
  let l := Charge.byJob .III n
  let c := l.filter fun r => !(touches r)
  have he : c.map (term P D p' p μ i j) = c.map (term P E p' p μ i j) :=
    List.map_congr_left fun r hr => equal ho P p' p μ i j r
      ((Bool.not_eq_true' _).mp (List.mem_filter.mp hr).2)
  have hh : (picked n ++ c).Perm l := List.filter_append_perm touches l
  rw [← (hh.map _).sum_eq,← (hh.map _).sum_eq,List.map_append,List.map_append,
    List.sum_append,List.sum_append,read,read,he,add_sub_add_right_eq_sub]
theorem sum (f : Core → ℂ) :
    ∑ n ∈ Finset.range 10, ((bills n).map f).sum = (targets.map f).sum := by
  have he (l : List Core) (hl : ∀ r ∈ l, r.size < 10) :
      ∑ n ∈ Finset.range 10, ((l.filter fun r => r.size == n).map f).sum = (l.map f).sum := by
    induction l with
    | nil => simp
    | cons z l ih =>
      have h := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
      have hx : z.size ∈ Finset.range 10 := Finset.mem_range.mpr (hl z List.mem_cons_self)
      have hv (n : ℕ) : (((z::l).filter fun r => r.size == n).map f).sum =
          (if z.size = n then f z else 0) + ((l.filter fun r => r.size == n).map f).sum := by
        by_cases hz : z.size = n <;> simp [hz]
      simp only [hv,Finset.sum_add_distrib,Finset.sum_ite_eq,hx,ite_true,h,
        List.map_cons,List.sum_cons]
  exact he targets (by decide +kernel)

def chunk (D : Ct) := (1/I) * (targets.map (price P p' p μ i j D)).sum

theorem change (ho : Only D E) (ε : ℝ) :
    raw (lookup roster) .III P D p' p ε μ i j - raw (lookup roster) .III P E p' p ε μ i j =
      chunk {P with ε} p' p μ i j D - chunk {P with ε} p' p μ i j E := by
  rw [by_rows roster (by decide) (by decide)]
  simp only [signed,Matrix.of_apply,chunk,←mul_sub]
  rw [← sum,← sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine congrArg ((1/I)*·) (Finset.sum_congr rfl fun n _ => ?_)
  have h := row {P with ε} p' p μ i j ho n
  simp only [Charge.byJob,List.map_map,Function.comp_def,term] at h
  simp only [Entry.actual] at h
  exact h

end
end QED.OrderNine.Campaign.Spectator
end
