/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.ProbeTargets
public import QED.FourLoop.Roster.SourceAll
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The signed value of a marked vertex before and after odd-cycle cancellation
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

theorem expand {α : Type} (g : ℕ → List α) (f : α → ℂ) (m : ℕ) :
    (((List.range m).flatMap g).map f).sum =
      ∑ n ∈ Finset.range m, ((g n).map f).sum := by
  rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  generalize List.range m = xs
  induction xs with
  | nil => rfl
  | cons n ys ih => rw [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih]

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F)
    (p' p : Fin 4 → ℝ) (μ α β : Fin 4)

def weight (x : Child) : ℂ :=
  (fermionSign x.row.rep : ℂ) *
    Graded.contractionValue P Φ D x.row.rep x.row.grad (fun _ => p') (fun _ => p)
      (fun _ => p'-p) (fun _ => α) (fun _ => β) (fun _ => μ)

theorem before (T : Table 1 1 k) (h : T.Complete) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C) k p' p μ α β =
      (1/I) * ((children T).map (weight P Φ D p' p μ α β)).sum := by
  change (1/I) * Graded.onePIPart P Φ D 1 1 k _ _ _ _ _ _ = _
  rw [T.raw h P Φ D _ _ _ (by simp),children,expand]
  simp only [Table.rawSum,List.map_map,Function.comp_def,weight,output,Entry.actual]
  rfl

theorem skip (l : List (Entry 1 1 k n)) (f : Child → ℂ) :
    ((l.map output).map (active f)).sum =
    (((l.filter (!·.discard)).map output).map f).sum := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih]
    cases he : e.discard <;> simp [he,active,output]

theorem after (T : Table 1 1 k) (h : T.Complete) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C) k p' p μ α β =
      (1/I) * ((children T).map (active (weight P Φ D p' p μ α β))).sum := by
  change (1/I) * Graded.onePIPart P Φ D 1 1 k _ _ _ _ _ _ = _
  rw [T.signed P Φ D _ _ _ (by simp) _ _ _ h,children,expand]
  simp only [skip]
  simp only [Table.keptSum,Table.even,List.map_map,Function.comp_def,weight,output,Entry.actual]
  rfl

/-- This form preserves all marked children. Cancellation may be applied to
their full sum after the insertion identity has been proved. -/
theorem marked_sum {S : Table 1 0 k} {m : ℕ} {T : Table 1 1 m} (h : T.Complete)
    {L : List Trial} (hL : Paired S L (children T))
    {J : Finset ℕ} (hj : ∀ x ∈ expected S, x.serial ∈ J) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C) m p' p μ α β =
      (1/I) * ∑ i ∈ J, byParent (weight P Φ D p' p μ α β) L (children T) i := by
  rw [before _ _ _ _ _ _ _ _ T h,hL.groups _ hj]

end Probe
end Campaign.Source

end
end QED.OrderNine
end
