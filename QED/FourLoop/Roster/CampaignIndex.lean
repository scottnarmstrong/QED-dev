/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The physical partition identifies every table job by its full signature
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable (T : Roster)

/-- The short integer is only a prefilter. Matching requires the full code. -/
def hit (c : Code) (r : Entry N) :=
  decide (number c = r.stamp) && decide (c = code r.row)

theorem hit_iff {c : Code} {r : Entry N} : hit c r = true ↔ c = code r.row := by
  rw [hit,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨h ▸ r.computed,h⟩⟩

def lookup : Classifier Job := fun {N _κ} C g =>
  (((T.rows N).find? (hit (signature C g))).map Entry.job).getD .unassigned

theorem found_entry {E : Entry N} (h : E ∈ T.rows N) :
    (T.rows N).find? (hit (code E.row)) = some E := by
  cases he : (T.rows N).find? (hit (code E.row)) with
  | none => exact (List.find?_eq_none.mp he E h (hit_iff.mpr rfl)).elim
  | some r =>
    have hr := List.mem_of_find?_eq_some he
    have hq := hit_iff.mp (List.find?_some he)
    have hx : r.stamp = E.stamp := by rw [← E.computed,← r.computed,hq]
    exact congrArg some (List.inj_on_of_nodup_map (T.checked N).1 hr h hx)

def only (j : Job) : Roster where
  rows N := (T.rows N).filter fun r => decide (r.job = j)
  checked N := (T.checked N).filter _

theorem matched {g : Graded.Grading κ} {j : Job} (h : selects (only T j) C g) :
    lookup T C g = j := by
  obtain ⟨E,hE,π,hκ,rfl,rfl⟩ := h
  obtain ⟨hr,hj⟩ := List.mem_filter.mp hE
  rw [lookup,signature_relabel,show signature E.row.rep E.row.grad = code E.row from rfl,
    found_entry T hr]
  exact of_decide_eq_true hj

theorem by_job {g : Graded.Grading κ} {j : Job} (hj : j ≠ .unassigned) :
    (complement C g ∧ lookup T C g = j) ↔ selects (only T j) C g := by
  refine ⟨fun ⟨hc,he⟩ => ?_,fun h => ⟨included (only T j) h,matched T h⟩⟩
  rw [lookup] at he
  cases hx : (T.rows N).find? (hit (signature C g)) with
  | none => rw [hx] at he; exact (hj he.symm).elim
  | some r =>
    rw [hx] at he
    have hr : r ∈ T.rows N := List.mem_of_find?_eq_some hx
    refine ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true (show r.job = j from he)⟩,?_⟩
    exact (identifies r.irreducible hc.1.1.1.1).mp (hit_iff.mp (List.find?_some hx)).symm

theorem missing {g : Graded.Grading κ} :
    lookup T C g = .unassigned ↔ ∀ r ∈ T.rows N, signature C g ≠ code r.row := by
  rw [lookup]
  cases hx : (T.rows N).find? (hit (signature C g)) with
  | none =>
    exact ⟨fun _ r hr h => List.find?_eq_none.mp hx r hr (hit_iff.mpr h),fun _ => rfl⟩
  | some r =>
    exact ⟨fun h => (r.valid.1 h).elim,fun h =>
      (h r (List.mem_of_find?_eq_some hx) (hit_iff.mp (List.find?_some hx))).elim⟩

theorem covered_iff : Exhaustive (lookup T) ↔
    ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = 9 → complement C g → ∃ r ∈ T.rows N, signature C g = code r.row := by
  constructor
  · intro h N κ C g hg hc
    by_contra! he
    exact h C g hg hc ((missing T).mpr he)
  · intro h N κ C g hg hc he
    obtain ⟨r,hr,hh⟩ := h C g hg hc
    exact (missing T).mp he r hr hh

theorem assigned (j : Job) (hj : j ≠ .unassigned) :
    fiber complement (lookup T) j = selected (selects (only T j)) := by
  unfold fiber
  congr 1
  funext N κ C g
  exact propext (by_job T hj)

theorem open_job : raw (lookup T) .V = openSector := by
  classical
  rw [raw,ite_eq_left rfl,assigned T .V (by decide)]
  suffices selected (selects (only T .V)) = 0 by rw [this,zero_add]
  funext P D p' p ε μ
  ext α β
  simp only [selected,Graded.familyVertex,Matrix.of_apply,Graded.selectedPart,
    Pi.zero_apply,Matrix.zero_apply]
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero (fun _ _ => mul_eq_zero_of_right _ ?_)
  refine Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => ?_))
  refine Finset.sum_eq_zero (fun C hC => ?_)
  obtain ⟨E,hE,_⟩ := (Finset.mem_filter.mp hC).2
  exact (E.valid.2 (of_decide_eq_true (List.mem_filter.mp hE).2)).elim

def signed (j : Job) : Amplitude :=
  fun P D p' p ε μ => Matrix.of fun α β => (1/I) *
    ∑ N ∈ Finset.range 10, (((only T j).rows N).map fun E =>
      (E.sign:ℂ) * Graded.contractionValue {P with ε} (flavors P) D E.row.rep E.row.grad
        (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => α) (fun _ => β) (fun _ => μ)).sum

theorem by_rows {j : Job} (hj : j ≠ .unassigned) (hv : j ≠ .V) :
    raw (lookup T) j = signed T j := by
  rw [raw,ite_eq_right hv,add_zero,assigned _ _ hj]
  funext P D p' p ε μ
  rw [selected,signed_vertex]
  ext α β
  simp only [signed,Matrix.of_apply,repList,List.map_map,Function.comp_def,Entry.actual]


end Campaign

end
end QED.OrderNine
end
