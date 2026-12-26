/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixRest

/-!
# An orbit selector for graded rows with two insertions
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

open OrderNine

/-- True places the two-loop insertion next to the incoming leg. -/
abbrev Label := Bool × Fin 3 × Fin 9

structure Entry (N : ℕ) where
  tag : Label
  row : RepC N
  irreducible : IsOnePI row.rep
  external : ¬ Normal row.rep
  even : EvenCycles row.rep
  degree : Graded.gradedOrder row.kinds row.grad = 9
  grades : ∀ t, row.grad t ≤ 9
  numbered : order row.rep = List.finRange N

structure Table where
  rows : ∀ N, List (Entry N)
  distinct : ∀ N, ((rows N).map fun r => key r.row).Nodup
  bound : ∀ N, 9 < N → rows N = []

variable (T : Table)

def selects : Selection := fun {N κ} C g =>
  ∃ E ∈ T.rows N, ∃ π : Equiv.Perm (Fin N), ∃ h : ∀ t, κ (π t) = E.row.kinds t,
    C = relabelK π h E.row.rep ∧ g = gradMap π h E.row.grad

theorem subset {g : Graded.Grading κ} (h : selects T C g) : restSel C g := by
  obtain ⟨E,_,π,hκ,rfl,rfl⟩ := h
  exact remains π hκ E.irreducible E.external E.even _

abbrev ix (N : ℕ) := Fin (T.rows N).length
def atIx (i : ix T N) := (T.rows N).get i

theorem unique {i j : ix T N} {π π' : Equiv.Perm (Fin N)}
    (h : ∀ t, κ (π t) = (atIx T i).row.kinds t)
    (h' : ∀ t, κ (π' t) = (atIx T j).row.kinds t)
    (hc : relabelK π h (atIx T i).row.rep = relabelK π' h' (atIx T j).row.rep)
    (hg : gradMap π h (atIx T i).row.grad = gradMap π' h' (atIx T j).row.grad) :
    i = j ∧ π = π' := by
  obtain ⟨he,hp⟩ := equal_orbit (atIx T i).numbered (atIx T j).numbered h h' hc hg
  refine ⟨?_,hp⟩
  have hi (k : ix T N) :
      ((T.rows N).map fun r => key r.row).get (k.cast (List.length_map _).symm) =
      key (atIx T k).row := by simp [atIx]
  have hk := (List.Nodup.get_inj_iff (T.distinct N)).mp
    ((hi i).trans ((congrArg key he).trans (hi j).symm))
  exact Fin.ext (by simpa using congrArg Fin.val hk)

end QED.ChainPilot.Mixed
end
