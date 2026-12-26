/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.RegradeSource
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interfaces for computing a shared response only once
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

/-- A formula for the signed response of one common graph. We allow lower inputs
with no renormalization assumptions beyond the flavor agreement in Conditions,
so changes in the fermion and photon data can use the same proof. -/
def Evaluates (i : ℕ) (f : Response) :=
  ∀ {P : Params} {D : Ct}, Conditions P D → ∀ p' p μ a b,
    BaseValue (basisAt i) P D p' p μ a b = f P D p' p μ a b

def atData (c : Change) (f : Response) : Response :=
  fun P D => f P (c.patch P.e D)

theorem Reuse.ready {u : Reuse} (hu : u.Valid) {P : Params} {D : Ct}
    (h : Mixed.PositiveData P D) : Conditions P (u.change.patch P.e D) := by
  refine ⟨h.he,h.phys.ha,h.phys.hb,?_⟩
  intro f
  obtain ⟨_,hv,hm⟩ := h.ren.1 f _ hu.2.1
  simp [Change.patch,hv,hm]

variable {i : ℕ} {f : Response} {E : Campaign.Entry N}

theorem Evaluates.serves (h : Evaluates i f) (hi : i ∈ shared) :
    Serves (basisAt i) f :=
  ⟨fun hp p' p μ a b =>
    ⟨certified (conditions hp) (member_basis hi) p' p μ a b,h (conditions hp) _ _ _ _ _⟩⟩

theorem Evaluates.charge (h : Evaluates i f) (hi : i ∈ shared)
    (hn : 4 ≤ N) (he : code (reduced E.row) = (basisAt i).key) :
    Bridge E (share (labels E.row.grad) f) :=
  reuse (h.serves hi) hn he

theorem Evaluates.regrade {c : Change} (h : Evaluates i f)
    (hi : (Reuse.mk i c).Valid)
    (he : code E.row = (Reuse.mk i c).expanded.key) :
    Bridge E (atData c f) := by
  have hv := Reuse.bridge (E:=E) hi he
  refine ⟨hv.regular,?_⟩
  intro P D hp p' p μ a b
  exact (hv.eval hp p' p μ a b).trans (h (Reuse.ready hi hp) p' p μ a b)

theorem Evaluates.base (i : ℕ) : Evaluates i (BaseValue (basisAt i)) :=
  fun _ _ _ _ _ _ => rfl

end
end QED.OrderNine.Campaign.Charge
end
