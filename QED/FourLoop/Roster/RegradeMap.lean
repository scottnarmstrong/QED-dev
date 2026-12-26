/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.RegradePatch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reuse the exact lower-table contraction, routing and fermion sign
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


open Graded ChainPilot

structure Reuse where
  index : ℕ
  change : Change

def Reuse.base (u : Reuse) := basisAt u.index

def Reuse.expanded (u : Reuse) : Core :=
  ⟨u.base.size,⟨u.base.row.kinds,u.base.row.rep,u.change.grade u.base.row.kinds⟩,u.base.valid⟩

def Reuse.Valid (u : Reuse) :=
  u.index ∈ shared ∧ u.change.fermion < 2 ∧ ∀ i, u.base.row.grad i = 0

instance (u : Reuse) : Decidable u.Valid := by unfold Reuse.Valid; infer_instance

theorem member_basis {i : ℕ} (hi : i ∈ shared) : basisAt i ∈ basis := by
  rw [← read]
  exact List.mem_map_of_mem (totals.2.2.2.1 i hi)

theorem Reuse.valid_base {u : Reuse} (h : u.Valid) : u.base ∈ basis := member_basis h.1

theorem Reuse.plain {u : Reuse} (h : u.Valid) : ∀ t, u.base.row.kinds t ≠ .gaugeCt := by
  intro t ht
  have hm := (marked_iff u.base.row).mpr ⟨t,ht⟩
  rw [sizes.2.2.2.2.2 _ (valid_base h)] at hm
  cases hm

theorem Reuse.amplitude {u : Reuse} (h : u.Valid) (P : Params) (D : Ct) :
    Graded.regulatedAmplitude P (OrderNine.flavors P) D u.expanded.row.rep u.expanded.row.grad =
    Graded.regulatedAmplitude P (OrderNine.flavors P) (u.change.patch P.e D)
      u.base.row.rep u.base.row.grad := by
  rw [show u.base.row.grad = 0 from funext h.2.2]
  funext p k l a b m
  exact u.change.regulated P _ D u.base.row.rep p k l a b m (plain h)

theorem Reuse.regular {u : Reuse} (h : u.Valid) {P : Params} {D : Ct}
    (hp : Mixed.PositiveData P D) (p' p : Momentum) (μ a b : Fin 4) :
    OK u.expanded.row P D p' p μ a b := by
  have hs : Conditions P (u.change.patch P.e D) := by
    refine ⟨hp.he,hp.phys.ha,hp.phys.hb,?_⟩
    intro f
    obtain ⟨_,hu,hv⟩ := hp.ren.1 f _ h.2.1
    simp [Change.patch,hu,hv]
  unfold OK VertexReduction.Regular density
  rw [amplitude h P D]
  exact certified hs (valid_base h) p' p μ a b

def Reuse.response (u : Reuse) : Response := fun P D =>
  BaseValue u.base P (u.change.patch P.e D)

theorem Reuse.equality {u : Reuse} (h : u.Valid) (P : Params) (D : Ct)
    (p' p : Momentum) (μ a b : Fin 4) :
    term P D p' p μ a b u.expanded.row = u.response P D p' p μ a b := by
  unfold term response BaseValue Graded.contractionValue
  rw [amplitude h P D]
  rfl

theorem Reuse.serves {u : Reuse} (h : u.Valid) : Serves u.expanded u.response :=
  ⟨fun hp p' p μ a b => ⟨regular h hp p' p μ a b,equality h _ _ _ _ _ _ _⟩⟩

theorem Reuse.bridge {E : Campaign.Entry N} {u : Reuse} (h : u.Valid)
    (hk : code E.row = u.expanded.key) : Bridge E u.response := by
  constructor
  · intro P D hp p' p μ a b
    exact reg_same (r:=E.row) (z:=u.expanded) E.irreducible hk (regular h hp p' p μ a b)
  · intro P D hp p' p μ a b
    exact (same P D p' p μ a b E.irreducible _ hk).trans (equality h _ _ _ _ _ _ _)

end
end QED.OrderNine.Campaign.Charge
end
