/-
Includes a generalization of SetALinkSum.lean from QED-dev.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignOrient
public import QED.FourLoop.Roster.CycleRevPerm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed cycles at arbitrary external valence
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign.Source


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

variable {nf na k N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {g : Graded.Grading κ}

def count (C : Contraction nf na κ) (v : Wick.FermionVertex κ) : ℕ :=
  ∑ t ∈ Finset.univ.filter
      (fun t : Wick.FermionVertex κ => C.1.1.SameCycle (.inr v) (.inr t)),
    (κ t.1).photonSlots

theorem counted (C : Contraction nf na κ) (v : Wick.FermionVertex κ) :
    count C v = cyclePhotons C v := by
  unfold count cyclePhotons
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext
  simp only [Finset.mem_filter]

def EvenClosed (C : Contraction nf na κ) :=
  ∀ v : Wick.FermionVertex κ, (∀ i, ¬ C.1.1.SameCycle (.inl i) (.inr v)) → count C v % 2 = 0

instance (C : Contraction nf na κ) : Decidable (EvenClosed C) := by
  unfold EvenClosed
  infer_instance

theorem even_iff : EvenClosed C ↔ ¬ HasOddCycle C := by
  constructor
  · rintro h ⟨v,hv,l,hl⟩
    have he := h v hv
    rw [counted,hl] at he
    omega
  · intro h v hv
    by_contra hn
    exact h ⟨v,hv,count C v / 2,by rw [← counted]; omega⟩

variable (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)

theorem cycle_map (C : Contraction nf na κ) (x y : Fin nf ⊕ Wick.FermionVertex κ) :
    (relabelK π hκ C).1.1.SameCycle (extFK π hκ x) (extFK π hκ y) ↔ C.1.1.SameCycle x y := by
  have key : ∀ i : ℤ, ((relabelK π hκ C).1.1 ^ i) (extFK π hκ x) =
      extFK π hκ ((C.1.1 ^ i) x) := by
    intro i
    have e : (relabelK π hκ C).1.1 = (extFK π hκ).permCongrHom C.1.1 := rfl
    rw [e, ← map_zpow, Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (extFK π hκ).injective (by rw [← key, hi])⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [key, hi]⟩

theorem cycle_rel (C : Contraction nf na κ) (v : Wick.FermionVertex κ) :
    count (relabelK π hκ C) (fvMap π hκ v) = count C v := by
  classical
  unfold count
  simp only [Finset.sum_filter]
  rw [← Equiv.sum_comp (fvMap π hκ)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he := cycle_map π hκ C (.inr v) (.inr t)
  simp only [extFK_inr] at he
  simp only [he,fvMap_val,hκ]

theorem even_map (C : Contraction nf na κ) :
    EvenClosed (relabelK π hκ C) ↔ EvenClosed C := by
  unfold EvenClosed
  rw [← Equiv.forall_congr_right (fvMap π hκ)]
  exact forall_congr' fun v => by
    rw [cycle_rel]
    have hc (i : Fin nf) :
        (relabelK π hκ C).1.1.SameCycle (.inl i) (.inr (fvMap π hκ v)) ↔
        C.1.1.SameCycle (.inl i) (.inr v) :=
      cycle_map π hκ C (.inl i) (.inr v)
    simp only [hc]

end Campaign.Source

end
end QED.OrderNine
end
