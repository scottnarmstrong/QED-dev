/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SearchPorts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The matching exposed by the search is deterministic and satisfies the port rules
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink
namespace Search

variable {nf na N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {g : Graded.Grading κ}

variable {a b c d : Pin N}

theorem Wire.symm (w : Wire C a b) : Wire C b a := by
  cases w with
  | forw x => exact .back x
  | back x => exact .forw x
  | photon s =>
    have h := Wire.photon (C:=C) (C.1.2 s)
    rwa [(C.2 s).1] at h

theorem Wire.valid (w : Wire C a b) : Live nf na κ b := by
  cases w with
  | forw x => exact (live_f _).2
  | back x => exact (live_f _).1
  | photon s => exact live_p _

theorem Wire.separate (w : Wire C a b) : a ≠ b := by
  cases w with
  | forw x => intro he; exact Nat.zero_ne_one (congrArg Prod.snd he)
  | back x => intro he; exact Nat.zero_ne_one (congrArg Prod.snd he.symm)
  | photon s => exact fun he => (C.2 _).2 (light_inj he.symm)

theorem Wire.kind_ok (w : Wire C a b) : compatible a.2 b.2 = true := by
  cases w with
  | forw x | back x => rfl
  | photon s => simp [compatible,light_pos]

theorem siteF_none {x : Fer nf κ} (hx : siteF x = none) : ∃ i, x = .inl i := by
  cases x with
  | inl i => exact ⟨_,rfl⟩
  | inr x => cases hx

theorem light_none {x : Pho na κ} (hx : (light x).1 = none) : ∃ i, x = .inl i := by
  cases x with
  | inl i => exact ⟨_,rfl⟩
  | inr x => cases hx

theorem Wire.exterior (w : Wire C a b) (ha : ExternalsAttached C)
    (h : a.1 = none) : b.1 ≠ none := by
  intro he
  cases w with
  | forw x =>
    obtain ⟨i,rfl⟩ := siteF_none h
    obtain ⟨j,hj⟩ := siteF_none he
    exact ha.1 i j hj
  | back x =>
    obtain ⟨i,rfl⟩ := siteF_none he
    obtain ⟨j,hj⟩ := siteF_none h
    exact ha.1 i j hj
  | photon s =>
    obtain ⟨i,rfl⟩ := light_none h
    obtain ⟨j,hj⟩ := light_none he
    exact ha.2 i j hj

theorem light_ne_out (s : Pho na κ) (x : Fer nf κ) : light s ≠ outgoing x := by
  intro h
  have hh := light_pos s
  rw [h,outgoing] at hh
  exact (by decide : ¬ 2 ≤ 0) hh

theorem light_ne_in (s : Pho na κ) (x : Fer nf κ) : light s ≠ incoming x := by
  intro h
  have hh := light_pos s
  rw [h,incoming] at hh
  exact (by decide : ¬ 2 ≤ 1) hh

theorem Wire.unique [Rooted nf na] (w : Wire C a b) (v : Wire C c d) (he : a = c) : b = d := by
  cases w with
  | forw x =>
    cases v with
    | forw y => rw [site_inj (Rooted.fermion (na:=na)) (show siteF x = siteF y from congrArg Prod.fst he)]
    | back y => exact (Nat.zero_ne_one (congrArg Prod.snd he)).elim
    | photon t => exact (light_ne_out _ _ he.symm).elim
  | back x =>
    cases v with
    | forw y => exact (Nat.zero_ne_one (congrArg Prod.snd he.symm)).elim
    | back y =>
      rw [C.1.1.injective (site_inj (Rooted.fermion (na:=na)) (show siteF (C.1.1 x) = siteF (C.1.1 y)
        from congrArg Prod.fst he))]
    | photon t => exact (light_ne_in _ _ he.symm).elim
  | photon s =>
    cases v with
    | forw y => exact (light_ne_out _ _ he).elim
    | back y => exact (light_ne_in _ _ he).elim
    | photon t => rw [light_inj he]

def change (π : Equiv.Perm (Fin N)) (a : Pin N) : Pin N := (a.1.map π,a.2)

theorem Wire.relabel (w : Wire C a b) (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t) :
    Wire (relabelK π hκ C) (change π a) (change π b) := by
  have hf (x : Fer nf κ) : siteF (extFK π hκ x) = (siteF x).map π := by cases x <;> rfl
  have hp (s : Pho na κ) : light (extPK π hκ s) = change π (light s) := by cases s <;> rfl
  cases w with
  | forw x =>
    have hv := Wire.forw (C:=relabelK π hκ C) (extFK π hκ x)
    rw [relabelK_fst_apply,outgoing,incoming,hf,hf] at hv
    exact hv
  | back x =>
    have hv := Wire.back (C:=relabelK π hκ C) (extFK π hκ x)
    rw [relabelK_fst_apply,outgoing,incoming,hf,hf] at hv
    exact hv
  | photon s =>
    have hv := Wire.photon (C:=relabelK π hκ C) (extPK π hκ s)
    rwa [relabelK_snd_apply,hp,hp] at hv

theorem by_wire [Rooted nf na] {C' : Contraction nf na κ}
    (h : ∀ a b, Wire C a b → Wire C' a b) : C = C' := by
  refine Subtype.ext (Prod.ext (Equiv.ext fun x => ?_) (Equiv.ext fun s => ?_))
  · have hv := (h _ _ (.forw x)).unique (.forw x) rfl
    exact site_inj (Rooted.fermion (na:=na)) (congrArg Prod.fst hv)
  · exact light_inj ((h _ _ (.photon s)).unique (.photon s) rfl)

end Search
end Campaign

end
end QED.OrderNine
end
