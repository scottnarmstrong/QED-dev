/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The incidence certificate determines every port of the typed contraction
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

namespace Layout
variable {nf na N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {g : Graded.Grading κ} {M : Plan} {p : Fin N → ℕ}

namespace Represents

variable (h : Represents M p C g)
include h

theorem pos (i : Fin N) : 0 < p i :=
  by
    obtain ⟨j,hj,hp⟩ := List.mem_range'.mp (h.2.2.1.mem_iff.mp (List.mem_map_of_mem (List.mem_finRange i)))
    omega

theorem injective : Function.Injective p := by
  have hn := h.2.2.1.nodup_iff.mpr (List.nodup_range' ..)
  exact fun a b => List.inj_on_of_nodup_map hn (List.mem_finRange a) (List.mem_finRange b)

theorem coverage (i : ℕ) (hi : 0 < i) (hi' : i ≤ N) : ∃ t, p t = i := by
  have hm : i ∈ List.range' 1 N := List.mem_range'.mpr ⟨i-1,by omega,by omega⟩
  obtain ⟨t,_,ht⟩ := List.mem_map.mp (h.2.2.1.mem_iff.mpr hm)
  exact ⟨t,ht⟩

theorem site (i : Fin N) :
    M.sites[p i - 1]? = some (κ i,OpenCatalogue.cost g i) := h.2.2.2.1 i

theorem finj : Function.Injective (@fname nf N κ p) := by
  rintro (i|x) (j|y) he
  · have hh := h.1
    have e : i = j := Fin.ext (by omega)
    exact congrArg Sum.inl e
  · exact (Nat.ne_of_gt (h.pos y.val) he.symm).elim
  · exact (Nat.ne_of_gt (h.pos x.val) he).elim
  · exact congrArg Sum.inr (Subtype.ext (h.injective he))

theorem pinj : Function.Injective (@pname na N κ p) := by
  rintro (i|x) (j|y) he
  · exact congrArg Sum.inl (Fin.ext (congrArg Prod.snd he))
  · exact (Nat.ne_of_gt (h.pos y.fst) (congrArg Prod.fst he.symm)).elim
  · exact (Nat.ne_of_gt (h.pos x.fst) (congrArg Prod.fst he)).elim
  · exact congrArg Sum.inr (ps_ext (h.injective (congrArg Prod.fst he)) (congrArg Prod.snd he))

theorem fermion (x y : FPort nf κ) :
    (fname p x,fname p y) ∈ M.paths ↔ C.1.1 x = y := by
  rw [← h.2.2.2.2.1.mem_iff]
  constructor
  · intro hm
    obtain ⟨z,_,he⟩ := List.mem_map.mp hm
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    rw [← h.finj h₁]
    exact h.finj h₂
  · rintro rfl
    exact List.mem_map.mpr ⟨x,fs_mem x,rfl⟩

theorem photon (x y : PPort na κ) :
    (pname p x,pname p y) ∈ both M.lights ↔ C.1.2 x = y := by
  rw [← h.2.2.2.2.2.mem_iff]
  constructor
  · intro hm
    obtain ⟨z,_,he⟩ := List.mem_map.mp hm
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    rw [← h.pinj h₁]
    exact h.pinj h₂
  · rintro rfl
    exact List.mem_map.mpr ⟨x,ps_mem x,rfl⟩

end Represents

end Layout
end Campaign

end
end QED.OrderNine
end
