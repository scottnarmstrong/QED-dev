/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SearchCut
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A closed leaf represents at most one signature, including counterterm grades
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
variable {s : State} {u : ℕ → Site N} {x y : Port}

variable {D : Contraction nf na κ'} {g' : Graded.Grading κ'} {u' : ℕ → Site N}

variable [Rooted nf na]

theorem wire_map (π : Equiv.Perm (Fin N)) (hk : ∀ t, κ' (π t) = κ t)
    (h : ∀ a b, Wire C a b → Wire D (change π a) (change π b)) :
    D = relabelK π hk C := by
  refine Subtype.ext (Prod.ext (Equiv.ext fun x => ?_) (Equiv.ext fun s => ?_))
  · obtain ⟨x,rfl⟩ := (extFK π hk).surjective x
    have hf : change π (outgoing x) = outgoing (extFK π hk x) := by cases x <;> rfl
    have hh := h _ _ (.forw x)
    have hh' := (Wire.forw (C:=C) x).relabel π hk
    rw [hf] at hh hh'
    exact site_inj (Rooted.fermion (na:=na)) (congrArg Prod.fst ((hh.unique (.forw _) rfl).symm.trans
      (hh'.unique (.forw _) rfl)))
  · obtain ⟨s,rfl⟩ := (extPK π hk).surjective s
    have hp : change π (light s) = light (extPK π hk s) := by cases s <;> rfl
    have hh := h _ _ (.photon s)
    have hh' := (Wire.photon (C:=C) s).relabel π hk
    rw [hp] at hh hh'
    exact light_inj ((hh.unique (.photon _) rfl).symm.trans (hh'.unique (.photon _) rfl))

namespace Fits
variable (h : Fits C g s u) (h' : Fits D g' s u') (hz : s.todo = []) (hc : IsOnePI C)
include h h' hz hc

theorem renumber : ∃ π : Equiv.Perm (Fin N), ∀ i ≤ s.n, (u i).map π = u' i := by
  obtain ⟨v,hv⟩ := h.numbered hz hc
  have ht (a : Fin N) : ∃ t, some t = u' (v (some a)) := by
    apply Option.ne_none_iff_exists.mp
    rw [Ne,h'.zero_only (hv _).1,← h.zero_only (hv _).1,(hv _).2]
    exact Option.some_ne_none a
  let f (t : Fin N) := (ht t).choose
  have hf (t : Fin N) : some (f t) = u' (v (some t)) := (ht t).choose_spec
  have inj : Function.Injective f := by
    intro a b he
    have hv' := h'.inj _ (hv (some a)).1 _ (hv (some b)).1
      ((hf a).symm.trans ((congrArg some he).trans (hf b)))
    exact Option.some.inj (((hv _).2).symm.trans ((congrArg u hv').trans (hv _).2))
  let π := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩)
  refine ⟨π,fun i hi => ?_⟩
  by_cases hi' : i = 0
  · rw [hi',h.base,h'.base]
    rfl
  obtain ⟨a,ha⟩ := h.for_index hv hi hi'
  have hb : u i = some a := ha ▸ (hv (some a)).2
  rw [hb,Option.map_some]
  exact (hf a).trans (congrArg u' ha)

theorem same : signature C g = signature D g' := by
  obtain ⟨π,hπ⟩ := h.renumber h' hz hc
  have tt (t : Fin N) : tag g' (some (π t)) = tag g (some t) := by
    obtain ⟨i,hi,he⟩ := seen_iff.mp (h.reached hz hc (some t))
    have he' := hπ i hi
    rw [he,Option.map_some] at he'
    rw [he',h'.tags i hi,← he,h.tags i hi]
  have hk (t) : κ' (π t) = κ t := congrArg Prod.fst (tt t)
  have hgrade : g' = gradMap π hk g := by
    apply OpenCatalogue.determined
    funext a
    obtain ⟨t,rfl⟩ := π.surjective a
    rw [OpenCatalogue.cost_map]
    exact congrArg Prod.snd (tt t)
  have he : D = relabelK π hk C := by
    apply wire_map
    intro a b hw
    obtain ⟨e,he,hr⟩ := h.recorded hz hw (h.reached hz hc _)
    obtain ⟨hi,hj,hw'⟩ := h'.sound e he
    have hp (x : Port) (hx : x.1 ≤ s.n) : change π (pin u x) = pin u' x :=
      Prod.ext (hπ _ hx) rfl
    rw [← hp _ hi,← hp _ hj] at hw'
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hw'
    · exact hw'.symm
  rw [hgrade,he,signature_relabel]

end Fits

end Search
end Campaign

end
end QED.OrderNine
end
