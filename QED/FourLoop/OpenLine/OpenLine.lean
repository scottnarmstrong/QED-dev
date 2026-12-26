/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenUnimodular
public import QED.TwoLoop.LoopBound
import QED.WickModel.ThreePointClassificationBasic

/-!
# The electron backbone of any standard open representative
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

structure Standard (C : Contraction 1 1 κ) : Prop where
  hk : ∀ v, κ v ≠ .photonCt
  std : Std C
  one : IsOnePI C

theorem standard_of_entry {K : ℕ} (hK : 0 < K) (R : RepC (n+1)) (hr : R ∈ entries K (n+1)) :
    Standard R.rep := by
  refine ⟨?_,?_,(entry_props hK R hr).1⟩
  · obtain ⟨w,_,h⟩ := List.mem_flatMap.mp hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact kind_ne w
  · obtain ⟨w,_,h⟩ := List.mem_flatMap.mp hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    exact (std_of_mem (kind_ne w) (by omega) hc).1

namespace Standard
variable (h : Standard C)
include h

theorem open_only : ThreeLoop.IsOpenLineOnly C :=
  isOpenLineOnly_of_seLine (all_on_line h.hk h.std)

theorem cyc (x : Fin 1 ⊕ Wick.FermionVertex κ) : Equiv.Perm.SameCycle C.1.1 x (.inl 0) := by
  rcases x with a|t
  · rw [Subsingleton.elim a 0]
  obtain ⟨w,he,hw⟩ := h.open_only t.1
  rw [show t = w from Subtype.ext he.symm]
  exact hw.symm

theorem end_out (t : Wick.FermionVertex κ) : C.1.1 (.inl 0) = .inr t ↔ t.1 = 0 := by
  rw [h.std,OpenCatalogue.first,node h.hk (Nat.zero_lt_succ _),Sum.inr.injEq]
  exact ⟨fun he => congrArg Subtype.val he.symm,fun he => Subtype.ext he.symm⟩

theorem end_in (t : Wick.FermionVertex κ) : C.1.1 (.inr t) = .inl 0 ↔ t.1 = Fin.last n := by
  rw [h.std,OpenCatalogue.next]
  have hv : (Fin.last n).val = n := rfl
  by_cases ht : t.1.val + 1 < n+1
  · rw [node h.hk ht]
    simp [show t.1 ≠ Fin.last n by omega]
  · have he : t.1 = Fin.last n := by omega
    simp [toFN,he]

theorem edge (i : Fin n) :
    ∃ f : FermionLine C, f.1.1 = i.castSucc ∧ f.tail.1 = i.succ := by
  obtain ⟨f,hf,he⟩ := successive h.hk h.std (u:=i.castSucc) (v:=i.succ) rfl
  exact ⟨f,hf,congrArg Prod.fst he⟩

def strand (i : Fin n) : FermionLine C := (h.edge i).choose

theorem head_at (i : Fin n) : (h.strand i).1.1 = i.castSucc := (h.edge i).choose_spec.1
theorem tail_at (i : Fin n) : (h.strand i).tail.1 = i.succ := (h.edge i).choose_spec.2

theorem bij : Function.Bijective h.strand := by
  constructor
  · intro a b e
    exact Fin.ext (congrArg (@Fin.val (n+1)) ((h.head_at a).symm.trans
      ((congrArg (fun f : FermionLine C => f.1.1) e).trans (h.head_at b))))
  · intro f
    have he : f.1.1 ≠ Fin.last n := by
      intro hu
      have he := f.2
      rw [(h.end_in f.1).mpr hu] at he
      cases he
    have hv : (Fin.last n).val = n := rfl
    let i : Fin n := ⟨f.1.1.val,by omega⟩
    exact ⟨i,Subtype.ext (Subtype.ext ((h.head_at i).trans (Fin.ext rfl)))⟩

def x0 : Wick.PhotonSlot κ := photonExt h.one.1 0

theorem at_x0 : C.1.2 (.inl 0) = .inr h.x0 := (Sum.inr_getRight _ _).symm

theorem ext_in : C.1.2 (.inr h.x0) = .inl 0 := apply_inr_photonExt h.one.1 0

theorem slot0 (a : Wick.PhotonSlot κ) : a.2.val = 0 := by
  have ht : (κ a.1).photonSlots ≤ 1 := by
    have h₁ := h.hk a.1
    cases he : κ a.1 <;> first | decide | exact (h₁ he).elim
  have ha := a.2.isLt
  omega

theorem slot_inj : Function.Injective (fun a : Wick.PhotonSlot κ => a.1) := by
  rintro ⟨t,x⟩ ⟨u,y⟩ he
  change t = u at he
  subst u
  have hx : x = y := Fin.ext ((h.slot0 ⟨t,x⟩).trans (h.slot0 ⟨t,y⟩).symm)
  rw [hx]

theorem ordered (g : PhotonLine C) : g.1.1 < g.head.1 := by
  have hl := photonKey_lt_head g
  simp only [Wick.photonKey,h.slot0] at hl
  omega

theorem end_kind : κ (Fin.last n) ≠ .fermionCt := by
  suffices ∃ a : Wick.PhotonSlot κ, a.1 = Fin.last n by
    obtain ⟨a,ha⟩ := this
    intro he
    have hl : 0 < (κ a.1).photonSlots := Nat.zero_lt_of_lt a.2.isLt
    rw [ha,he] at hl
    exact Nat.not_lt_zero _ hl
  cases n with
  | zero => exact ⟨h.x0,by omega⟩
  | succ m =>
    have hc := (irreducible h.hk (by omega) h.std).mp h.one
    obtain ⟨a,_,ha⟩ := hc (Fin.last m).castSucc (by simp)
    rcases e : C.1.2 (.inr a) with i|b
    · simp [e] at ha
    have hlt : (Fin.last m).castSucc < b.1 := by simpa [e] using ha
    have ha : (Fin.last m).castSucc.val = m := rfl
    have hb : (Fin.last (m+1)).val = m+1 := rfl
    exact ⟨b,by omega⟩

theorem n_photons : Fintype.card (PhotonLine C) = loopCount C :=
  setE_card_photons h.open_only h.one.1 h.one.2.1

end Standard

end
end QED.OpenCatalogue.Routing
end
