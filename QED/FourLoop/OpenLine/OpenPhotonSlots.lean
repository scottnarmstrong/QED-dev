/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenLinearWord

/-!
# Count each of the two photon ends in an arbitrary ordered graph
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
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

open QED.Dirac QED.TwoLoop.LimitCovariance
open Function
variable {A : LiftMat} {S T : Spin}

variable (O : OpenData C L)

def pair (i : Fin (L+L)) : Fin L := Sum.elim id id (finSumFinEquiv.symm i)
def tail (c : Fin L) : Fin (L+L) := finSumFinEquiv (.inl c)
def head (c : Fin L) : Fin (L+L) := finSumFinEquiv (.inr c)

theorem ends (c : Fin L) :
    ∃ v w, v ≠ w ∧ Finset.univ.filter (fun i => pair i = c) = {v,w} := by
  refine ⟨tail c,head c,fun h => (by cases finSumFinEquiv.injective h),?_⟩
  apply Finset.ext
  intro v
  rw [Finset.mem_filter]
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective v
  rcases i with x|x <;> simp only [pair,tail,head,Equiv.symm_apply_apply,
    Finset.mem_insert,Finset.mem_singleton,Equiv.apply_eq_iff_eq] <;> simp

def endSlot (i : Fin (L+L)) : Wick.PhotonSlot κ :=
  Sum.elim (fun c => (O.phot c).1) (fun c => (O.phot c).head) (finSumFinEquiv.symm i)
def slot : Fin (L+L+1) → Wick.PhotonSlot κ := Fin.cons O.x0 (endSlot O)

theorem info (i : Fin (L+L)) : endSlot O i ≠ O.x0 ∧ O.tag (endSlot O i).1 = pair i := by
  obtain ⟨c,rfl⟩ := finSumFinEquiv.surjective i
  rcases c with c|c
  · simpa only [endSlot,pair,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,id_eq] using O.htail' c
  · simpa only [endSlot,pair,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,id_eq] using O.hhead' c

theorem endSlot_inj (h : Standard C) : Injective (endSlot O) := by
  intro i j e
  have he := (info O i).2.symm.trans ((congrArg (fun a : Wick.PhotonSlot κ => O.tag a.1) e).trans
    (info O j).2)
  obtain ⟨ci,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨cj,rfl⟩ := finSumFinEquiv.surjective j
  rcases ci with a|a <;> rcases cj with b|b <;>
    simp only [endSlot,pair,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,id_eq] at he e <;> subst b
  · rfl
  · exact (h.ordered (O.phot a)).ne (congrArg Sigma.fst e) |>.elim
  · exact (h.ordered (O.phot a)).ne (congrArg Sigma.fst e.symm) |>.elim
  · rfl

def positions (h : Standard C) : Fin (L+L+1) ↪ Fin (n+1) where
  toFun i := O.ord.symm (slot O i).1
  inj' := by
    intro i j e
    have he := h.slot_inj (O.ord.symm.injective e)
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [slot] at he ⊢
    · exact ((info O _).1 he.symm).elim
    · exact ((info O _).1 he).elim
    · exact endSlot_inj O h he

theorem position (h : Standard C) (i : Fin (L+L+1)) :
    O.ord (positions O h i) = (slot O i).1 := O.ord.apply_symm_apply _

theorem ontoSlot : Surjective (slot O) := by
  intro a
  rcases O.hcov a with rfl|⟨c,rfl|rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨(tail c).succ,by simp [slot,endSlot,tail]⟩
  · exact ⟨(head c).succ,by simp only [slot,Fin.cons_succ,endSlot,head,Equiv.symm_apply_apply,Sum.elim_inr]⟩

def label (μ : Fin 4) (r : Fin L → Fin 4) : Fin (L+L+1) → Fin 4 :=
  Fin.cons μ (fun v => r (pair v))

theorem label_eq (μ : Fin 4) (r : Fin L → Fin 4) (i : Fin (L+L+1)) :
    O.lab μ r (slot O i).1 = label μ r i := by
  cases i using Fin.cases with
  | zero => simp [slot,label,OpenData.lab]
  | succ i =>
    have hh : (endSlot O i).1 ≠ O.x0.1 := fun e => (info O i).1 (O.hslot _ e)
    simp [slot,label,OpenData.lab,hh,(info O i).2]

end Shell

end
end QED.OpenCatalogue.Routing
end
