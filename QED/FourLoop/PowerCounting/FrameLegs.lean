/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameIndex
public import QED.TwoLoop.ChordLoopLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# External legs and the internal endpoints partition all slots, for arbitrary arities
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Frame
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}

structure Legs (C : Contraction nf na κ) where
  a : Fin nf → FermionVertex κ
  b : Fin nf → FermionVertex κ
  c : Fin na → PhotonSlot κ
  out_eq : ∀ i, C.1.1 (.inl i) = .inr (a i)
  in_eq : ∀ i, C.1.1 (.inr (b i)) = .inl i
  vec_eq : ∀ i, C.1.2 (.inl i) = .inr (c i)

theorem nonempty_legs (h : ExternalsAttached C) : Nonempty (Legs C) := by
  have ha (i : Fin nf) : ∃ t, C.1.1 (.inl i) = .inr t := by
    cases he : C.1.1 (.inl i) with
    | inl j => exact (h.1 _ j he).elim
    | inr t => exact ⟨t,rfl⟩
  have hb (i : Fin nf) : ∃ t, C.1.1 (.inr t) = .inl i := by
    obtain ⟨t,ht⟩ := C.1.1.surjective (.inl i)
    rcases t with j|t
    · exact (h.1 j _ ht).elim
    · exact ⟨t,ht⟩
  have hc (i : Fin na) : ∃ t, C.1.2 (.inl i) = .inr t := by
    cases he : C.1.2 (.inl i) with
    | inl j => exact (h.2 _ j he).elim
    | inr t => exact ⟨t,rfl⟩
  choose a h₁ using ha
  choose b h₂ using hb
  choose c h₃ using hc
  exact ⟨a,b,c,h₁,h₂,h₃⟩

structure Split {E U V : Type} (a : E → V) (f : U → V) : Prop where
  outer : Function.Injective a
  inj : Function.Injective f
  disj : ∀ i u, a i ≠ f u
  all : ∀ v, (∃ i, a i = v) ∨ ∃ u, f u = v

variable (H : Legs C)

theorem left_split : Split H.a (FermionLine.tail (C:=C)) where
  outer i j h := Sum.inl.inj (C.1.1.injective (by rw [H.out_eq,H.out_eq,h]))
  inj := tail_inj
  disj := by
    intro i f h
    have e := H.out_eq i
    rw [h,← sigma] at e
    exact Sum.inl_ne_inr (C.1.1.injective e)
  all := by
    intro t
    obtain ⟨s,hs⟩ := C.1.1.surjective (.inr t)
    rcases s with i|u
    · rw [H.out_eq] at hs
      exact .inl ⟨i,Sum.inr.inj hs⟩
    · let f : FermionLine C := ⟨u,by simp [hs]⟩
      exact .inr ⟨f,Sum.inr.inj ((sigma f).symm.trans hs)⟩

theorem right_split : Split H.b (Subtype.val : FermionLine C → FermionVertex κ) where
  outer i j h := Sum.inl.inj ((H.in_eq i).symm.trans (by rw [h,H.in_eq]))
  inj := Subtype.val_injective
  disj := by
    intro i f h
    have e := H.in_eq i
    rw [h,sigma] at e
    exact Sum.inr_ne_inl e
  all := by
    intro t
    cases ht : C.1.1 (.inr t) with
    | inl i => exact .inl ⟨i,Sum.inr.inj (C.1.1.injective ((H.in_eq i).trans ht.symm))⟩
    | inr u => exact .inr ⟨⟨t,by simp [ht]⟩,rfl⟩

theorem light_split : Split H.c (side (C:=C)) where
  outer i j h := Sum.inl.inj (C.1.2.injective (by rw [H.vec_eq,H.vec_eq,h]))
  inj := side_inj
  disj := by
    intro i x hx
    have he := H.vec_eq i
    rw [hx] at he
    cases x with
    | inl g =>
      have hne := C.1.2.injective (he.trans (photon g).symm)
      exact Sum.inl_ne_inr hne
    | inr g =>
      have hne := C.1.2.injective (he.trans (back g).symm)
      exact Sum.inl_ne_inr hne
  all := by
    intro t
    cases ht : C.1.2 (.inr t) with
    | inl i =>
      have hu := (congrArg C.1.2 ht).symm.trans (C.2 _).1
      exact .inl ⟨i,Sum.inr.inj ((H.vec_eq i).symm.trans hu)⟩
    | inr u =>
      have hu := (congrArg C.1.2 ht).symm.trans (C.2 _).1
      right
      rcases lt_trichotomy (Wick.photonKey t) (Wick.photonKey u) with h|h|h
      · exact ⟨.inr ⟨t,u,ht,h⟩,rfl⟩
      · have he := Chord.photonKey_injective h
        rw [he] at ht
        exact ((C.2 _).2 ht).elim
      · let g : PhotonLine C := ⟨u,t,hu,h⟩
        exact ⟨.inl g,Sum.inr.inj ((photon g).symm.trans hu)⟩

end
end QED.PowerCounting.Frame
end
