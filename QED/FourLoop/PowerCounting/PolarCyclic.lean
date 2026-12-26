/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalences on lines, vertices, and closed electron circuits
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}

abbrev Channel (s : ℕ) := Unit ⊕ Fin s
abbrev Paint (s : ℕ) := Channel s → Fields

def channel : Slot l s → Channel s := Sum.elim (fun _ => .inl ()) (.inr ∘ Prod.fst)
def origin (hl : 0 < l) : Channel s → Slot l s :=
  Sum.elim (fun _ => .inl ⟨0,hl⟩) (fun i => .inr (i,0))

theorem origin_channel (hl : 0 < l) (j : Channel s) :
    channel (origin hl j) = j := by cases j <;> rfl

theorem around (hl : 0 < l) {Y : Type} (f : Fin l → Y) (h : ∀ j, f (advance j) = f j)
    (i : Fin l) : f ⟨0,hl⟩ = f i := by
  have e (k : ℕ) (hk : k < l) : f ⟨0,hl⟩ = f ⟨k,hk⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < l := by omega
      exact (ih hk').trans (by simpa [advance,hk] using (h ⟨k,hk'⟩).symm)
  exact e _ _

namespace Valid
variable (h : Valid B w X g)
include h

def fv : Slot w.length s ≃ FermionVertex κ := Equiv.ofBijective _ h.fermions
def photonsAt : Port G ≃ PhotonSlot κ := Equiv.ofBijective _ h.slots
def spin : Slot w.length s ≃ FermionLine C := Equiv.ofBijective _ h.electrons
def light : Fin G ≃ PhotonLine C := Equiv.ofBijective _ h.photons
def arcs : Arc w.length G s ≃ Line C := Equiv.sumCongr h.spin h.light
def allSites : Slot w.length s ⊕ Fin d ≃ Fin N := Equiv.ofBijective _ h.vertices

theorem next_v (j : Slot w.length s) :
    C.1.1 (.inr (X.v j)) = .inr (X.v (nextSlot j)) := by
  rw [← h.heads j,← h.tails j,sigma]

def rank : SpinEnds C → Channel s := Sum.elim Fin.elim0 (channel ∘ h.fv.symm)

theorem rank_at (i : Slot w.length s) : h.rank (.inr (X.v i)) = channel i := by
  exact congrArg channel (h.fv.symm_apply_apply i)

theorem rank_fixed (a : SpinEnds C) : h.rank (C.1.1 a) = h.rank a := by
  rcases a with i|v
  · exact i.elim0
  obtain ⟨j,rfl⟩ := h.fermions.2 v
  rw [h.next_v,h.rank_at,h.rank_at]
  cases j <;> rfl

variable (hl : 0 < w.length)

theorem orbit_at (i : Slot w.length s) :
    orbit C (.inr (X.v (origin hl (channel i)))) = orbit C (.inr (X.v i)) := by
  let f (j) := orbit C (.inr (X.v j))
  have hh (j) : f (nextSlot j) = f j := by
    unfold f
    rw [← h.next_v]
    exact Quotient.sound (Equiv.Perm.SameCycle.refl _ _).apply_left
  rcases i with i|⟨j,i⟩
  · exact around hl (fun k => f (.inl k)) (fun k => hh (.inl k)) i
  exact around (by decide : 0 < 2) (fun k => f (.inr (j,k))) (fun k => hh (.inr (j,k))) i

def loopEquiv : Channel s ≃ ClosedLoop C where
  toFun j := ⟨orbit C (.inr (X.v (origin hl j))),fun i => i.elim0⟩
  invFun z := h.rank z.1.out
  left_inv j := by
    exact (same_value h.rank h.rank_fixed (Quotient.out_eq _)).trans
      ((h.rank_at _).trans (origin_channel hl j))
  right_inv z := by
    apply Subtype.ext
    change orbit C (.inr (X.v (origin hl (h.rank z.1.out)))) = z.1
    apply Eq.trans _ (Quotient.out_eq z.1)
    cases hx : z.1.out with
    | inl i => exact i.elim0
    | inr v =>
      obtain ⟨j,rfl⟩ := h.fermions.2 v
      rw [h.rank_at]
      exact h.orbit_at hl j

theorem tag_at (i : Slot w.length s) :
    tag C (.inr (X.v i)) = some (h.loopEquiv hl (channel i)) := by
  unfold tag classify
  rw [← h.orbit_at hl i]
  exact dite_eq_left (fun i => i.elim0)

end Valid

end
end QED.PowerCounting.Polarization
end
