/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilRoute
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Every open and closed electron and every photon avoids the poles
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}

variable {b : Times H.l}

structure Fits (P : Params) (H : Host) (p' p : Vec) (b : Times H.l) : Prop where
  electrons : ∀ i : ELine H, At p' p b (pF i) P.m
  photons : ∀ j : PLine H, At p' p b (pG j) (min P.mγ P.Λ)

theorem Fits.on_graph (hs : Fits P H p' p b) (h : Valid X gr) :
    Room P (h.mom p' p (base b)) := by
  rintro (i|j)
  · obtain ⟨a,rfl⟩ := h.electrons.surjective i
    rw [h.mom_e]
    exact hs.electrons a
  obtain ⟨a,rfl⟩ := h.photons.surjective j
  rw [h.mom_g]
  split
  · rw [Pi.neg_apply,abs_neg]
    exact hs.photons a
  exact hs.photons a

theorem Fits.wave (h : Fits P H p' p b) (hp : Regulated P)
    (x : PowerCounting.Loops H.l) (i : ELine H) (f : Fields) :
    denC ((flavors P).mass f) 0 (applyRow p' p (point b x) (pF i)) ≠ 0 := by
  apply off hp.hm (h.electrons i)
  exact QED.GradedProof.RPi4.le_leptonFlavors_mass P noHeavy hp.h₁ hp.h₂
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) f

theorem Fits.wire (h : Fits P H p' p b) (hp : Regulated P)
    (x : PowerCounting.Loops H.l) (j : PLine H) :
    Free P (applyRow p' p (point b x) (pG j)) :=
  ⟨off (lt_min hp.hγ hp.hΛ) (h.photons j) (min_le_left _ _) _,
    off (lt_min hp.hγ hp.hΛ) (h.photons j) (min_le_right _ _) _⟩

theorem part_at (p' p : Vec) (w : CLoops H.l) (i : Fin H.r) :
    applyRow p' p w ∘ part H i = pickLoop H w i := by
  funext j
  simp [part,basis,applyRow,pickLoop]

def carry (H : Host) (p' p : Vec) (w : CLoops H.l) (i : Fin H.r) :=
  applyRow p' p w (H.feed i)

theorem feed_real (p' p : Vec) (b : Times H.l) (x : PowerCounting.Loops H.l) (i : Fin H.r) (t : ℝ) :
    feed H p' p (path b x t) i = ax t (carry H p' p (point b x) i) :=
  path_real _ _ _ _ _ _
end
end QED.ChainPilot.Marked.Coil
end
