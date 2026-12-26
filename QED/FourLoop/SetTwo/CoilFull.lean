/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilPiece
public import QED.FourLoop.SetTwo.CoilOuter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Full complex integrand for an arbitrary list of marked insertions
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

theorem Fits.inner (h : Fits P H p' p b) (hp : Regulated P)
    (x : PowerCounting.Loops H.l) (i : Fin H.r) :
    Allowed P (H.A i) (carry H p' p (point b x) i) (pickLoop H (point b x) i) := by
  constructor
  · intro j f
    have ht := h.wave hp x (.inr ⟨i,j⟩) f
    rw [pF,Mixed.Piece.map_electron,part_at] at ht
    exact ht
  · intro j
    have ht := h.wire hp x (.inr ⟨i,j⟩)
    rw [pG,map_photon,part_at] at ht
    exact ht

def body (P : Params) (D : Ct) (H : Host) (p' p : Vec) (w : CLoops H.l) (t : Ends)
    (d : Keys H) :=
  Mixed.norm H.s * ∑ y, chain P D H p' p w t d y

def full (P : Params) (D : Ct) (H : Host) (p' p : Vec) (t : Ends) (w : CLoops H.l) :=
  ∑ d, body P D H p' p w t d *
    ∏ i, I * insert P D (H.A i) (carry H p' p w i) (pickLoop H w i) (d.2 i)

theorem lift_one (h : Fits P H p' p b) (hp : Regulated P)
    (D : Ct) (x : PowerCounting.Loops H.l) (i : Fin H.r) (a : Duo) :
    Continues (fun z => Mixed.inner {P with ε := 1*prescriptionAt z} D (H.A i)
      (feed H p' p (path b x z) i) (pickLoop H (path b x z) i) a)
        (insert P D (H.A i) (carry H p' p (point b x) i) (pickLoop H (point b x) i) a) := by
  simp only [feed_real]
  exact lift_inner (h.inner hp x i) D a

theorem full_test (h : Fits P H p' p b) (hp : Regulated P) (D : Ct) (t : Ends) :
    Test (fun ε => raw {P with ε} D H p' p t) b (full P D H p' p t ∘ point b) := by
  intro x
  unfold Function.comp full body raw onHost
  refine Continues.sum _ fun d _ => Continues.mul (Continues.mul
    (Continues.const _) (Continues.sum _ fun y _ => chain_lift D h hp x t d y)) ?_
  exact Continues.prod _ fun i _ => (Continues.const I).mul (lift_one h hp D x i (d.2 i))
end
end QED.ChainPilot.Marked.Coil
end
