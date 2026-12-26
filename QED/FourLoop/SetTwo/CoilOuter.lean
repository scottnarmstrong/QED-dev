/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilSafety
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Continuation of the open chain and the external photon factors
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

open QED.PowerCounting.Polarization (kinetic)

def event {b : ℕ} (P : Params) (D : Ct) (f : Fields) (l : Option (Fin b) → Id)
    (k : CVec) (i j : Id) : Rule b → ℂ
  | .gauge a => I * P.e * gamma (l a) i j
  | .current a => I * ((P.e^2 * D.d₁ f 0 * P.e : ℝ) : ℂ) * gamma (l a) i j
  | .kinetic => kinetic P D f k i j

theorem event_ok {b : ℕ} (P : Params) (D : Ct) (f : Fields) (l : Option (Fin b) → Id)
    (k : CVec) (i j : Id) (u : Rule b) :
    Continues (fun z => openNode {P with ε := 1*prescriptionAt z} D f l
      (ax z k) i j u) (event P D f l k i j u) := by
  cases u with
  | gauge a => exact Continues.const (I * P.e * gamma (l a) i j)
  | current a => exact Continues.const (I * ((P.e^2 * D.d₁ f 0 * P.e : ℝ) : ℂ) * gamma (l a) i j)
  | kinetic => exact kinetic_lift P D f k i j

def arrives (H : Host) (p' p : Vec) (w : CLoops H.l) : Fin (H.m+1) → CVec :=
  Fin.cons (cv p) (fun j => applyRow p' p w (H.electron j))

def chain (P : Params) (D : Ct) (H : Host) (p' p : Vec) (w : CLoops H.l)
    (t : Ends) (d : Keys H) (y : Spin H) :=
  (∏ i, event P D (.inl 0) (fun a => a.elim t.2.2 d.1) (arrives H p' p w i)
    ((Fin.snoc y.1 t.1 : Fin (H.m+1) → Id) i) ((Fin.cons t.2.1 y.2 : Fin (H.m+1) → Id) i)
      (H.rule i)) *
    (∏ i, electron P.m (applyRow p' p w (H.electron i)) (y.2 i) (y.1 i)) *
    ∏ i, wire P (applyRow p' p w (H.light i)) (atTip d (H.start i)) (atTip d (H.stop i))

variable {b : Times H.l} (D : Ct)

theorem arrive_real (p' p : Vec) (b : Times H.l) (x : PowerCounting.Loops H.l) (z : ℝ)
    (i : Fin (H.m+1)) :
    incoming H p' p (path b x z) i = ax z (arrives H p' p (point b x) i) := by
  cases i using Fin.cases with
  | zero => simp [incoming,arrives,ax_cv]
  | succ i =>
    rw [incoming,arrives,Fin.cons_succ,Fin.cons_succ]
    exact path_real ..

theorem chain_lift (h : Fits P H p' p b) (hp : Regulated P)
    (x : PowerCounting.Loops H.l) (t : Ends) (d : Keys H) (y : Spin H) :
    Continues (fun z => spinPath {P with ε := 1*prescriptionAt z} D H p' p
      (path b x z) t d y) (chain P D H p' p (point b x) t d y) := by
  unfold spinPath atOpen spine links chain
  simp only [arrive_real,path_real]
  apply Continues.mul
  · apply Continues.mul
    · exact Continues.prod _ fun i _ =>
        event_ok P D (.inl 0) _ (arrives H p' p (point b x) i) _ _ (H.rule i)
    · exact Continues.prod _ fun i _ => electron_lift _ (y.2 i) (y.1 i) (m:=P.m)
        (h.wave hp x (.inl i) (.inl 0))
  · exact Continues.prod _ fun i _ => wire_lift P _ (atTip d (H.start i)) (atTip d (H.stop i))
      (h.wire hp x (.inl i))
end
end QED.ChainPilot.Marked.Coil
end
