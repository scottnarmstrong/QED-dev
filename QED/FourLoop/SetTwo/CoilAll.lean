/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilProduct
public import QED.FourLoop.SetTwo.CoilResult
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Simultaneously separate all polarization loops in the three signed selections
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

open OrderNine.Campaign OrderNine.Campaign.Ledger
variable {j : Job} {f : ℕ → List Host}

def assembled (f : ℕ → List Host) (P : Params) (D : Ct) (p' p : Vec) : Vertex :=
  fun μ => Matrix.of fun i j => (1/I) * ∑ n ∈ Finset.range 10,
    ((f n).map (fun H => nested P D H p' p (i,j,μ))).sum

def Formula (j : Job) (f : ℕ → List Host) (P : Params) (D : Ct) (p' p : Vec) :=
  (∀ n, ∀ H ∈ f n, ∀ t, Decomposed P D H p' p t) ∧
    Approaches (Campaign.raw (lookup roster) j P D p' p) (assembled f P D p' p)

theorem compose (hr : ∀ n, Pack j (roster.rows n) (f n))
    (hd : Done j roster f P D p' p) :
    Formula j f P D p' p := by
  have h (n) (H : Host) (h : H ∈ f n) (t : Ends) : Decomposed P D H p' p t := by
    obtain ⟨e,X,hv,_⟩ := packed (hr n) h
    exact decompose hv.split (hd.1 n H h).1 (hd.1 n H h).2 t
  refine ⟨h,?_⟩
  have he : signed f P D p' p = assembled f P D p' p := by
    funext μ
    ext i j
    simp only [signed,assembled,Matrix.of_apply]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun n _ => ?_)
    exact congrArg List.sum (List.map_congr_left fun H hh => (h n H hh _).value)
  rw [← he]
  exact hd.2

theorem nested_setII (hp : Regulated P) (hd : OrderNine.lower P D) (hb : band P p' p) :
    Formula .IIc hostsIIc P D p' p ∧
    Formula .IIa hostsIIa P D p' p ∧
    Formula .IIb hostsIIb P D p' p := by
  obtain ⟨hc,ha,hu⟩ := setII hp hd hb
  exact ⟨compose routedIIc hc,compose routedIIa ha,compose routedIIb hu⟩

def substituted (U : Device) (f : ℕ → List Host) (P : Params) (D : Ct) (p' p : Vec) : Vertex :=
  fun μ => Matrix.of fun i j => (1/I) * ∑ n ∈ Finset.range 10,
    ((f n).map (fun H => zeta^H.s * ∫ x, placed P D H p' p (i,j,μ) U x)).sum

theorem reduce {U : Device} (hr : ∀ n, Pack j (roster.rows n) (f n))
    (hd : Formula j f P D p' p) (hu : ∀ n, ∀ H ∈ f n, Many P D H p' p U) :
    (∀ n, ∀ H ∈ f n, ∀ t, Integrable (placed P D H p' p t U)) ∧
    Approaches (Campaign.raw (lookup roster) j P D p' p) (substituted U f P D p' p) := by
  have h (n) (H : Host) (h : H ∈ f n) (t : Ends) :=
    replace (hu n H h) (by obtain ⟨_,_,hx,_⟩ := packed (hr n) h; exact hx.count) (hd.1 n H h t)
  refine ⟨fun n H hH t => (h n H hH t).1,?_⟩
  have he : assembled f P D p' p = substituted U f P D p' p := by
    funext μ
    ext i j
    simp only [assembled,substituted,Matrix.of_apply]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun n _ => ?_)
    exact congrArg List.sum (List.map_congr_left fun H hh => (h n H hh _).2)
  rw [← he]
  exact hd.2
end
end QED.ChainPilot.Marked.Coil
end
