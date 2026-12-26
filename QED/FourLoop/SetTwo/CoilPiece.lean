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
# A uniform contour continuation for bubble and local polarization factors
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

variable {A : Piece}
open QED.PowerCounting.Polarization (kinetic)
open Mixed (weight)

def leg (P : Params) (D : Ct) (f : Fields) (l : A.Photon → Id)
    (k : CVec) (i j : Id) : A.Rule → ℂ
  | .gauge a => I * P.e * gamma (l a) i j
  | .current a => I * ((P.e^2 * D.d₁ f 0 * P.e : ℝ) : ℂ) * gamma (l a) i j
  | .kinetic => kinetic P D f k i j

theorem leg_ok (P : Params) (D : Ct) (f : Fields) (l : A.Photon → Id)
    (k : CVec) (i j : Id) (u : A.Rule) :
    Continues (fun z => Mixed.node {P with ε := 1*prescriptionAt z} D f l
      (ax z k) i j u) (leg P D f l k i j u) := by
  cases u with
  | gauge a => exact Continues.const (I * P.e * gamma (l a) i j)
  | current a => exact Continues.const (I * ((P.e^2 * D.d₁ f 0 * P.e : ℝ) : ℂ) * gamma (l a) i j)
  | kinetic => exact kinetic_lift P D f k i j

def cell (P : Params) (D : Ct) (A : Piece) (k : CVec)
    (q : Fin A.d → CVec) (a : Duo) (f : Colors A) (s : Cell A) :=
  ((∏ i, leg P D (f (A.cycle i)) (indices a s.1) (A.electron k q i)
      (s.2.1 i) (s.2.2 i) (A.rule i)) * ∏ _ : Fin A.c, localCT P D A.grade k a) *
    (∏ i, electron ((flavors P).mass (f (A.cycle i))) (A.electron k q i)
      (s.2.2 i) (s.2.1 (A.next i))) *
    ∏ i, wire P (A.photon k q i) (s.1 i).1 (s.1 i).2

def insert (P : Params) (D : Ct) (A : Piece) (k : CVec)
    (q : Fin A.d → CVec) (a : Duo) :=
  (-1:ℂ)^A.n * (1/I) * Mixed.norm A.d *
    ∑ f, weight P f * ∑ s, cell P D A k q a f s

structure Allowed (P : Params) (A : Piece) (k : CVec) (q : Fin A.d → CVec) : Prop where
  fermions : ∀ i f, denC ((flavors P).mass f) 0 (A.electron k q i) ≠ 0
  light : ∀ j, Free P (A.photon k q j)

variable {k : CVec} {q : Fin A.d → CVec}

theorem lift_cell (h : Allowed P A k q) (D : Ct) (a : Duo) (f : Colors A) (s : Cell A) :
    Continues (fun z => Mixed.pieceTerm {P with ε := 1*prescriptionAt z}
      D A (ax z k) (ax z ∘ q) a f s) (cell P D A k q a f s) := by
  unfold Mixed.pieceTerm Mixed.siteTerm Mixed.spinTerm Mixed.internalTerm cell
  have hf (ε : ℝ) : flavors {P with ε} = flavors P := rfl
  simp only [← Mixed.Piece.map_electron,← map_photon,hf]
  apply Continues.mul
  · apply Continues.mul
    · apply Continues.mul
      · exact Continues.prod _ (fun i _ => leg_ok P D _ _ _ _ _ _)
      · exact Continues.prod _ (fun _ _ => ct_lift P D k _ a)
    · refine Continues.prod _ fun i _ => ?_
      exact electron_lift _ (s.2.2 i) (s.2.1 (A.next i)) (h.fermions i (f (A.cycle i)))
  · exact Continues.prod _ (fun i _ => wire_lift P _ (s.1 i).1 (s.1 i).2 (h.light i))

theorem lift_inner (h : Allowed P A k q) (D : Ct) (a : Duo) :
    Continues (fun z => Mixed.inner {P with ε := 1*prescriptionAt z}
      D A (ax z k) (ax z ∘ q) a) (insert P D A k q a) := by
  refine Continues.mul (Continues.const _) (Continues.sum _ fun f _ => ?_)
  refine Continues.mul (Continues.const (weight P f)) (Continues.sum _ fun s _ => ?_)
  exact lift_cell h D a f s
end
end QED.ChainPilot.Marked.Coil
end
