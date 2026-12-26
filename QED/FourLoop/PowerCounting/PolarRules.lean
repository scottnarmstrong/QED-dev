/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarPaint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex line and site factors at grading zero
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
open QED.TwoLoop.Bridge QED.GradedProof

abbrev Indices (l s : ℕ) := Slot l s → Idx
abbrev Gauge (G : ℕ) := Port G → Idx
def Pinned (y : Gauge G) := ∀ i, y (.inl i) = 2
abbrev Lor (G : ℕ) := {y : Gauge G // Pinned y}

def gaugeV (P : Params) (i : Idx) : Mat := (I * P.e) • gamma i

def kinetic (P : Params) (D : Ct) (f : Fields) (k : CVec) : Mat :=
  (-I) • (((P.e^2 * D.d₂ f 0 : ℝ):ℂ) • slashC k +
    ((P.e^2 * D.dm f 0 * (flavors P).mass f : ℝ):ℂ) • (1 : Mat))

def insertion (P : Params) (D : Ct) (f : Fields) (y : Gauge G) (k : CVec) :
    Option (Port G) → Mat
  | none => kinetic P D f k
  | some p => gaugeV P (y p)

def prop (P : Params) (ε : ℝ) (f : Fields) (k : CVec) : Mat :=
  (1/I) • epC ((flavors P).mass f) ε k

def bridge (P : Params) (ε : ℝ) (k : CVec) (i j : Idx) : ℂ :=
  (1/I) * phC P.mγ P.Λ ε k i j

def photonV (P : Params) (D : Ct) (k : CVec) (i j : Idx) : ℂ :=
  -(I/2) * (((P.e^2 * D.d₃ 0 : ℝ):ℂ) *
    (dotC k k * (Minkowski.metric i j : ℂ) - k i * k j))

theorem photonV_real (P : Params) (D : Ct) (k : Vec) (i j : Idx) :
    photonV P D (cv k) i j =
    -(I/2) * ((P.e^2 * D.d₃ 0 * twoPhoton k i j : ℝ):ℂ) := by
  simp only [photonV,dotC_cv,twoPhoton,ofReal_mul,ofReal_sub]
  rfl

theorem kinetic_real (P : Params) (D : Ct) (f : Fields) (k : Vec) :
    kinetic P D f (cv k) = (-I) • twoSpin (P.e^2 * D.d₂ f 0 : ℝ)
      (P.e^2 * D.dm f 0 * (flavors P).mass f : ℝ) k := by
  rw [kinetic,slashC_cv,twoSpin]

def atWire (x : Loops (t+1)) (r : Row t) := realize (Fin.tail x) r

def atSpin (B : Env t G d s) (w : Word t G) (x : Loops (t+1)) : Slot w.length s → Vec :=
  Sum.elim (fun i => x 0 + atWire x (w.get i).offset) (fun j => atWire x (B.second j))

theorem realize_cons (x : Loops (t+1)) (k : ℤ) (r : Row t) :
    realize x (Fin.cons k r) = k • x 0 + atWire x r := by
  change (∑ i, (Fin.cons k r : Row (t+1)) i • x i) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl

theorem spin_read (B : Env t G d s) (w : Word t G) (x : Loops (t+1)) (i : Slot w.length s) :
    realize x (routed B w i) = atSpin B w x i := by
  cases i <;> simp [routed,atSpin,realize_cons]

theorem light_read (B : Env t G d s) (r : Fin G → Bool) (x : Loops (t+1)) (j : Fin G) :
    realize x (routedLight B r j) = sense (r j) (atWire x (B.wire j)) := by
  rw [routedLight,realize_cons,zero_smul,zero_add]
  cases r j
  · rfl
  · exact map_neg _ _

end
end QED.PowerCounting.Polarization
end
