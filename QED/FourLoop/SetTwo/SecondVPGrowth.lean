/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPRoutes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Absolute integrability on each fixed energy strip with an envelope uniform in the prescription
-/

@[expose] public section
open QED.WickModel MeasureTheory Filter Topology Complex
open QED.ChainProof.RepsIntBB QED.Dirac QED.OrderNine
open QED.ChainPilot.Mixed QED.TwoLoop QED.TwoLoop.Bridge
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Marked.Coil.Tube.Second
noncomputable section
open QED.ChainPilot.Energy (Mom)
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {P : Params} {D : Ct} {m M : ℝ}
variable {Y : Type} {S R : Radius Y} {q : Y → Mom} {ε : Y → ℝ}
open QED.PowerCounting (Vec Space pack zeta)
open QED.ChainProof.RepsIntBB (mk)
variable {V : ℝ} {x : Y → Vec}
variable {z : Y → ℂ} {u : Space} {k : Y → Mom}
variable {d : ℕ} {w : Y → E d}

def Resolved (w : Y → E d) (f : Y → ℂ) :=
  ∃ M : E d → ℝ, Integrable M ∧ ∀ j, ‖f j‖ ≤ M (w j)

theorem Resolved.mul {f : Y → ℂ} (h : Resolved w f) (c : ℂ) :
    Resolved w (fun j => c * f j) := by
  obtain ⟨M,hM,hm⟩ := h
  exact ⟨_,hM.const_mul ‖c‖,fun j => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (hm j) (norm_nonneg _))⟩

theorem dim : Module.finrank ℝ Vec < 5 := by simp [QED.PowerCounting.Vec]

theorem single (h : Range P ε k) (w : Y → E 1) (a : Duo) (c : Extra) (s : Bool) :
    Resolved w (fun j => oneC {P with ε:=ε j} a c s (k j) (zero 1 (w j))) := by
  let R := asRadius (fun j => w j 0)
  have ht := two (R:=R) h.hp (before h w s) (h.plain fun j => w j 0)
    (fun j => le_rfl) (fun j => le_rfl) a c
  have hu : ∀ j, 1 ≤ ‖R.val j^4 * (R.val j * R.val j)‖ * either 0 (w j 0) := by
    intro j
    simpa only [norm_mul,norm_pow,Radius.norm,R,asRadius,floor2,add_zero,min_self] using
      cover_two (0:Vec) (w j 0)
  obtain ⟨C,hC,hf⟩ := dominate ht (fun j => either_pos ..) hu
  obtain ⟨_,_,hi⟩ := either_profile dim id
  exact ⟨_,(hi 0).1.const_mul C,hf⟩

theorem double (h : Range P ε k) (w : Y → E 2) (T : Diagram) (a : Duo) :
    Resolved w (fun j => T.doubleC {P with ε:=ε j} a (k j) (zero 2 (w j))) := by
  let R : Radius Y := ⟨fun j => Diagram.low 0 (w j), fun _ => Diagram.low_one ..⟩
  let S : Id → Radius Y := fun i => asRadius (fun j => T.points 0 (w j) i)
  have ht := four (S:=S) (R:=R) (x:=fun j => T.points (k j) (zero 2 (w j))) h.hp
    (electron h w T) (light h w T)
    (fun i j => T.low_le 0 (w j) i) (T.labels a)
  obtain ⟨C,_,hf⟩ := dominate ht
    (fun j => sepWeight_pos (-(0:Vec)) 0 (T.shift 0) (w j 0,w j 1)) (fun j => by
      simp only [scale4,norm_mul,norm_pow,Radius.norm]
      exact T.cover 0 (w j))
  obtain ⟨_,_,hi⟩ := T.control_profile dim
  exact ⟨_,(hi 0).1.const_mul C,hf⟩
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
