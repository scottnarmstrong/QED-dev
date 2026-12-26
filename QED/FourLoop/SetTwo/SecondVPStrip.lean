/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPShift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A local strip of external momenta valid for all seven internal loops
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

structure Range (P : Params) (ε : Y → ℝ) (k : Y → Mom) : Prop where
  hp : Regulated P
  he : ∀ j, 0 ≤ ε j
  plane : ∃ (z : Y → ℂ) (u : Space) (V : ℝ), 0 ≤ V ∧
    (∀ j, z j ∈ strip (threshold P)) ∧ (∀ j, ‖z j‖ ≤ V) ∧
    (∀ j, k j = mk (z j) u)

variable (h : Range P ε k)

theorem strip_neg {z : ℂ} (hz : z ∈ strip m) : -z ∈ strip m := by
  change |transverse (-z)| < _
  rw [show transverse (-z) = -transverse z from by simp [transverse];ring,abs_neg]
  exact hz

theorem Range.neg (h : Range P ε k) : Range P ε (fun j => -k j) := by
  obtain ⟨z,u,V,hV,hz,hv,hk⟩ := h.plane
  exact ⟨h.hp,h.he,fun j => -z j,-u,V,hV,fun j => strip_neg (hz j),
    fun j => by rw [norm_neg];exact hv j,fun j => by rw [hk,mk_neg]⟩

theorem Range.shift (h : Range P ε k) (x : Y → Vec) :
    Bounds (threshold P) ε (asRadius x) (fun j => turn 0 (x j) + k j) := by
  obtain ⟨z,u,V,hV,hz,hv,hk⟩ := h.plane
  simp only [hk]
  exact Second.shifted (threshold_pos h.hp) h.he hz hv u x hV

theorem Range.sub (h : Range P ε k) (x : Y → Vec) :
    Bounds (threshold P) ε (asRadius x) (fun j => turn 0 (x j) - k j) := by
  simp only [sub_eq_add_neg]
  exact h.neg.shift x

theorem Range.plain (h : Range P ε k) (x : Y → Vec) :
    Bounds (threshold P) ε (asRadius x) (fun j => turn 0 (x j)) :=
  Second.origin (threshold_pos h.hp) h.he x

theorem turn_sub (x y : Vec) : turn 0 x - turn 0 y = turn 0 (x-y) := by
  have ht : Fin.tail (x-y) = Fin.tail x - Fin.tail y := rfl
  rw [turn,turn,turn,mk_sub,ht,Pi.sub_apply,ofReal_sub,mul_sub]
  simp
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
