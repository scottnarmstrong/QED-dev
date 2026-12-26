/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPPropagator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Gain four inverse powers at the three regulator masses after the spin trace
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

/-- Only the two mass moments and the values of the trace at the
three actual masses enter. `Energy.Regular` carries an extra positive
prescription field. The auxiliary parameter record sets that unused
field to one. The trace itself still uses the specified family ε. -/
theorem trace_bound {f : Y → ℂ} {G : ℝ → Y → Mat} {H : Y → ℝ → ℂ}
    (hp : Regulated P) (hj : EvenJet R f G)
    (ht : ∀ y i, (G (P.mass i) y).trace = H y (P.mass i)) :
    Uniform (fun y => R.val y ^ 4 * (f y * pv P (H y))) := by
  have hr : Energy.Regular {P with ε:=1} := ⟨hp.hm,hp.h₁,hp.h₂,hp.ha,hp.hb,one_pos⟩
  have he : Uniform (fun y => R.val y ^ 4 * (f y * pv P (fun M => (G M y).trace))) :=
    hj.trace (P:={P with ε:=1}) hr
  refine he.congr fun y => ?_
  simp only [pv,ht]

def threshold (P : Params) := min P.m (min P.mγ P.Λ)

theorem threshold_pos (hp : Regulated P) : 0 < threshold P := lt_min hp.hm (lt_min hp.hγ hp.hΛ)
theorem below (hp : Regulated P) (i : Fin 3) : threshold P ≤ P.mass i :=
  (min_le_left _ _).trans (mass_min hp i)

theorem photon {L : Radius Y} (h : Bounds (threshold P) ε L q) (a b : Id) :
    Uniform (fun y => L.val y^4 * phC P.mγ P.Λ (ε y) (q y) a b) := by
  have hl : threshold P ≤ P.mγ := (min_le_right _ _).trans (min_le_left _ _)
  have hr : threshold P ≤ P.Λ := (min_le_right _ _).trans (min_le_right _ _)
  refine ((Uniform.const ((Minkowski.metric a b:ℂ) * ((P.Λ:ℂ)^2-(P.mγ:ℂ)^2))).mul
    ((h.inv _ hl).mul (h.inv _ hr))).congr (fun y => ?_)
  have h1 := h.nz _ hl y
  have h2 := h.nz _ hr y
  unfold phC
  field_simp
  unfold denC
  ring
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
