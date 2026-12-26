/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPSmooth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A locally uniform integral for a marked two-loop polarization on the energy strip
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
open QED.PowerCounting.Frame (Continues prescriptionAt axis_entire axis_inv)
open QED.ChainProof.SetALinkV
open QED.ChainProof.SetCLink
variable {k' l : Mom} {e : ℝ}

theorem sections (h : SafeAt P e k') (D : Ct) (A : Piece) (a : Duo) :
    Continuous (entry P D A a e k') := by
  have hz : Continuous (zero A.d) := continuous_pi fun i => (turn_cont 0).comp (continuous_apply i)
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hq := diff_leg (r:=fun _ : Fin A.d → Mom => k') (p:=zero A.d y)
    (differentiableAt_const _) h D a A (Q:=id) differentiableAt_id (w:=y) rfl
  exact continuousAt_const.mul (ContinuousAt.comp (f:=zero A.d) hq.continuousAt hz.continuousAt)

theorem common (hp : Regulated P) (D : Ct) (A : Piece) (a : Duo) (u : Space) (hV : 0 ≤ V) :
    ∃ M : E A.d → ℝ, Integrable M ∧ ∀ e ≥ 0, ∀ z ∈ strip (threshold P), ‖z‖ ≤ V →
      ∀ w, ‖entry P D A a e (mk z u) w‖ ≤ M w := by
  let I := {e : ℝ // 0 ≤ e}
  let J := {z : ℂ // z ∈ strip (threshold P) ∧ ‖z‖ ≤ V}
  let T := I × J × E A.d
  have hh : Range P (fun j : T => j.1.1) (fun j => mk j.2.1.1 u) :=
    ⟨hp,fun j => j.1.2,fun j => j.2.1.1,u,V,hV,fun j => j.2.1.2.1,fun j => j.2.1.2.2,fun _ => rfl⟩
  obtain ⟨M,hM,hm⟩ := major hh D a A (fun j => j.2.2)
  exact ⟨M,hM,fun e he z hz hv w => hm (⟨e,he⟩,⟨z,hz,hv⟩,w)⟩

theorem integrable (hp : Regulated P) (D : Ct) (A : Piece) (a : Duo)
    (he : 0 ≤ e) {z : ℂ} (hz : z ∈ strip (threshold P)) (u : Space) :
    Integrable (entry P D A a e (mk z u)) := by
  obtain ⟨M,hM,hm⟩ := common hp D A a u (norm_nonneg z)
  exact hM.mono' (sections (safe_at hp he hz u) D A a).aestronglyMeasurable
    (ae_of_all _ (hm e he z hz le_rfl))

def value (P : Params) (D : Ct) (e : ℝ) : Device := fun A k a =>
  zeta^A.d * ∫ w, entry P D A a e k w

theorem good (hp : Regulated P) (hd : OrderNine.lower P D) (A : Piece)
    {z : ℂ} (hz : z ∈ strip (threshold P)) (u : Space) :
    Good P D (value P D 0) A (mk z u) := by
  intro a
  rw [funext (identifies (safe_at hp le_rfl hz u) hd A a)]
  exact ⟨integrable hp D A a le_rfl hz u,rfl⟩
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
