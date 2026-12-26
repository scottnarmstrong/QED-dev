/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPEta
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Convergence of all polarized entries and their sum with fixed cutoffs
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

theorem ca_one (h : SafeAt P e k') (w : E 1)
    (a : Duo) (c : Extra) (s : Bool) :
    ContinuousAt (fun η => oneC {P with ε:=η} a c s k' (zero _ w)) e := by
  unfold oneC
  apply ca_two
  · cases s
    · have hx := (h.sub (w 0)).safe h.hp
      rw [sub_eq_add_neg] at hx
      exact hx
    exact (h.plus (w 0)).safe h.hp
  exact (h.plain (w 0)).safe h.hp

theorem ca_entry (h : SafeAt P e k') (D : Ct) (a : Duo) (A : Piece) (w : E A.d) :
    ContinuousAt (fun η => entry P D A a η k' w) e := by
  have dbl (T : Diagram) (v : E 2) :
      ContinuousAt (fun η => T.doubleC {P with ε:=η} a k' (zero _ v)) e :=
    ca_four (h.light T v) (fun i => (h.points T v i).safe h.hp) _
  apply ContinuousAt.mul continuousAt_const
  cases A with
  | tree g j => exact continuousAt_const
  | bubble | G0 | G1 => exact continuousAt_const.mul (ca_one h w a.swap none false)
  | F0 => exact continuousAt_const.mul (ca_one h w a.swap (kineticC P D) false)
  | F1 => exact continuousAt_const.mul (ca_one h w a (kineticC P D) true)
  | VA => exact continuousAt_const.mul (dbl .a w)
  | VB => exact continuousAt_const.mul (dbl .b w)
  | VC => exact continuousAt_const.mul (dbl .c w)

variable {z : ℂ}

theorem zero_limit (hp : Regulated P) (D : Ct) (A : Piece) (a : Duo)
    (hz : z ∈ strip (threshold P)) (u : Space) :
    Tendsto (fun e => value P D e A (mk z u) a) (𝓝[>] 0) (𝓝 (value P D 0 A (mk z u) a)) := by
  obtain ⟨B,hB,hb⟩ := common hp D A a u (norm_nonneg z)
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB ?_)
  · filter_upwards [self_mem_nhdsWithin] with η (h : 0 < η)
    exact (sections (safe_at hp h.le hz u) D A a).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η (h : 0 < η)
    exact ae_of_all _ (hb _ h.le z hz le_rfl)
  exact ae_of_all _ fun w => (ca_entry (safe_at hp le_rfl hz u) D a A w).tendsto.mono_left
    nhdsWithin_le_nhds

theorem zero_second (hp : Regulated P) (D : Ct) (a : Duo)
    (hz : z ∈ strip (threshold P)) (u : Space) :
    Tendsto (fun e => second P D e (mk z u) a) (𝓝[>] 0) (𝓝 (second P D 0 (mk z u) a)) :=
  tendsto_finsetSum Finset.univ fun i _ => zero_limit hp D (Mixed.second i) a hz u

theorem analytic_second (hp : Regulated P) (D : Ct) (a : Duo) (he : 0 ≤ e) (u : Space) :
    AnalyticOnNhd ℂ (fun z => second P D e (mk z u) a) (strip (threshold P)) := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) (open_strip _)
  unfold second Panel.high
  exact (DifferentiableAt.fun_sum fun i _ =>
    (analytic hp D (Mixed.second i) a he u z hz).differentiableAt).differentiableWithinAt
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
