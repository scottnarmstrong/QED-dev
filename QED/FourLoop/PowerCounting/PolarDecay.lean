/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarAsymptote
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The primary gauge site forces decay at both ends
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
open scoped Matrix.Norms.Operator

variable {F : Filter ℝ}

theorem sum_zero {ι : Type} [Fintype ι] {f : ι → ℝ → ℂ}
    (h : ∀ i, Tendsto (f i) F (𝓝 0)) : Tendsto (fun z => ∑ i, f i z) F (𝓝 0) := by
  simpa using tendsto_finsetSum (a:=fun _ => (0:ℂ)) Finset.univ (fun i _ => h i)

variable (h : Infinity F) (hu : Uniform (flavors P) D 3)
include h hu

theorem primary_limit (w : Word t G) (r : Loops t) (v : Vec) (u : Paint s) (y : Gauge G) :
    Tendsto (fun z => primary P D w r (slide v z) u y) F
      (𝓝 (w.map (asymptote P D)).prod) := by
  induction w with
  | nil => exact tendsto_const_nhds
  | cons e w ih => exact (link_limit h hu r v u y e).mul ih

theorem trace_limit {w : Word t G} (ha : anchored w = true) (r : Loops t) (v : Vec)
    (u : Paint s) (y : Gauge G) :
    Tendsto (fun z => (primary P D w r (slide v z) u y).trace) F (𝓝 0) := by
  have hb : (w.map (asymptote P D)).prod = 0 := by
    cases w with
    | nil => cases ha
    | cons e w =>
      change e.port.isSome = true at ha
      rw [List.map_cons,List.prod_cons,asymptote,ite_eq_left ha,zero_mul]
  have hl := primary_limit h hu w r v u y
  rw [hb] at hl
  have ht := (tr.continuous.tendsto _).comp hl
  rw [map_zero] at ht
  exact ht

variable (B : Env t G d s) (x : Loops (t+1))

theorem total_limit {w : Word t G} (ha : anchored w = true) :
    Tendsto (fun a => total P D B w (shift x a)) F (𝓝 0) := by
  simp only [total,shift_head,shift_tail]
  apply sum_zero
  intro u
  have hh : Tendsto (fun z => ∑ y : Lor G,
      fixed P D B (Fin.tail x) u y.1 *
        (primary P D w (Fin.tail x) (slide (x 0) z) u y.1).trace) F (𝓝 0) := by
    refine sum_zero fun y => ?_
    simpa only [mul_zero] using (trace_limit h hu ha (Fin.tail x) (x 0) u y.1).const_mul
      (fixed P D B (Fin.tail x) u y.1)
  simpa only [mul_zero] using hh.const_mul (coefficient P u)

theorem group_limit {U : Words t G} (ha : U.all anchored = true) :
    Tendsto (fun a => groupValue P D B U (shift x a)) F (𝓝 0) := by
  induction U with
  | nil => exact tendsto_const_nhds
  | cons w U ih =>
    rw [List.all_cons,Bool.and_eq_true] at ha
    simp only [cons_group]
    simpa only [add_zero] using (total_limit h hu B x ha.1).add (ih ha.2)

theorem primitive_limit {A : Words t G} {L : List (Words t G)} (hs : Schedule A L) :
    Tendsto (fun a => primitive P D B L (shift x a)) F (𝓝 0) := by
  induction hs with
  | done => exact tendsto_const_nhds
  | step U _ ha _ ih =>
    simp only [primitive]
    simpa only [mul_zero,add_zero] using
      (group_limit h hu B x ha).add (ih.const_mul (-coupling P D))

end
end QED.PowerCounting.Polarization
end
