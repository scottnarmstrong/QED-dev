/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixDiff

/-!
# Analytic continuations of every local piece
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.TwoLoop.Bridge
open Energy (Mom arg rotate)
noncomputable section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


variable {Y : Type} {u s : ℝ}


structure Local (P : Params) (F : Clegs d) : Prop where
  diff : Diff F
  bound : Controlled P F

theorem Local.scale {F : Clegs d} (h : Local P F) (c : ℂ) :
    Local P (fun k q => c * F k q) := ⟨Diff.scale h.diff c,Controlled.scale h.bound c⟩

theorem Local.regular {F : Clegs d} (h : Local P F) :
    RegularLeg (realPart F) := by
  let X : Vec × (Fin d → Vec) → Mom × (Fin d → Mom) := fun x => (tilt 1 x.1,tilt 1 ∘ x.2)
  have cX : Continuous X :=
    ((tilt_cont _).comp continuous_fst).prodMk (continuous_pi fun i =>
      (tilt_cont _).comp ((continuous_apply i).comp continuous_snd))
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hq := (h.diff (one_mem_rotRect (le_refl 0)) x.1 x.2).continuousAt
  change ContinuousAt (Function.uncurry F) (X x) at hq
  have hd := hq.comp (cX.continuousAt (x:=x))
  have hv : tilt 1 = cv := funext tilt_one
  simpa only [X,hv,Function.comp_def,realPart,Function.uncurry] using hd

theorem local_one (hp : Energy.Regular P) (a : Duo) (c : Extra) (s : Bool) :
    Local P (oneC P a c s) :=
  ⟨one_diff hp.he a c s,one_control hp a c s⟩

theorem local_double (hp : Energy.Regular P) (a : Duo) (T : Diagram) :
    Local P (T.doubleC P a) :=
  ⟨double_diff hp.he T a,double_control hp T a⟩

theorem local_lift (h : PositiveData P D) (A : Piece) (a : Duo) :
    ∃ F : Clegs A.d, Local P F ∧ realLeg P D A a = realPart F := by
  cases A with
  | tree g j => exact ⟨_,⟨contact_diff P D g a,contact_control P D g a⟩,contact_real P D g j a⟩
  | bubble =>
    exact ⟨_,(local_one h.regular a.swap none false).scale (gaugeC P P.e),real_bubble P D a⟩
  | G0 => exact ⟨_,(local_one h.regular a.swap none false).scale (currentC P D),real_G0 h a⟩
  | G1 => exact ⟨_,(local_one h.regular a.swap none false).scale (currentC P D),real_G1 h a⟩
  | F0 =>
    exact ⟨_,(local_one h.regular a.swap (kineticC P D) false).scale (fermionC P),real_F0 h a⟩
  | F1 =>
    exact ⟨_,(local_one h.regular a (kineticC P D) true).scale (fermionC P),real_F1 h a⟩
  | VA => exact ⟨_,(local_double h.regular a .a).scale (exchangeC P),real_VA P D a⟩
  | VB => exact ⟨_,(local_double h.regular a .b).scale (exchangeC P),real_VB P D a⟩
  | VC => exact ⟨_,(local_double h.regular a .c).scale (exchangeC P),real_VC P D a⟩

end

end QED.ChainPilot.Mixed
end
