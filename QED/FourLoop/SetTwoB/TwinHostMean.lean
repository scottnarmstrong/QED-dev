/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostWords
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two orders give a single integral against the paired metric numerator
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip)
variable {B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open scoped Classical
open Drive
variable {n r s L : ℕ} {C : Plate n r s} {A : Factor (s+1)}
variable {f g : ℂ → ℂ}

open QED.ChainPilot.KS (Physical)
open Photon.Distinct (id₀ id₁)
variable {b : ℝ}

def joint (P : Params) (b T : ℝ) (p' p : Vec) (x : E 2) (μ : Id) :=
  let w := mainLine P 2 x
  (constant P * scalar P b T x true) • pair P.m p' p (w 0) (w 1) μ

def sampleAt (P : Params) (b T : ℝ) (D : Ct) (p' p : Vec) (t : Ends) (d : Bool)
    (x : E 2) :=
  ∑ i, test (bare (slot d i)) P D p' p t (adjust P b T) x

theorem pointwise (hp : Physical P) (hb : Single.Resolvent.floorMass P ≤ b^2)
    (D : Ct) (p' p : Vec) (t : Ends) (T : ℝ) (x : E 2) :
    joint P b T p' p x t.2.2 t.1 t.2.1 =
    (1/I) * (zeta^2 * (sampleAt P b T D p' p t true x +
      sampleAt P b T D p' p t false (perm x))) := by
  simp only [joint,constant,Matrix.smul_apply,smul_eq_mul,Axial.pair,series_pair,Matrix.add_apply,
    sampleAt,words hp hb,scalar,idx,Bool.not_true,Bool.not_false,(perm_at P x).1,(perm_at P x).2]
  ring

theorem joint_mean (hp : Physical P) (hb : Single.Resolvent.floorMass P ≤ b^2)
    (ht : Single.Resolvent.floorMass P ≤ P.m^2*T)
    (D : Ct) (hh : band P p' p) (μ : Id) :
    Gives (fun x => joint P b T p' p x μ) (total P D (adjust P b T) p' p μ) := by
  intro a c
  let t : Ends := (a,c,μ)
  let J i := ∫ x, test (bare i) P D p' p t (adjust P b T) x
  have h (i : Fin 12) : Average (test (bare i) P D p' p t (adjust P b T)) (J i) := by
    obtain ⟨_,hy⟩ := (adjusted hp hb ht D).1.1
    exact ⟨node hp.toRegulated (Drive.raw _) D t hh hy,rfl⟩
  have ha (d : Bool) : Average (sampleAt P b T D p' p t d) (∑ i, J (slot d i)) :=
    Average.sum (r:=fun i => test (bare (slot d i)) P D p' p t (adjust P b T))
      (fun i => h (slot d i))
  have hc : Average (fun x => sampleAt P b T D p' p t false (perm x)) (∑ i, J (slot false i)) :=
    ⟨perm_measure.integrable_comp_of_integrable (ha false).1,
      (perm_measure.integral_comp' _).trans (ha false).2⟩
  have hw := (((ha true).add hc).left (zeta^2)).left (1/I)
  rw [← regroup] at hw
  simp only [total,Matrix.of_apply,value,← Finset.mul_sum]
  exact hw.eq (pointwise hp hb D p' p t T)
end
end QED.ChainPilot.Twin.Ward.Host
end
