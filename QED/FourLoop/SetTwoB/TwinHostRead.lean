/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostPassage
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Metric vertex readings in the normalization of the fourth coefficient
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

open QED.ChainProof.SetCLink QED.ChainProof.SetCUnitM QED.ChainProof.SetCMain
open QED.ChainProof.SetCUnit
open QED.TwoLoop.Enumeration QED.TwoLoop.LimitCovariance
open Unity (twin baseG baseG_eq move numG pairG pairS sq denVal radial_eq cG)
variable {v : CVec}

open QED.OrderNine.Campaign
open QED.ChainPilot.KS (Physical)
open Single (signal signal_acts Functional)

def reading (P : Params) (D : Ct) (f : ℂ → ℂ) := Soft.reading P (response P D f)

theorem functional (hp : Regulated P) (D : Ct) : Functional P (reading P D) := by
  constructor
  · intro f g hf hg
    rw [reading,response_add hp D hf hg,Link.read_add]
    rfl
  · intro f hf c
    have re_mul (z : ℂ) : ((c:ℂ)*z).re = c*z.re := by simp [Complex.mul_re]
    simp only [reading,response_scale hp D hf,Soft.reading,mul_div_assoc,re_mul]
    ring
  · intro Y f B h
    have hc : Continuous (Soft.reading P) := by unfold Soft.reading; fun_prop
    exact hc.continuousAt.tendsto.comp (stable h hp D)

def per (i : Fin 12) (P : Params) (D : Ct) (T : ℝ) : Unity.VFn :=
  fun p' p μ => Matrix.of fun a b => value (bare i) P D p' p (a,b,μ) (signal P T)

theorem one (hp : Regulated P) (ht : Photon.admits P T) (D : Ct) (i : Fin 12) :
    PiecePauli P.m (per i P D T)
      (Photon.alpha P * (Unity.divisor P * uBDT P i P.mγ P.Λ T)) := by
  have h : Unity.divisor P * uBDT P i P.mγ P.Λ T =
      cG P * (4 * kerT (repBClass i) P (repBSlot i) P.mγ P.Λ T) := by
    change Unity.divisor P * (-(vpCst P * wD P 1 / Unity.divisor P) *
      kerT (repBClass i) P (repBSlot i) P.mγ P.Λ T) = _
    have hd := Unity.divisor_ne hp
    unfold cG
    field_simp
  rw [h]
  refine Unity.congr_near (((Unity.pauliG hp ht i).smul (cG P)).smul (Photon.alpha P)) ?_
  filter_upwards [Unity.nearby hp] with u hu
  funext μ
  ext a b
  simp only [Matrix.smul_apply,smul_eq_mul]
  exact (sample hp hu.2 hu.1 ht i D (a,b,μ)).symm

theorem all (hp : Regulated P) (D : Ct)
    (ht : 4*Tube.Second.threshold P^2 ≤ P.m^2*T) :
    response P D (signal P T) = Photon.alpha P * (Unity.divisor P *
      (1/I * ∑ i, uBDT P i P.mγ P.Λ T)) := by
  refine tendsto_nhds_unique (limit hp D (signal_acts hp ht)) ?_
  have h := (PiecePauli.sum (one hp (Single.admits ht) D)).smul (1/I)
  simp only [← Finset.mul_sum] at h
  rw [mul_left_comm (Unity.divisor P),mul_left_comm (Photon.alpha P) (1/I)]
  refine Unity.congr_near h (.of_forall fun _ => ?_)
  funext μ
  ext a b
  simp only [total,per,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
theorem single (hp : Regulated P) (D : Ct)
    (ht : 4*Tube.Second.threshold P^2 ≤ P.m^2*T) :
    reading P D (signal P T) = Cubic.main P P.mγ P.Λ T := by
  have h : ∀ y : ℂ, Photon.alpha P * (Unity.divisor P * y) / Unity.divisor P =
      Photon.alpha P * y := by
    intro y
    have := Unity.divisor_ne hp
    field_simp
  rw [reading,all hp D ht,Soft.reading,h,Photon.alpha,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,
    sub_zero]
  simp only [Cubic.main,Cubic.Sample.single,kerNorm,← Finset.mul_sum,← Complex.re_sum]
  have := hp.he
  field_simp
  ring

end
end QED.ChainPilot.Twin.Ward.Host
end
