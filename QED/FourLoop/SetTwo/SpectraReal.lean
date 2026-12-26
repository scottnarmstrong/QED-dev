/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two oriented counterterms implement subtraction at zero momentum
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}

open Tube (oneLoop)

def alpha (P : Params) : ℂ := (P.e^2/(4*Real.pi^2):ℝ)
def scalar (P : Params) (k : CVec) := QFT.Fold.Extension.one (profileAt P) (scale P k)
def vp (P : Params) : Link := fun k a => I * alpha P * scalar P k * tensor k a

theorem dot_neg (k : CVec) : dotC (-k) (-k) = dotC k k := by
  simp [dotC]

theorem tensor_neg (k : CVec) (a : Duo) : tensor (-k) a = tensor k a := by
  simp [tensor,dot_neg]

theorem vp_neg (P : Params) (k : CVec) (a : Duo) : vp P (-k) a = vp P k a := by
  rw [vp,vp,tensor_neg,scalar,scalar,scale,dot_neg]
  rfl

theorem local_term (P : Params) (D : Ct) (k : CVec) (a : Duo) :
    localCT P D 0 (-k) a =
      -(I/2) * ((P.e^2*D.d₃ 0:ℝ):ℂ) * tensor k a := by
  rw [← tensor_neg]
  exact (mul_assoc _ _ _).symm

theorem subtracted (P : Params) (D : Ct) (z : ℂ) (y : Space) (a : Duo) :
    low (oneLoop P D) (-(mk z y)) a =
      totalAt P 0 y a z - I * ((P.e^2*D.d₃ 0:ℝ):ℂ) * tensor (mk z y) a := by
  rw [low,Fin.sum_univ_three]
  change oneLoop P D .bubble _ a + localCT P D 0 _ a + localCT P D 0 _ a = _
  rw [Tube.one_eq,local_term]
  ring

theorem real_value (hp : Physical P) (hd : QED.OrderNine.lower P D)
    (hb : |b| < P.m/2) (hs : 0 ≤ QED.Minkowski.dot (pack b y) (pack b y)) (a : Duo) :
    low (oneLoop P D) (-(mk b y)) a = vp P (mk b y) a := by
  have he :
      -((P.e^2*D.d₃ 0:ℝ):ℂ) +
        (vacuumPolarizationLoop P (QED.Minkowski.dot (pack b y) (pack b y)):ℂ) =
      alpha P * (KS.bubble P P (QED.Minkowski.dot (pack b y) (pack b y)):ℂ) := by
    have h := hp.one_eq hd hs
    rw [KS.onePol,ofReal_mul] at h
    exact h
  have hq : scale P (mk b y) = (↑(QED.Minkowski.dot (pack b y) (pack b y)/P.m^2):ℂ) := by
    rw [scale,← cv_cons,dotC_cv,ofReal_div,ofReal_pow]
    rfl
  rw [subtracted,Tube.original hp.toRegulated y a hb,vp,scalar,hq,one_real,scaled hp hd hs,
    mul_assoc I (alpha P),← he]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
