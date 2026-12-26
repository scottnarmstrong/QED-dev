/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UnitySplit
public import QED.ChainProof.SetCMainBSplit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The same spectral line multiplies both terms in the three-loop convention
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.ChainProof.SetCLink QED.ChainProof.SetCUnitM QED.ChainProof.SetCMain
open QED.ChainProof.SetCMainB QED.ChainProof.SetCUnit
open QED.TwoLoop.Enumeration QED.TwoLoop.LimitCovariance
open QED.Integration.TwoLoop (lineDenom lineMomentum castLoopMatrix class5LoopMatrix pvLines)
open QED.ChainPilot.Mixed (realize)
variable {i : Fin 12} {T : ℝ}

def half (P : Params) (T : ℝ) := Drive.mass P T / 2

def values (P : Params) (T : ℝ) :=
  unitMMasses P.m P.mγ P.Λ P.mγ P.Λ (repBExtra (half P T) P.mγ P.Λ)

def g (i : Fin 12) (P : Params) (p p' : Vec) (t : Ends) (T ε : ℝ) :=
  unitMIntegrand (repBClass i) P (repBSlot i) (repBKappa (1/2)) (values P T) ε p p' 2
    t.2.2 t.1 t.2.1

def k (i : Fin 12) (P : Params) (p p' : Vec) (t : Ends) (T ε : ℝ) :=
  kkH i P p p' (half P T) t.2.2 t.1 t.2.1 ε (1/2)

def cG (P : Params) := -vpCst P * wD P 1 / 4
def cK (P : Params) := -vpCst P * wKD P 1 / 4

theorem half_mem : (1/2:ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num

theorem cst (P : Params) : vpCst P = 2 * Photon.alpha P := by
  rw [vpCst,Photon.alpha]
  push_cast
  ring

variable (i : Fin 12) (P : Params) (p p' : Vec) (x : E 2) (t : Ends) (T ε : ℝ)

def radial (x : E 2) :=
  elemSq (repBClass i) (repBSlot i) p p' x * kkSpec i p p' (half P T) ε (1/2) x

theorem radial_eq :
    radial i P p p' T ε (move i x) = 4 * Drive.spectral P T 4 ε (cv (x (bare i).j)) := by
  rw [radial,square,kkSpec,elem]
  have he (v : Vec) :
      (vacuumPolarizationFeynmanMass (half P T) (QED.Minkowski.dot (-v) (-v)) (1/2):ℂ) -
        (ε:ℂ)*I = denC (Drive.mass P T) (4*ε) (cv v) / 4 := by
    rw [vacuumPolarizationFeynmanMass,half,denC,dotC_cv]
    simp only [QED.Minkowski.dot,Pi.neg_apply,mul_neg,neg_mul,neg_neg]
    push_cast
    ring
  rw [he,inv_div,Drive.spectral,div_eq_mul_inv]
  ring

theorem g_def : g i P p p' t T ε x = baseG i P p p' t ε x * radial i P p p' T ε x := by
  rw [g,values,unitMIntegrand_repB_succ half_mem (n:=1),mul_assoc]
  rfl

theorem k_def : k i P p p' t T ε x = baseK i P p p' t ε x * radial i P p p' T ε x := by
  rw [k,kkH,mul_assoc]
  rfl

theorem dressed_eq (D : Ct) (he : 0 < ε) :
    Drive.dressed (bare i) P D t T 4 p' p ε (cv ∘ x) =
      cG P * g i P p p' t T ε (move i x) + cK P * k i P p p' t T ε (move i x) := by
  rw [Drive.dressed,Unity.split _ _ _ _ _ _ _ _ he,g_def,k_def,radial_eq,cG,cK,cst,
    Function.comp_apply]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
end
