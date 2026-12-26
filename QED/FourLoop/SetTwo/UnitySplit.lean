/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UnityTen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Separate the metric and longitudinal terms with their QED normalizations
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

variable {v : CVec}

theorem light_as (P : Params) (ε : ℝ) (a b : Id)
    (h : diff P ε v = Drive.jump P * twin P ε v) :
    light P ε v a b = pvEta P a b * twin P ε v := by
  rw [light,h,pvEta,eta,Drive.jump]
  push_cast
  ring

theorem singly_as (P : Params) (ε : ℝ) (a b : Id)
    (h : diff P ε v = Drive.jump P * twin P ε v) :
    singly P ε v a b =
      -2 * Photon.alpha P * (wD P 1 * pvEta P a b * dotC v v +
        wKD P 1 * (cov v a * cov v b)) * twin P ε v ^ 2 := by
  rw [singly,h,transverse,wD,wKD,pvEta,eta,Drive.jump]
  push_cast
  field_simp
  ring

variable (i : Fin 12) (P : Params) (p p' : Vec) (x : E 2) (t : Ends) (ε : ℝ)

def baseG (x : E 2) :=
  unitMIntegrand (repBClass i) P (repBSlot i) ![1,1] (dkMasses P) ε p p' 1 t.2.2 t.1 t.2.1 x

def baseK (x : E 2) :=
  dKUnitIntegrandD i 0 P (dkMasses P) ε p p' t.2.2 t.1 t.2.1 x

def sq (i : Fin 12) (x : E 2) := dotC (cv (x (bare i).j)) (cv (x (bare i).j))

theorem baseG_eq :
    baseG i P p p' t ε (move i x) =
      numG i P p p' x t * sq i x * denVal i P p p' x ε := by
  rw [baseG,unitMIntegrand,metric,square,ten,pow_one]
  rfl

theorem baseK_eq :
    baseK i P p p' t ε (move i x) = numK i P p p' x t * denVal i P p p' x ε := by
  rw [baseK,dKUnitIntegrandD,ten,longitudinal]

theorem split (D : Ct) (he : 0 < ε) :
    (bare i).first P D p' p t ε (cv ∘ x) =
      -2 * Photon.alpha P * (wD P 1 * baseG i P p p' t ε (move i x) +
        wKD P 1 * baseK i P p p' t ε (move i x)) := by
  have hm (j : Fin 2) : diff P ε (cv (x j)) = Drive.jump P * twin P ε (cv (x j)) :=
    by simpa only [twin] using Drive.resolvent (L:=2) j (Drive.safe_real P he x)
  rw [Plate.first,baseG_eq,baseK_eq]
  simp only [Unity.spin,Plate.spectators,Function.comp_apply,Fintype.prod_unique,
    show (default : Fin 1) = 0 from rfl,
    light_as P ε _ _ (hm _),singly_as P ε _ _ (hm _),
    numG,numK,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  change ClassLimit.twoLoopNorm * _ = _
  unfold pairG pairK pairS sq cost denVal
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
end
