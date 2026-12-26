/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The host at one sampled mass and its contribution to the full vertex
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
open QED.ChainPilot.Mixed (basis Ends)
open QED.OrderNine.Campaign
variable {r : ℕ} {p' p : Vec} {S : Outer r}

def ratio (P : Params) (p' p : Vec) (S : Outer 2) (T : ℝ) (x : E S.s) :=
  pole (scale P (momentum P p' p S x)) T

def density (P : Params) (D : Ct) (p' p : Vec) (t : Ends)
    (S : Outer 2) (T : ℝ) (x : E S.s) :=
  body P D p' p t S (plain P) x * ratio P p' p S T x

def lineValue (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (S : Outer 2) (T : ℝ) :=
  zeta^S.s * ∫ x, density P D p' p t S T x

def sampled (P : Params) (D : Ct) (p' p : Vec) (T : ℝ) : Vertex :=
  fun μ => Matrix.of fun i j => (1/I) * ∑ k, lineValue P D p' p (i,j,μ) (shapesIIc k) T

theorem ratio_value (P : Params) (p' p : Vec) (i : Fin 17) (T : ℝ)
    {j : Fin (shapesIIc i).s} (h : (shapesIIc i).feed 0 = basis (.inl j)) :
    ratio P p' p (shapesIIc i) T =
      fun x => pole (scale P (turn (-delta P) (x j))) T := by
  funext x
  rw [ratio,momentum,feed_eq P p' p x 0 h]

theorem ratio_le (hp : Regulated P) {T : ℝ} (ht : admits P T)
    (p' p : Vec) (i : Fin 17) (x : E (shapesIIc i).s) : ‖ratio P p' p (shapesIIc i) T x‖ ≤ 7 := by
  obtain ⟨j,hj⟩ := common i
  rw [ratio_value P p' p i T (hj 0)]
  exact (no_pole (ht.pos hp) (clearance hp ht _)).2

theorem density_integrable (hp : Regulated P) (hd : QED.OrderNine.lower P D) (hb : band P p' p)
    (t : Ends) (i : Fin 17) {T : ℝ} (ht : admits P T) :
    Integrable (density P D p' p t (shapesIIc i) T) := by
  have hi := plain_int hp hd hb t i
  have hm : Measurable (ratio P p' p (shapesIIc i) T) :=
    (scale_cont P p' p i).measurable.div ((scale_cont P p' p i).measurable.add measurable_const)
  refine (hi.norm.mul_const 7).mono'
    (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [density,norm_mul]
  exact mul_le_mul_of_nonneg_left (ratio_le hp ht p' p i x) (norm_nonneg _)
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
