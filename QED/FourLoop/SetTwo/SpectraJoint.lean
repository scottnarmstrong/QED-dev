/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraPlain
public import QED.FourLoop.SetTwo.SpectraBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Absolute joint integral over the host loops and the two folded spectral variables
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

theorem scale_cont (P : Params) (p' p : Vec) (i : Fin 17) :
    Continuous (fun x => scale P (momentum P p' p (shapesIIc i) x)) := by
  obtain ⟨j,hj⟩ := common i
  have he := feed_eq (S:=shapesIIc i) P p' p
  simp only [momentum,fun x => he x 0 (hj 0),scale]
  exact (differentiable_dotC.continuous.comp ((Tube.turn_cont _).comp (continuous_apply j))).div_const _

theorem location (hp : Physical P) (hd : QED.OrderNine.lower P D) (p' p : Vec) (i : Fin 17)
    (x : E (shapesIIc i).s) : scale P (momentum P p' p (shapesIIc i) x) ∈ region := by
  obtain ⟨j,hj⟩ := common i
  rw [momentum,feed_eq P p' p x 0 (hj 0)]
  exact (routed hp hd (0,0) _).2

theorem joint (hp : Physical P) (hd : QED.OrderNine.lower P D)
    (hb : band P p' p) (t : Ends) (i : Fin 17) :
    Integrable (Function.uncurry (integrand P D p' p t (shapesIIc i))) (volume.prod square) := by
  let q := fun x => scale P (momentum P p' p (shapesIIc i) x)
  have hv := hp.toRegulated
  have hi := plain_int hv hd hb t i
  have hg : Measurable (fun v : E (shapesIIc i).s × (ℝ × ℝ) =>
      QFT.Fold.Extension.sample (profileAt P) (q v.1) v.2) := by
    have hq : Measurable q := (scale_cont P p' p i).measurable
    have hw := weight_meas (suitable hv)
    unfold QFT.Fold.Extension.sample QFT.Fold.Extension.response frac
    fun_prop
  refine (hi.norm.mul_prod ((adjusted_int hv).abs.const_mul 5)).mono'
    (hi.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae QFT.Corner.both] with v h
  rw [Function.uncurry_apply_pair,integrand,norm_mul]
  exact mul_le_mul_of_nonneg_left (dominates P (location hp hd p' p i v.1) h.1) (norm_nonneg _)
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
