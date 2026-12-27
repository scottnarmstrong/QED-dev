/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHeightReady
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Splitting the ordinary spectator in the six bare metric tests
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Height
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainPilot.Centered (val massVal)
variable {U A B X : ℝ}

open QED.ChainPilot.Marked.Coil.Panel.Ports
open Single (Envelope Varies)
open Ward.Host.Probe (contract right bend)
variable {S V : ℝ → ℝ} {K c : ℝ}

open Ward Ward.Host
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.KS (Physical)
open QED.OrderNine (Regulated)
open SpectralLift (restore)

open Share
open SpectralLift.Damped
open Frame

def intervalSum (F : ℝ → ℝ → ℝ) (a b t : ℝ) : Prop := F a t - F a b = F b t

theorem sum_integrals {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℝ → ℝ → Ω → ℝ} (hb : Integrable (F a b) μ) (ht : Integrable (F a t) μ)
    (h : ∀ w, F a t w - F a b w = F b t w) :
    intervalSum (fun x y => ∫ w, F x y w ∂μ) a b t := by
  unfold intervalSum
  rw [← integral_sub ht hb]
  exact integral_congr_ae (ae_of_all _ h)

theorem bare_split (P : Params) (hr : Curve C R) (ha : 0 < a) (hb : a ≤ b) (ht : a ≤ t) :
    intervalSum (fun u v => bareValue u v R) a b t := by
  have hx := sq_pos_of_pos ha
  have hy := pow_le_pow_left₀ ha.le hb 2
  have hz := pow_le_pow_left₀ ha.le ht 2
  have hl (o : Bool) : intervalSum (fun u v =>
        ∫ y, onSimplex (ladder o (u^2) (v^2)) R y ∂Δ 3) a b t :=
      sum_integrals (F:=fun u v => onSimplex (ladder o (u^2) (v^2)) R)
        ((chartL P hx hy o).integrate hr) ((chartL P hx hz o).integrate hr)
        (fun _ => by simp only [onSimplex,ladder,sub_sub_sub_cancel_left])
  have hs (o : Bool) : intervalSum (fun u v =>
        ∫ y, onSimplex (self o (u^2) (v^2)) R y ∂Δ 3) a b t :=
      sum_integrals (F:=fun u v => onSimplex (self o (u^2) (v^2)) R)
        ((chartS P hx hy o).integrate hr) ((chartS P hx hz o).integrate hr)
        (fun _ => by simp only [onSimplex,self,sub_sub_sub_cancel_left])
  have hc (o : Bool) : intervalSum (fun u v =>
        ∫ y, onSimplex (corner o (u^2) (v^2)) R y ∂Δ 4) a b t :=
      sum_integrals (F:=fun u v => onSimplex (corner o (u^2) (v^2)) R)
        ((chartC P hx hy o).integrate hr) ((chartC P hx hz o).integrate hr)
        (fun _ => by simp only [onSimplex,corner,sub_sub_sub_cancel_left])
  have hk : intervalSum (fun u v => ∫ y, cross u v R y ∂Frame.Δ 4) a b t :=
    sum_integrals (F:=fun u v => cross u v R)
      ((cross_chart a b).integrate hr) ((cross_chart a t).integrate hr)
      (fun _ => by simp only [cross,sub_sub_sub_cancel_left])
  simp only [intervalSum,bareValue,Frame.openTerms] at *
  linarith only [hl true,hl false,hs true,hs false,hc true,hc false,hk]
end
end QED.ChainPilot.Twin.Height
end
