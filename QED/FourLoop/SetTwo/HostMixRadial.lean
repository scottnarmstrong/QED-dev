/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostMixReference
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reading the regulated difference on a single real line
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
noncomputable section
variable {P : Params} {f g : ℂ → ℂ} {G : Reader} {C B x y z a b s t q : ℝ}
variable {F : ℝ → ℂ → ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {u w : Ω → ℝ}

open TraceLine.Frame

theorem apply_line (hp : Regulated P) (f : ℂ → ℂ) {Ω : Type}
    [MeasurableSpace Ω] {ν : Measure Ω} {M : (ℝ → ℝ) → Ω → ℝ} (h : Chart ν M) :
    read P ν M f = ∫ u, M (Frame.normalize P (radial P f)) u ∂ν :=
  integral_congr_ae (h.sites.mono fun _ hM => pair_congr hM (scale_line hp f))

theorem main_radial (hp : Physical P) (f : ℂ → ℂ) :
    Frame.main P f = openTerms (lo P) (hi P) (Frame.normalize P (radial P f)) := by
  have ha := sq_pos_of_pos (lo_pos hp.toRegulated)
  have hb := Frame.ordered hp
  simp only [Frame.main,openTerms,readL,readS,readC,
    apply_line hp.toRegulated f (chartL P ha hb _),
    apply_line hp.toRegulated f (chartS P ha hb _),
    apply_line hp.toRegulated f (chartC P ha hb _)]

theorem read_radial (hp : Physical P) (f : ℂ → ℂ) :
    Frame.formula P f = Frame.host P (radial P f) := by
  have hx : crossed P f = read P (Δ 4) (cross (lo P) (hi P)) f := rfl
  simp only [Frame.formula,Frame.host,main_radial hp f,remainder,hx,charge,mass,share,
    apply_line hp.toRegulated f (cross_chart _ _),apply_line hp.toRegulated f value_chart,
    apply_line hp.toRegulated f mass_chart]


theorem valid_fit (hp : Regulated P) (hf : Valid P f) : Resolvent.Fits P f := by
  have ht := Tube.Second.threshold_pos hp
  have ha := hf.1.holomorphic ht
  obtain ⟨C,hC,hb⟩ := hf.1.growth ht
  exact ⟨⟨C,hC,ha.continuousOn,fun z hz => by simpa only [pow_one] using hb z hz⟩,ha⟩

def residual (P : Params) := line P - radial P (reference P)

theorem residual_value (hp : Physical P) :
    full P - Insert.testValue P P = Frame.host P (residual P) := by
  obtain ⟨f,hf⟩ := exists_valid hp
  rw [Frame.fixed hp hf,← reference_value hp,← (Frame.closed hp).sub (valid_fit hp.toRegulated hf)
    (eligible_ref hp.toRegulated),read_radial hp]
  congr 1
  rw [residual,hf.line_eq hp.toRegulated]
  funext x
  simp only [radial,sub_re,Pi.sub_apply]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
end
