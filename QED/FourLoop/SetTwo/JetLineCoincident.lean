/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineMass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Remove both exceptional masses by a one-sided approximation
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Metric Set QED.WickModel
open scoped Real
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.TwoLoop.UnitVPLink (photonD)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
noncomputable section
open Resolvent (Fits Rule)
variable {P : Params} {f g : ℂ → ℂ} {z : ℂ} {r B C K a b s t x y : ℝ}
variable {R S : ℝ → ℝ} {ι : Type} {l : Filter ι}

open Tube.Second (threshold threshold_pos)

open QED.ChainProof.SetCRegDisp (vpPhotonT)
variable {J : (ℝ → ℝ) → ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {M : (ℝ → ℝ) → Ω → ℝ}

theorem remove (hp : Regulated P) {T : ℝ} (ht : admits P T)
    {G : Reader} (hg : Resolvent.Rule P G) {F : ℝ → ℝ}
    (hf : ContinuousAt F T) (he : ∀ t, 0 < t → lo P ^ 2 ≠ t → hi P ^ 2 ≠ t →
      G (Single.signal P t) = F t) :
    G (Single.signal P T) = F T := by
  let u (i : ℕ) := T+1/((i:ℝ)+1)
  have hu (i : ℕ) : T < u i := lt_add_of_pos_right _ (by positivity)
  have hl : Tendsto u atTop (𝓝 T) := by
    simpa [u] using (tendsto_const_nhds (x := T)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hn (t : ℝ) : ∀ᶠ i in atTop, t ≠ u i := by
    by_cases h : t = T
    · exact .of_forall fun i => h ▸ (hu i).ne
    filter_upwards [hl.eventually (eventually_ne_nhds (Ne.symm h))] with i hi
    exact hi.symm
  refine tendsto_nhds_unique (continuous_mass hp ht hg (fun i => (hu i).le) hl)
    ((hf.tendsto.comp hl).congr' ?_)
  filter_upwards [hn (lo P ^ 2),hn (hi P ^ 2)] with i ha hb
  exact (he _ ((positive hp ht).trans (hu i)) ha hb).symm

variable {F G : Reader}

theorem sum (hf : Resolvent.Rule P F) (hg : Resolvent.Rule P G) :
    Resolvent.Rule P fun f => F f + G f := by
  constructor
  · intro f g ha hb
    rw [hf.plus ha hb,hg.plus ha hb]
    ring
  · intro f ha c
    rw [hf.real ha c,hg.real ha c,mul_add]
  · intro Y f B h ha hb
    exact (hf.closed h ha hb).add (hg.closed h ha hb)

theorem times (hf : Resolvent.Rule P F) (a : ℝ) :
    Resolvent.Rule P fun f => a * F f := by
  constructor
  · intro f g ha hb
    rw [hf.plus ha hb,mul_add]
  · intro f ha c
    rw [hf.real ha c,mul_left_comm]
  · intro Y f B h ha hb
    exact (hf.closed h ha hb).const_mul a
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
