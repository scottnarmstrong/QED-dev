/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineRule
public import QED.FourLoop.SetTwo.ResolventKernel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Continuity of all analytic tests as the photon mass varies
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

open Resolvent (floorMass)

def admits (P : Params) (T : ℝ) := floorMass P ≤ P.m^2*T

theorem positive (hp : Regulated P) {T : ℝ} (ht : admits P T) : 0 < T :=
  pos_of_mul_pos_right (Resolvent.pos hp ht) (sq_nonneg _)

theorem eligible (hp : Regulated P) {T : ℝ} (ht : admits P T) :
    Resolvent.Fits P (Single.signal P T) :=
  (Resolvent.fit_pole hp ht).scale (strength P)

theorem along_mass (hp : Regulated P) {T : ℝ} (ht : admits P T)
    {U : ℕ → ℝ} (hu : ∀ i, T ≤ U i) (hl : Tendsto U atTop (𝓝 T)) :
    Converges P (‖(strength P:ℂ)‖ * (P.m^2*T/4)⁻¹) atTop (fun i => Single.signal P (U i))
      (Single.signal P T) := by
  refine ⟨(test_pole hp ht).scale (strength P),.of_forall fun i => ?_,fun z hz => ?_⟩
  · have hi := mul_le_mul_of_nonneg_left (hu i) (sq_nonneg P.m)
    have hh := Resolvent.pos hp ht
    exact ((test_pole hp (le_trans ht hi)).weaken
      (inv_anti₀ (by positivity) (div_le_div_of_nonneg_right hi (by norm_num)))).scale (strength P)
  · have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (hl.const_mul (P.m^2))
    exact (tendsto_const_nhds.div (h.const_add z) (Resolvent.nz hp ht hz)).const_mul _

theorem continuous_mass (hp : Regulated P) {T : ℝ} (ht : admits P T) {G : Reader}
    (hg : Resolvent.Rule P G) {U : ℕ → ℝ} (hu : ∀ i, T ≤ U i) (hl : Tendsto U atTop (𝓝 T)) :
    Tendsto (fun i => G (Single.signal P (U i))) atTop (𝓝 (G (Single.signal P T))) :=
  hg.closed (along_mass hp ht hu hl) (eligible hp ht).2 fun i =>
    (eligible hp (le_trans ht (mul_le_mul_of_nonneg_left (hu i) (sq_nonneg _)))).2
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
