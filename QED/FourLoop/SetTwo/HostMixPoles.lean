/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostMixBase
public import QED.FourLoop.SetOne.InsertCut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A family of simple poles with a uniform bound up to infinite mass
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
open QED.ChainPilot.Insert (amplitude profile profile_spec spectral_size damped_profile supported)
open QFT.Corner (μ J inside mass_meas mass_lower)
open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp QED.ChainProof.SetAKS

theorem admitted (hp : Regulated P) (ht : 4 ≤ t) : admits P t := by
  have h := Tube.Second.threshold_pos hp
  have h' : Tube.Second.threshold P ≤ P.m := min_le_left _ _
  change 4*Tube.Second.threshold P^2 ≤ P.m^2*t
  rw [mul_comm (P.m^2)]
  exact mul_le_mul ht (pow_le_pow_left₀ h.le h' 2) (sq_nonneg _) (by linarith)

def poles (P : Params) (t : ℝ) (z : ℂ) :=
  (↑(max 4 t):ℂ) * Single.signal P (max 4 t) z

theorem family (hp : Regulated P) :
    Family P (4*strength P/P.m^2) (poles P) := by
  have hh (x : ℝ) := admitted hp (le_max_left 4 x)
  refine ⟨fun x => ?_,fun x => ((eligible hp (hh x)).scale (↑(max 4 x) : ℂ)).2,fun z hz => ?_⟩
  · have hm := hp.hm
    have hl : 0 < max 4 x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    refine (((test_pole hp (hh x)).scale (strength P)).scale (↑(max 4 x) : ℂ)).weaken ?_
    simp only [norm_real,Real.norm_eq_abs,abs_of_pos hl,abs_of_pos (strength_pos hp)]
    exact le_of_eq (by field_simp)
  · unfold poles Single.signal simple
    refine Continuous.mul (by fun_prop) (continuous_const.mul (continuous_const.div (by fun_prop) ?_))
    exact fun x => Resolvent.nz hp (hh x) hz
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
end
