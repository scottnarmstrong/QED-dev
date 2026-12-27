/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxesBase
public import QED.FourLoop.SetTwoB.TwinFormsUniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The limits for the two types of atom
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Axes
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
open Difference (Range)
open Nodes (Step approx triple coeff left right center)
variable {D E F G : Track} {f g : Point → ℝ} {l r h : ℝ}

def Link (D E : Track) (c : ℝ) :=
  Tendsto (fun z => pair (E z) (D z)) axes (𝓝 c)

theorem Link.flip (h : Link D E c) (hd : Valid D) (he : Valid E) : Link E D c := by
  apply Tendsto.congr' _ h
  filter_upwards [hd,he] with z h₁ h₂ using swap h₂ h₁

theorem far_far (ht : 4 ≤ T) (hu : 4 ≤ U) (hl : 1 ≤ l) (hr : 1 ≤ r) :
    Link (far U r) (far T l) (limit T U) := by
  have ht' : 0 < T := by linarith
  have hu' : 0 < U := by linarith
  apply Tendsto.congr' _ (independent ht' hu' (tilt hl) (tilt hr))
  filter_upwards [far_valid ht hl,far_valid hu hr] with z h₁ h₂
  exact (oriented ht' hu' h₁.1 h₂.1).symm

theorem near_zero (hu : 4 ≤ U) (hr : 1 ≤ r) (hd : Valid D)
    (hs : ∀ᶠ z in axes, Small 2 (D z).line) : Link (near U r) D 0 := by
  have hm : Tendsto (fun z : Point => width * 2 * z.1) axes (𝓝 0) := by
    simpa using small_tends.const_mul (width*2)
  rw [Link,tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ hm
  filter_upwards [range,hd,hs,near_valid hu hr] with z d hv hb hn
  simpa only [near,Form.cost,abs_of_pos d.pos,mul_one] using estimate hv hn hb

theorem near_far (ht : 4 ≤ T) (hu : 4 ≤ U) (hl : 1 ≤ l) (hr : 1 ≤ r) :
    Link (near U r) (far T l) 0 := by
  apply near_zero hu hr (far_valid ht hl)
  filter_upwards [range] with z d using far_small d ht hl

theorem near_near (ht : 4 ≤ T) (hu : 4 ≤ U) (hl : 1 ≤ l) (hr : 1 ≤ r) :
    Link (near U r) (near T l) 0 := by
  apply near_zero hu hr (near_valid ht hl)
  filter_upwards [range] with z d using near_small d ht hl
end
end QED.ChainPilot.Twin.Line.Axes
end
