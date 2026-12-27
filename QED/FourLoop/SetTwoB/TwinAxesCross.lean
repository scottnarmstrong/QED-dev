/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxesTested
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two independent forms may be tested against one another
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

theorem upper (ht : 4 ≤ T) (hl : 1 ≤ l) (h : Tendsto f axes (𝓝 b)) :
    Tested T (fun z => (atom (l*z.2) T).scale (f z)) b := by
  refine ⟨far_valid ht hl,?_⟩
  intro E v hv hm _
  exact h.mul (hm _ hl)

theorem lower (ht : 4 ≤ T) (hl : 1 ≤ l) (h : Tendsto (fun z => f z/z.1) axes (𝓝 b)) :
    Tested T (fun z => (atom (l*z.1) T).scale (f z)) 0 := by
  refine ⟨near_valid ht hl,?_⟩
  intro E v hv _ hn
  rw [zero_mul,← mul_zero b]
  apply Tendsto.congr' _ (h.mul (hn _ hl))
  filter_upwards [range] with z dz
  change f z / z.1 * (z.1 * pair (E z) (atom (l*z.1) T)) = f z * _
  rw [← mul_assoc,div_mul_cancel₀ _ dz.pos.ne']
  rfl

theorem Tested.link (ht : 4 ≤ T) (hu : 4 ≤ U) (d : Tested T D a) (e : Tested U E b) :
    Link D E (a*b*limit T U) := by
  rw [mul_assoc]
  apply d.against e.valid
  · intro l hl
    apply Link.flip _ e.valid (far_valid ht hl)
    exact e.against (far_valid ht hl) (fun _ => far_far ht hu hl) (fun _ => near_far ht hu hl)
  intro l hl
  apply Link.flip _ e.valid (near_valid ht hl)
  rw [← mul_zero b]
  apply e.against (near_valid ht hl)
  · intro r hr
    exact (near_far hu ht hr hl).flip (near_valid ht hl) (far_valid hu hr)
  exact fun _ => near_near ht hu hl

theorem Tested.pair (ht : 4 ≤ T) (hu : 4 ≤ U) (d : Tested T D a) (e : Tested U E b) :
    Tendsto (fun z => Line.pair (D z) (E z)) axes (𝓝 (a*b*limit T U)) :=
  (d.link ht hu e).flip d.valid e.valid
end
end QED.ChainPilot.Twin.Line.Axes
end
