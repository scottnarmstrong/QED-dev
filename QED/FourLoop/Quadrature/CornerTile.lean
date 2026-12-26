/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerHalves
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reassemble the four quadrants with their Jacobians
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

def stripY (f : Plane) (b : Bool) (z : ℝ × ℝ) := f (z.1,chart b z.2) / 2
def stripX (f : Plane) (b : Bool) (z : ℝ × ℝ) := f (chart b z.1,z.2) / 2
def tile (f : Plane) (b c : Bool) (z : ℝ × ℝ) := f (chart b z.1,chart c z.2) / 4

theorem mergeY {f : Plane} {x y : ℝ} (hf : Measurable f)
    (h₀ : Has square (stripY f false) x)
    (h₁ : Has square (stripY f true) y) : Has square f (x+y) := by
  let cut := fun b (z : ℝ × ℝ) => (half b).indicator (fun t => f (z.1,t)) z.2
  have hc (b : Bool) : Measurable (cut b) := by
    exact Measurable.ite ((half_meas b).preimage measurable_snd) hf measurable_const
  have h (b : Bool) (c : ℝ) (hs : Has square (stripY f b) c) : Has square (cut b) c :=
    lift_second (hc b) hs (fun _ _ => sameHalf b (fun _ _ => rfl))
  refine ((h _ _ h₀).add (h _ _ h₁)).of_ae ?_ rfl
  have hm : ∀ᵐ z ∂square, z.2 ≠ (1:ℝ)/2 :=
    Measure.quasiMeasurePreserving_snd.ae (avoid _)
  filter_upwards [both,hm] with z hz hn
  rcases lt_or_gt_of_ne hn with h'|h'
  · have ha : z.2 ∈ half false := ⟨hz.2.1,h'⟩
    have hb : z.2 ∉ half true := fun ht => h'.not_ge ht.1.le
    simp [cut,ha,hb]
  · have ha : z.2 ∉ half false := fun ht => h'.not_ge ht.2.le
    have hb : z.2 ∈ half true := ⟨h',hz.2.2⟩
    simp [cut,ha,hb]

theorem mergeX {f : Plane} {x y : ℝ} (hf : Measurable f)
    (h₀ : Has square (stripX f false) x)
    (h₁ : Has square (stripX f true) y) : Has square f (x+y) :=
  (mergeY (hf.comp measurable_swap) h₀.swap h₁.swap).swap

theorem two {f : Plane} {b : Bool} {x y : ℝ} (hf : Measurable f)
    (h₀ : Has square (tile f b false) x)
    (h₁ : Has square (tile f b true) y) : Has square (stripX f b) (x+y) := by
  have hm : Measurable (stripX f b) :=
    (hf.comp (((chart_meas b).comp measurable_fst).prodMk measurable_snd)).div_const _
  apply mergeY hm
  · exact h₀.eq (fun z => by rw [stripY,stripX,tile];ring) rfl
  · exact h₁.eq (fun z => by rw [stripY,stripX,tile];ring) rfl

theorem tiles {f : Plane} {x y w v : ℝ} (hf : Measurable f)
    (hx : Has square (tile f false false) x)
    (hy : Has square (tile f false true) y)
    (hw : Has square (tile f true false) w)
    (hv : Has square (tile f true true) v) : Has square f (x+y+(w+v)) :=
  mergeX hf (two hf hx hy) (two hf hw hv)

end
end QFT.Corner
end
