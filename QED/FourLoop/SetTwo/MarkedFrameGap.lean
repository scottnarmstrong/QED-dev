/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameMerge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform positive gap for both spectator choices
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Cubic (ladder_site self_site corner_site)
open QED.ChainProof.SetCUnitM QED.ChainProof.SetCRegDisp
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop
open QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.Integration.ChengWu
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
noncomputable section
variable {P : Params} {C A B W H E v a b s t r u x y z : ℝ}
variable {R S : ℝ → ℝ} {f g : ℂ → ℂ}
variable {n : ℕ}

open QED.TwoLoop.UnitSCReduce
variable {D K : ℝ}

open QED.TwoLoop.UnitLGraph QED.TwoLoop.UnitSCGraph
variable {w : Fin 4 → ℝ} {q : Fin 5 → ℝ}

def cap (a : ℝ) := min (1/4) a
def margin (a : ℝ) := 3/4 * cap a
def test (P : Params) (a : ℝ) :=
  {P with m := 1, mγ := Real.sqrt (cap a), Λ := Real.sqrt (cap a)}

theorem cap_pos (ha : 0 < a) : 0 < cap a := lt_min (by norm_num) ha

theorem gap (hE : 0 ≤ E) (hw : 0 < W) (hh : 0 < H) (ha : 0 < a) (hab : a ≤ b)
    (h : margin a ≤ E + cap a * (W+H)) : Geometry E W H a b (margin a) := by
  have h₁ : cap a ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h₂ : cap a ≤ a := min_le_right _ _
  refine ⟨hE,hw,hh,ha,hab,mul_pos (by norm_num) (cap_pos ha),h.trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right h₁ hw.le,mul_le_mul_of_nonneg_right h₂ hh.le]

def eL (w : Fin 4 → ℝ) := gE (w 0) (w 1) (w 2) (w 3)

theorem gapL (P : Params) (ha : 0 < a) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    margin a ≤ eL w + cap a * (w 2 + w 3) := by
  let z := ladderSplit w 0 0 0 0
  have hz : ∀ i, 0 ≤ z i := by
    intro i
    fin_cases i <;> simp [z,ladderSplit,fun i => (hw i).le]
  have hu : lU z ≠ 0 := by
    simp only [lU_eq,z,ladderSplit_lzA,ladderSplit_lzB,ladderSplit_lza,ladderSplit_lzb]
    exact (gU_pos (hw 0) (hw 1) (hw 2) (hw 3)).ne'
  have hn : ∑ i, z i = 1 := by
    rw [Fin.sum_univ_four] at hs
    simp [Fin.sum_univ_eight,z,ladderSplit]
    linarith
  have hl := le_ladderV (P := test P a) rfl le_rfl hz hn hu
  have he : min 1 (cap a) = cap a :=
    min_eq_right ((min_le_left _ _).trans (by norm_num))
  rw [ladderV] at hl
  simp only [z,ladderSplit_lzA,ladderSplit_lzB,ladderSplit_lza,ladderSplit_lzb,
    test,Real.sq_sqrt (cap_pos ha).le,he] at hl
  simpa [margin,eL,ladderSplit] using hl
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
