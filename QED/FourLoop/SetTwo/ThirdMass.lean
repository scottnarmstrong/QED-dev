/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameSpectralBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Retaining all three photon denominators on a doubly marked line
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same.Third
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.Chain.ChainB QED.TwoLoop.UnitVPLink
open QFT.Corner (J inside)

variable {a b q T m s t x : ℝ}

/-- Here a and b are squared masses. The other photon in the host must be
held fixed when taking either derivative. -/
def D (a b q : ℝ) := 1 / (q+a) - 1 / (q+b)
def light (a b q : ℝ) := -(2 * D a b q) / (q+a)^2
def heavy (a b q : ℝ) := 2 * D a b q / (q+b)^2

theorem soft (hq : 0 ≤ q) (ha : 0 < a) :
    HasDerivAt (fun z => D z b q ^ 2) (light a b q) a := by
  have h := (((hasDerivAt_const a (1:ℝ)).div ((hasDerivAt_id' a).const_add q)
    (add_pos_of_nonneg_of_pos hq ha).ne').sub_const (1/(q+b))).pow 2
  convert h using 1
  · rfl
  unfold light D
  norm_num
  ring

theorem hard (hq : 0 ≤ q) (hb : 0 < b) :
    HasDerivAt (fun z => D a z q ^ 2) (heavy a b q) b := by
  have h := (((hasDerivAt_const b (1:ℝ)).div ((hasDerivAt_id' b).const_add q)
    (add_pos_of_nonneg_of_pos hq hb).ne').const_sub (1/(q+a))).pow 2
  convert h using 1
  · rfl
  unfold heavy D
  norm_num
  ring

theorem mass (hq : 0 ≤ q) (ha : 0 < a) (hab : a < b) :
    q * D a b q ^ 3 = (a+b)/(b-a) * D a b q ^ 2 +
       (a * deriv (fun z => D z b q ^ 2) a - b * deriv (fun z => D a z q ^ 2) b)/2 := by
  rw [(soft hq ha).deriv,(hard hq (ha.trans hab)).deriv]
  have h₁ := add_pos_of_nonneg_of_pos hq ha
  have h₂ := add_pos_of_nonneg_of_pos hq (ha.trans hab)
  have h₃ := sub_pos.mpr hab
  unfold light heavy D
  field_simp
  ring

theorem regression :
    (0:ℝ) * D 1 4 0 ^ 3 = 0 ∧ (1:ℝ) * D 1 4 1 ^ 3 = 27/1000 ∧
    (1:ℝ) * D 1 4 1 ^ 3 ≠ (1+4)/(4-1) * D 1 4 1 ^ 2 + light 1 4 1 / 2 ∧
    (1:ℝ) * D 1 4 1 ^ 3 ≠ (1+4)/(4-1) * D 1 4 1 ^ 2 - 4 * heavy 1 4 1 / 2 ∧
    (1:ℝ) * D 1 4 1 ^ 3 ≠ D 1 4 1 ^ 2 := by norm_num [light,heavy,D]

end
end QED.ChainPilot.Same.Third
end
