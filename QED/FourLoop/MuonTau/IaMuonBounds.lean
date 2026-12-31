module

public import QED.FourLoop.MuonTau.IaMuLowBlocks
public import QED.FourLoop.MuonTau.IaMuHighBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # I(a) muon coefficient throughout the measured mass interval -/

@[expose] public section

open QED.Numerics Set

namespace QED.FourLoop.MuonTau

private theorem ia_muon_lower : (2.26447434826e-7 : ℝ) ≤ singleIa 0.00483633159 := by
  have h : (gridWhole (gridIaSingle 0.00483633159)).geRat (2.26447434826e-7 + 7e-24) = true := by
    rw [iaMuLowWhole]
    decide +kernel
  have h' := Interval.le_of_geRat h (singleIaGrid_mem (y := 0.00483633159) (by norm_num))
  have e : ((0.00483633159 : ℚ) : ℝ) = (0.00483633159 : ℝ) := by norm_num
  rw [e] at h'
  have he := abs_le.mp (singleIaGrid_error (y := 0.00483633159) (by norm_num))
  norm_num at h'
  linarith [he.2]

private theorem ia_muon_upper : singleIa 0.00483633181 ≤ (2.26447455396e-7 : ℝ) := by
  have h : (gridWhole (gridIaSingle 0.00483633181)).leRat (2.26447455396e-7 - 7e-24) = true := by
    rw [iaMuHighWhole]
    decide +kernel
  have h' := Interval.le_of_leRat h (singleIaGrid_mem (y := 0.00483633181) (by norm_num))
  have e : ((0.00483633181 : ℚ) : ℝ) = (0.00483633181 : ℝ) := by norm_num
  rw [e] at h'
  have he := abs_le.mp (singleIaGrid_error (y := 0.00483633181) (by norm_num))
  norm_num at h'
  linarith [he.1]

/-- The tight rational enclosure for the I(a) muon coefficient, uniformly in the measured ratio. -/
theorem singleIa_muon_tight {y : ℝ} (hy : y ∈ Icc 0.00483633159 0.00483633181) :
    singleIa y ∈ Icc 2.26447434826e-7 2.26447455396e-7 := by
  have h0 : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hl := singleIa_mono (show (0.00483633159 : ℝ) ∈ Icc 0 1 by norm_num) h0 hy.1
  have hu := singleIa_mono h0 (show (0.00483633181 : ℝ) ∈ Icc 0 1 by norm_num) hy.2
  exact ⟨ia_muon_lower.trans hl, hu.trans ia_muon_upper⟩

/-- I(a), at least one muon loop: the approved open interval throughout the closed mass range. -/
theorem singleIa_muon_bounds {y : ℝ} (hy : y ∈ Icc 0.00483633159 0.00483633181) :
    singleIa y ∈ Ioo 2.264474347e-7 2.264474556e-7 := by
  have h := singleIa_muon_tight hy
  exact ⟨(show (2.264474347e-7 : ℝ) < 2.26447434826e-7 by norm_num).trans_le h.1,
    h.2.trans_lt (show (2.26447455396e-7 : ℝ) < 2.264474556e-7 by norm_num)⟩

end QED.FourLoop.MuonTau
end
