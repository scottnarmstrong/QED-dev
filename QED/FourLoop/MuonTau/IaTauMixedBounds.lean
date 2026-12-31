module

public import QED.FourLoop.MuonTau.IaTauLowBlocks
public import QED.FourLoop.MuonTau.IaTauHighBlocks
public import QED.FourLoop.MuonTau.IaMixedLowBlocks
public import QED.FourLoop.MuonTau.IaMixedHighBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # I(a) tau and mixed coefficients throughout the measured mass rectangle -/

@[expose] public section

open QED.Numerics Set

namespace QED.FourLoop.MuonTau

private theorem ia_tau_lower : (8.02321456e-10 : ℝ) ≤ singleIa 0.000287566 := by
  have h : (gridWhole (gridIaSingle 0.000287566)).geRat (8.02321456e-10 + 7e-24) = true := by
    rw [iaTauLowWhole]
    decide +kernel
  have h' := Interval.le_of_geRat h (singleIaGrid_mem (y := 0.000287566) (by norm_num))
  have e : ((0.000287566 : ℚ) : ℝ) = (0.000287566 : ℝ) := by norm_num
  rw [e] at h'
  have he := abs_le.mp (singleIaGrid_error (y := 0.000287566) (by norm_num))
  norm_num at h'
  linarith [he.2]

private theorem ia_tau_upper : singleIa 0.000287604 ≤ (8.02533510e-10 : ℝ) := by
  have h : (gridWhole (gridIaSingle 0.000287604)).leRat (8.02533510e-10 - 7e-24) = true := by
    rw [iaTauHighWhole]
    decide +kernel
  have h' := Interval.le_of_leRat h (singleIaGrid_mem (y := 0.000287604) (by norm_num))
  have e : ((0.000287604 : ℚ) : ℝ) = (0.000287604 : ℝ) := by norm_num
  rw [e] at h'
  have he := abs_le.mp (singleIaGrid_error (y := 0.000287604) (by norm_num))
  norm_num at h'
  linarith [he.1]

private theorem ia_mixed_lower : (1.19934294e-12 : ℝ) ≤ mixedIa 0.00483633159 0.000287566 := by
  have h : (gridWhole (gridIaMixed 0.00483633159 0.000287566)).geRat (1.19934294e-12 + 12e-24) = true := by
    rw [iaMixedLowWhole]
    decide +kernel
  have h' := Interval.le_of_geRat h (mixedIaGrid_mem (y := 0.00483633159) (z := 0.000287566)
    (by norm_num) (by norm_num))
  have e : ((0.00483633159 : ℚ) : ℝ) = (0.00483633159 : ℝ) := by norm_num
  have e' : ((0.000287566 : ℚ) : ℝ) = (0.000287566 : ℝ) := by norm_num
  rw [e, e'] at h'
  have he := abs_le.mp (mixedIaGrid_error (y := 0.00483633159) (z := 0.000287566) (by norm_num) (by norm_num))
  norm_num at h'
  linarith [he.2]

private theorem ia_mixed_upper : mixedIa 0.00483633181 0.000287604 ≤ (1.19965801e-12 : ℝ) := by
  have h : (gridWhole (gridIaMixed 0.00483633181 0.000287604)).leRat (1.19965801e-12 - 12e-24) = true := by
    rw [iaMixedHighWhole]
    decide +kernel
  have h' := Interval.le_of_leRat h (mixedIaGrid_mem (y := 0.00483633181) (z := 0.000287604)
    (by norm_num) (by norm_num))
  have e : ((0.00483633181 : ℚ) : ℝ) = (0.00483633181 : ℝ) := by norm_num
  have e' : ((0.000287604 : ℚ) : ℝ) = (0.000287604 : ℝ) := by norm_num
  rw [e, e'] at h'
  have he := abs_le.mp (mixedIaGrid_error (y := 0.00483633181) (z := 0.000287604) (by norm_num) (by norm_num))
  norm_num at h'
  linarith [he.1]

/-- The tight rational enclosure for the I(a) tau coefficient throughout its measured ratio. -/
theorem singleIa_tau_tight {y : ℝ} (hy : y ∈ Icc 0.000287566 0.000287604) :
    singleIa y ∈ Icc 8.02321456e-10 8.02533510e-10 := by
  have h0 : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hl := singleIa_mono (show (0.000287566 : ℝ) ∈ Icc 0 1 by norm_num) h0 hy.1
  have hu := singleIa_mono h0 (show (0.000287604 : ℝ) ∈ Icc 0 1 by norm_num) hy.2
  exact ⟨ia_tau_lower.trans hl, hu.trans ia_tau_upper⟩

/-- I(a), at least one tau loop: the approved open interval throughout the closed mass range. -/
theorem singleIa_tau_bounds {y : ℝ} (hy : y ∈ Icc 0.000287566 0.000287604) :
    singleIa y ∈ Ioo 8.0232e-10 8.0254e-10 := by
  have h := singleIa_tau_tight hy
  exact ⟨(show (8.0232e-10 : ℝ) < 8.02321456e-10 by norm_num).trans_le h.1,
    h.2.trans_lt (show (8.02533510e-10 : ℝ) < 8.0254e-10 by norm_num)⟩

/-- The tight rational enclosure for the mixed I(a) coefficient throughout the mass rectangle. -/
theorem mixedIa_tight {y z : ℝ} (hy : y ∈ Icc 0.00483633159 0.00483633181)
    (hz : z ∈ Icc 0.000287566 0.000287604) :
    mixedIa y z ∈ Icc 1.19934294e-12 1.19965801e-12 := by
  have hy0 : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hz0 : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hl := mixedIa_mono (show (0.00483633159 : ℝ) ∈ Icc 0 1 by norm_num) hy0
    (show (0.000287566 : ℝ) ∈ Icc 0 1 by norm_num) hz0 hy.1 hz.1
  have hu := mixedIa_mono hy0 (show (0.00483633181 : ℝ) ∈ Icc 0 1 by norm_num)
    hz0 (show (0.000287604 : ℝ) ∈ Icc 0 1 by norm_num) hy.2 hz.2
  exact ⟨ia_mixed_lower.trans hl, hu.trans ia_mixed_upper⟩

/-- I(a), both heavy species: the approved open interval throughout the closed mass rectangle. -/
theorem mixedIa_bounds {y z : ℝ} (hy : y ∈ Icc 0.00483633159 0.00483633181)
    (hz : z ∈ Icc 0.000287566 0.000287604) :
    mixedIa y z ∈ Ioo 1.199341e-12 1.199660e-12 := by
  have h := mixedIa_tight hy hz
  exact ⟨(show (1.199341e-12 : ℝ) < 1.19934294e-12 by norm_num).trans_le h.1,
    h.2.trans_lt (show (1.19965801e-12 : ℝ) < 1.199660e-12 by norm_num)⟩

end QED.FourLoop.MuonTau
end
