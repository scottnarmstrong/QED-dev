module

public import QED.FourLoop.MuonTau.IbDataAll
import Mathlib.Tactic.Linarith

/-! # The three interval bounds for group I(b) over the complete mass rectangle -/

@[expose] public section

open Set QED.Numerics

namespace QED.FourLoop.MuonTau

private theorem ib_muon_lower : (1.704153182207e-6:ℝ) ≤ singleIb 0.00483633159 := by
  have h : (ibBlocks false .muon ibAllData).geRat (1.704153182207e-6 + 12e-23) = true := by
    rw [ibTotal_false_muon]
    decide +kernel
  have h' := Interval.le_of_geRat h (ibGrid_mem ibAllData_valid ibAllData_length false .muon)
  rw [ibRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h'
  have he := abs_le.mp (singleIbGrid_error (y := 0.00483633159) (by norm_num))
  linarith [he.2]

private theorem ib_muon_upper : singleIb 0.00483633181 ≤ (1.704153337179e-6:ℝ) := by
  have h : (ibBlocks true .muon ibAllData).leRat (1.704153337179e-6 - 12e-23) = true := by
    rw [ibTotal_true_muon]
    decide +kernel
  have h' := Interval.le_of_leRat h (ibGrid_mem ibAllData_valid ibAllData_length true .muon)
  rw [ibRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h'
  have he := abs_le.mp (singleIbGrid_error (y := 0.00483633181) (by norm_num))
  linarith [he.1]

/-- The tight uniform coefficient enclosure for the I(b) muon column. -/
theorem singleIb_muon_tight {y : ℝ} (hy : y ∈ Icc 0.00483633159 0.00483633181) :
    singleIb y ∈ Icc 1.704153182207e-6 1.704153337179e-6 := by
  have h0 : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hl := singleIb_mono (show (0.00483633159:ℝ) ∈ Icc 0 1 by norm_num) h0 hy.1
  have hu := singleIb_mono h0 (show (0.00483633181:ℝ) ∈ Icc 0 1 by norm_num) hy.2
  exact ⟨ib_muon_lower.trans hl, hu.trans ib_muon_upper⟩

/-- I(b), at least one muon loop, over the approved closed mass range. -/
theorem singleIb_muon_bounds {y : ℝ} (hy : y ∈ Icc 0.00483633159 0.00483633181) :
    singleIb y ∈ Ioo 0.00000170415318 0.00000170415334 := by
  have h := singleIb_muon_tight hy
  exact ⟨(show (0.00000170415318:ℝ) < 1.704153182207e-6 by norm_num).trans_le h.1,
    h.2.trans_lt (show (1.704153337179e-6:ℝ) < 0.00000170415334 by norm_num)⟩

private theorem ib_tau_lower : (6.028222181e-9:ℝ) ≤ singleIb 0.000287566 := by
  have h : (ibBlocks false .tau ibAllData).geRat (6.028222181e-9 + 12e-23) = true := by
    rw [ibTotal_false_tau]
    decide +kernel
  have h' := Interval.le_of_geRat h (ibGrid_mem ibAllData_valid ibAllData_length false .tau)
  rw [ibRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h'
  have he := abs_le.mp (singleIbGrid_error (y := 0.000287566) (by norm_num))
  linarith [he.2]

private theorem ib_tau_upper : singleIb 0.000287604 ≤ (6.029815462e-9:ℝ) := by
  have h : (ibBlocks true .tau ibAllData).leRat (6.029815462e-9 - 12e-23) = true := by
    rw [ibTotal_true_tau]
    decide +kernel
  have h' := Interval.le_of_leRat h (ibGrid_mem ibAllData_valid ibAllData_length true .tau)
  rw [ibRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h'
  have he := abs_le.mp (singleIbGrid_error (y := 0.000287604) (by norm_num))
  linarith [he.1]

/-- The tight uniform coefficient enclosure for the I(b) tau column. -/
theorem singleIb_tau_tight {y : ℝ} (hy : y ∈ Icc 0.000287566 0.000287604) :
    singleIb y ∈ Icc 6.028222181e-9 6.029815462e-9 := by
  have h0 : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hl := singleIb_mono (show (0.000287566:ℝ) ∈ Icc 0 1 by norm_num) h0 hy.1
  have hu := singleIb_mono h0 (show (0.000287604:ℝ) ∈ Icc 0 1 by norm_num) hy.2
  exact ⟨ib_tau_lower.trans hl, hu.trans ib_tau_upper⟩

/-- I(b), at least one tau loop, over the approved closed mass range. -/
theorem singleIb_tau_bounds {y : ℝ} (hy : y ∈ Icc 0.000287566 0.000287604) :
    singleIb y ∈ Ioo 6.02822e-9 6.02982e-9 := by
  have h := singleIb_tau_tight hy
  exact ⟨(show (6.02822e-9:ℝ) < 6.028222181e-9 by norm_num).trans_le h.1,
    h.2.trans_lt (show (6.029815462e-9:ℝ) < 6.02982e-9 by norm_num)⟩

private theorem ib_mixed_lower : (1.40972180e-12:ℝ) ≤ mixedIb 0.00483633159 0.000287566 := by
  have h : (ibBlocks false .mixed ibAllData).geRat (1.40972180e-12 + 12e-23) = true := by
    rw [ibTotal_false_mixed]
    decide +kernel
  have h' := Interval.le_of_geRat h (ibGrid_mem ibAllData_valid ibAllData_length false .mixed)
  rw [ibRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h'
  have he := abs_le.mp (mixedIbGrid_error (y := 0.00483633159) (z := 0.000287566) (by norm_num) (by norm_num))
  linarith [he.2]

private theorem ib_mixed_upper : mixedIb 0.00483633181 0.000287604 ≤ (1.41009356e-12:ℝ) := by
  have h : (ibBlocks true .mixed ibAllData).leRat (1.41009356e-12 - 12e-23) = true := by
    rw [ibTotal_true_mixed]
    decide +kernel
  have h' := Interval.le_of_leRat h (ibGrid_mem ibAllData_valid ibAllData_length true .mixed)
  rw [ibRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h'
  have he := abs_le.mp (mixedIbGrid_error (y := 0.00483633181) (z := 0.000287604) (by norm_num) (by norm_num))
  linarith [he.1]

/-- The tight uniform enclosure for the mixed I(b) coefficient. -/
theorem mixedIb_tight {y z : ℝ} (hy : y ∈ Icc 0.00483633159 0.00483633181)
    (hz : z ∈ Icc 0.000287566 0.000287604) :
    mixedIb y z ∈ Icc 1.40972180e-12 1.41009356e-12 := by
  have hY : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hZ : z ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hl := mixedIb_mono (show (0.00483633159:ℝ) ∈ Icc 0 1 by norm_num) hY
    (show (0.000287566:ℝ) ∈ Icc 0 1 by norm_num) hZ hy.1 hz.1
  have hu := mixedIb_mono hY (show (0.00483633181:ℝ) ∈ Icc 0 1 by norm_num)
    hZ (show (0.000287604:ℝ) ∈ Icc 0 1 by norm_num) hy.2 hz.2
  exact ⟨ib_mixed_lower.trans hl, hu.trans ib_mixed_upper⟩

/-- I(b), both heavy species, over the approved closed mass rectangle. -/
theorem mixedIb_bounds {y z : ℝ} (hy : y ∈ Icc 0.00483633159 0.00483633181)
    (hz : z ∈ Icc 0.000287566 0.000287604) :
    mixedIb y z ∈ Ioo 1.40972e-12 1.41010e-12 := by
  have h := mixedIb_tight hy hz
  exact ⟨(show (1.40972e-12:ℝ) < 1.40972180e-12 by norm_num).trans_le h.1,
    h.2.trans_lt (show (1.41009356e-12:ℝ) < 1.41010e-12 by norm_num)⟩

end QED.FourLoop.MuonTau
end
