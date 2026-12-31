module

public import QED.FourLoop.MuonTau.VertexSlopeDataAll
import Mathlib.Tactic.Linarith

/-! # Uniform bounds for all five nonzero signed vertex coefficients -/

@[expose] public section

open Set QED.Numerics

namespace QED.FourLoop.MuonTau

/-- Each active finite mass difference has a negative upper bound. -/
theorem slopeTotal_nonpos (kind : SlopeKind) (mu : Bool) : (slopeBlocks kind mu allVertexData).leRat 0 = true := by
  cases kind <;> cases mu
  · rw [slopeTotal_Q_false]; decide +kernel
  · rw [slopeTotal_Q_true]; decide +kernel
  · rw [slopeTotal_single_false]; decide +kernel
  · rw [slopeTotal_single_true]; decide +kernel
  · rw [slopeTotal_mixed_false]; decide +kernel
  · rw [slopeTotal_mixed_true]; decide +kernel

/-- The signed finite rule is antitone in every active mass ratio throughout the rectangle. -/
theorem varyingGrid_antitone (kind : SlopeKind) (mu : Bool) {a b other : ℝ}
    (ha : (massCorner mu false:ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ (massCorner mu true:ℝ))
    (ho : other ∈ Icc (massCorner (!mu) false:ℝ) (massCorner (!mu) true:ℝ)) :
    varyingGrid kind b other ≤ varyingGrid kind a other := by
  rcases hab.eq_or_lt with rfl|hlt
  · exact le_rfl
  · have h := slopeGrid_mem allVertexData_valid allVertexData_length kind mu ha hlt hb ho
    have hs := Interval.le_of_leRat (slopeTotal_nonpos kind mu) h
    rw [← sub_nonpos,varyingGrid_difference kind mu ha hlt hb]
    have hlo : 0 < (massCorner mu false:ℝ) := by cases mu <;> norm_num [massCorner,muCorner,tauCorner]
    have ha0 := hlo.trans_le ha
    have hb0 := ha0.trans hlt
    have hδ : 0 ≤ slopeDelta mu a b := by
      unfold slopeDelta
      have h : 0 ≤ b^2-a^2 := by nlinarith
      positivity
    exact mul_nonpos_of_nonneg_of_nonpos hδ (by exact_mod_cast hs)

private theorem vertex_aMu_lower : (-8.645051960841e-5:ℝ)+2e-20 ≤ singleIIaGrid 0.00483633181 := by
  have h : (vertexBlocks true .aMu allVertexData).geRat (-8.645051960841e-5 + 2e-20) = true := by
    rw [vertexTotal_true_aMu]
    decide +kernel
  have h' := Interval.le_of_geRat h (vertexGrid_mem allVertexData_valid allVertexData_length true .aMu)
  rw [vertexRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h' ⊢
  exact h'

private theorem vertex_aMu_upper : singleIIaGrid 0.00483633159 ≤ (-8.645051243152e-5:ℝ)-2e-20 := by
  have h : (vertexBlocks false .aMu allVertexData).leRat (-8.645051243152e-5 - 2e-20) = true := by
    rw [vertexTotal_false_aMu]
    decide +kernel
  have h' := Interval.le_of_leRat h (vertexGrid_mem allVertexData_valid allVertexData_length false .aMu)
  rw [vertexRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h' ⊢
  exact h'

/-- The tight uniform signed coefficient enclosure. -/
theorem singleIIa_muon_tight {y : ℝ} (hy : y ∈ Icc 0.00483633159 0.00483633181) :
    singleIIa y ∈ Icc (-8.645051960841e-5) (-8.645051243152e-5) := by
  have h0 : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hL := varyingGrid_antitone .Q true (a := y) (b := 0.00483633181) (other := 0.000287566)
    (by simpa [massCorner,muCorner,tauCorner] using hy.1) hy.2
    (by norm_num [massCorner,muCorner,tauCorner]) (by norm_num [massCorner,muCorner,tauCorner])
  have hU := varyingGrid_antitone .Q true (a := 0.00483633159) (b := y) (other := 0.000287566)
    (by norm_num [massCorner,muCorner,tauCorner]) hy.1
    (by simpa [massCorner,muCorner,tauCorner] using hy.2) (by norm_num [massCorner,muCorner,tauCorner])
  change singleIIaGrid 0.00483633181 ≤ singleIIaGrid y at hL
  change singleIIaGrid y ≤ singleIIaGrid 0.00483633159 at hU
  have he := abs_le.mp (singleIIaGrid_error h0)
  exact ⟨by linarith [vertex_aMu_lower,he.2],by linarith [vertex_aMu_upper,he.1]⟩

private theorem vertex_aTau_lower : (-4.567151129e-7:ℝ)+2e-20 ≤ singleIIaGrid 0.000287604 := by
  have h : (vertexBlocks true .aTau allVertexData).geRat (-4.567151129e-7 + 2e-20) = true := by
    rw [vertexTotal_true_aTau]
    decide +kernel
  have h' := Interval.le_of_geRat h (vertexGrid_mem allVertexData_valid allVertexData_length true .aTau)
  rw [vertexRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h' ⊢
  exact h'

private theorem vertex_aTau_upper : singleIIaGrid 0.000287566 ≤ (-4.566015000e-7:ℝ)-2e-20 := by
  have h : (vertexBlocks false .aTau allVertexData).leRat (-4.566015000e-7 - 2e-20) = true := by
    rw [vertexTotal_false_aTau]
    decide +kernel
  have h' := Interval.le_of_leRat h (vertexGrid_mem allVertexData_valid allVertexData_length false .aTau)
  rw [vertexRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h' ⊢
  exact h'

/-- The tight uniform signed coefficient enclosure. -/
theorem singleIIa_tau_tight {y : ℝ} (hy : y ∈ Icc 0.000287566 0.000287604) :
    singleIIa y ∈ Icc (-4.567151129e-7) (-4.566015000e-7) := by
  have h0 : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hL := varyingGrid_antitone .Q false (a := y) (b := 0.000287604) (other := 0.00483633159)
    (by simpa [massCorner,muCorner,tauCorner] using hy.1) hy.2
    (by norm_num [massCorner,muCorner,tauCorner]) (by norm_num [massCorner,muCorner,tauCorner])
  have hU := varyingGrid_antitone .Q false (a := 0.000287566) (b := y) (other := 0.00483633159)
    (by norm_num [massCorner,muCorner,tauCorner]) hy.1
    (by simpa [massCorner,muCorner,tauCorner] using hy.2) (by norm_num [massCorner,muCorner,tauCorner])
  change singleIIaGrid 0.000287604 ≤ singleIIaGrid y at hL
  change singleIIaGrid y ≤ singleIIaGrid 0.000287566 at hU
  have he := abs_le.mp (singleIIaGrid_error h0)
  exact ⟨by linarith [vertex_aTau_lower,he.2],by linarith [vertex_aTau_upper,he.1]⟩

private theorem vertex_cMu_lower : (-9.510125069372e-5:ℝ)+6e-20 ≤ singleIIcGrid 0.00483633181 := by
  have h : (vertexBlocks true .cMu allVertexData).geRat (-9.510125069372e-5 + 6e-20) = true := by
    rw [vertexTotal_true_cMu]
    decide +kernel
  have h' := Interval.le_of_geRat h (vertexGrid_mem allVertexData_valid allVertexData_length true .cMu)
  rw [vertexRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h' ⊢
  exact h'

private theorem vertex_cMu_upper : singleIIcGrid 0.00483633159 ≤ (-9.510124343907e-5:ℝ)-6e-20 := by
  have h : (vertexBlocks false .cMu allVertexData).leRat (-9.510124343907e-5 - 6e-20) = true := by
    rw [vertexTotal_false_cMu]
    decide +kernel
  have h' := Interval.le_of_leRat h (vertexGrid_mem allVertexData_valid allVertexData_length false .cMu)
  rw [vertexRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h' ⊢
  exact h'

/-- The tight uniform signed coefficient enclosure. -/
theorem singleIIc_muon_tight {y : ℝ} (hy : y ∈ Icc 0.00483633159 0.00483633181) :
    singleIIc y ∈ Icc (-9.510125069372e-5) (-9.510124343907e-5) := by
  have h0 : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hL := varyingGrid_antitone .single true (a := y) (b := 0.00483633181) (other := 0.000287566)
    (by simpa [massCorner,muCorner,tauCorner] using hy.1) hy.2
    (by norm_num [massCorner,muCorner,tauCorner]) (by norm_num [massCorner,muCorner,tauCorner])
  have hU := varyingGrid_antitone .single true (a := 0.00483633159) (b := y) (other := 0.000287566)
    (by norm_num [massCorner,muCorner,tauCorner]) hy.1
    (by simpa [massCorner,muCorner,tauCorner] using hy.2) (by norm_num [massCorner,muCorner,tauCorner])
  change singleIIcGrid 0.00483633181 ≤ singleIIcGrid y at hL
  change singleIIcGrid y ≤ singleIIcGrid 0.00483633159 at hU
  have he := abs_le.mp (singleIIcGrid_error h0)
  exact ⟨by linarith [vertex_cMu_lower,he.2],by linarith [vertex_cMu_upper,he.1]⟩

private theorem vertex_cTau_lower : (-7.177570544e-7:ℝ)+6e-20 ≤ singleIIcGrid 0.000287604 := by
  have h : (vertexBlocks true .cTau allVertexData).geRat (-7.177570544e-7 + 6e-20) = true := by
    rw [vertexTotal_true_cTau]
    decide +kernel
  have h' := Interval.le_of_geRat h (vertexGrid_mem allVertexData_valid allVertexData_length true .cTau)
  rw [vertexRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h' ⊢
  exact h'

private theorem vertex_cTau_upper : singleIIcGrid 0.000287566 ≤ (-7.175887542e-7:ℝ)-6e-20 := by
  have h : (vertexBlocks false .cTau allVertexData).leRat (-7.175887542e-7 - 6e-20) = true := by
    rw [vertexTotal_false_cTau]
    decide +kernel
  have h' := Interval.le_of_leRat h (vertexGrid_mem allVertexData_valid allVertexData_length false .cTau)
  rw [vertexRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h' ⊢
  exact h'

/-- The tight uniform signed coefficient enclosure. -/
theorem singleIIc_tau_tight {y : ℝ} (hy : y ∈ Icc 0.000287566 0.000287604) :
    singleIIc y ∈ Icc (-7.177570544e-7) (-7.175887542e-7) := by
  have h0 : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hL := varyingGrid_antitone .single false (a := y) (b := 0.000287604) (other := 0.00483633159)
    (by simpa [massCorner,muCorner,tauCorner] using hy.1) hy.2
    (by norm_num [massCorner,muCorner,tauCorner]) (by norm_num [massCorner,muCorner,tauCorner])
  have hU := varyingGrid_antitone .single false (a := 0.000287566) (b := y) (other := 0.00483633159)
    (by norm_num [massCorner,muCorner,tauCorner]) hy.1
    (by simpa [massCorner,muCorner,tauCorner] using hy.2) (by norm_num [massCorner,muCorner,tauCorner])
  change singleIIcGrid 0.000287604 ≤ singleIIcGrid y at hL
  change singleIIcGrid y ≤ singleIIcGrid 0.000287566 at hU
  have he := abs_le.mp (singleIIcGrid_error h0)
  exact ⟨by linarith [vertex_cTau_lower,he.2],by linarith [vertex_cTau_upper,he.1]⟩

private theorem vertex_cMixed_lower : (-1.188488061e-7:ℝ)+4e-20 ≤ mixedIIcGrid 0.00483633181 0.000287604 := by
  have h : (vertexBlocks true .cMixed allVertexData).geRat (-1.188488061e-7 + 4e-20) = true := by
    rw [vertexTotal_true_cMixed]
    decide +kernel
  have h' := Interval.le_of_geRat h (vertexGrid_mem allVertexData_valid allVertexData_length true .cMixed)
  rw [vertexRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h' ⊢
  exact h'

private theorem vertex_cMixed_upper : mixedIIcGrid 0.00483633159 0.000287566 ≤ (-1.188255378e-7:ℝ)-4e-20 := by
  have h : (vertexBlocks false .cMixed allVertexData).leRat (-1.188255378e-7 - 4e-20) = true := by
    rw [vertexTotal_false_cMixed]
    decide +kernel
  have h' := Interval.le_of_leRat h (vertexGrid_mem allVertexData_valid allVertexData_length false .cMixed)
  rw [vertexRealGrid_eq] at h'
  norm_num [muCorner,tauCorner] at h' ⊢
  exact h'

/-- The tight uniform enclosure for the mixed signed chain. -/
theorem mixedIIc_tight {y z : ℝ} (hy : y ∈ Icc 0.00483633159 0.00483633181)
    (hz : z ∈ Icc 0.000287566 0.000287604) :
    mixedIIc y z ∈ Icc (-1.188488061e-7) (-1.188255378e-7) := by
  have hY : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hZ : z ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hL1 := varyingGrid_antitone .mixed true (a := y) (b := 0.00483633181) (other := z)
    (by simpa [massCorner,muCorner,tauCorner] using hy.1) hy.2 (by norm_num [massCorner,muCorner,tauCorner])
    (by simpa [massCorner,muCorner,tauCorner] using hz)
  have hL2 := varyingGrid_antitone .mixed false (a := z) (b := 0.000287604) (other := 0.00483633181)
    (by simpa [massCorner,muCorner,tauCorner] using hz.1) hz.2 (by norm_num [massCorner,muCorner,tauCorner])
    (by norm_num [massCorner,muCorner,tauCorner])
  have hU1 := varyingGrid_antitone .mixed true (a := 0.00483633159) (b := y) (other := z)
    (by norm_num [massCorner,muCorner,tauCorner]) hy.1 (by simpa [massCorner,muCorner,tauCorner] using hy.2)
    (by simpa [massCorner,muCorner,tauCorner] using hz)
  have hU2 := varyingGrid_antitone .mixed false (a := 0.000287566) (b := z) (other := 0.00483633159)
    (by norm_num [massCorner,muCorner,tauCorner]) hz.1 (by simpa [massCorner,muCorner,tauCorner] using hz.2)
    (by norm_num [massCorner,muCorner,tauCorner])
  change mixedIIcGrid 0.00483633181 z ≤ mixedIIcGrid y z at hL1
  change mixedIIcGrid 0.000287604 0.00483633181 ≤ mixedIIcGrid z 0.00483633181 at hL2
  rw [mixedIIcGrid_comm 0.000287604 0.00483633181,mixedIIcGrid_comm z 0.00483633181] at hL2
  change mixedIIcGrid y z ≤ mixedIIcGrid 0.00483633159 z at hU1
  change mixedIIcGrid z 0.00483633159 ≤ mixedIIcGrid 0.000287566 0.00483633159 at hU2
  rw [mixedIIcGrid_comm z 0.00483633159,mixedIIcGrid_comm 0.000287566 0.00483633159] at hU2
  have he := abs_le.mp (mixedIIcGrid_error hY hZ)
  exact ⟨by linarith [vertex_cMixed_lower,he.2],by linarith [vertex_cMixed_upper,he.1]⟩

/-- Approved open interval throughout the closed mass range. -/
theorem singleIIa_muon_bounds {y : ℝ} (hy : y ∈ Icc 0.00483633159 0.00483633181) :
    singleIIa y ∈ Ioo (-0.00008645051961) (-0.00008645051242) := by
  have h := singleIIa_muon_tight hy
  exact ⟨(show (-0.00008645051961:ℝ) < (-8.645051960841e-5) by norm_num).trans_le h.1,
    h.2.trans_lt (show (-8.645051243152e-5:ℝ) < (-0.00008645051242) by norm_num)⟩

/-- Approved open interval throughout the closed mass range. -/
theorem singleIIa_tau_bounds {y : ℝ} (hy : y ∈ Icc 0.000287566 0.000287604) :
    singleIIa y ∈ Ioo (-4.56716e-7) (-4.56600e-7) := by
  have h := singleIIa_tau_tight hy
  exact ⟨(show (-4.56716e-7:ℝ) < (-4.567151129e-7) by norm_num).trans_le h.1,
    h.2.trans_lt (show (-4.566015000e-7:ℝ) < (-4.56600e-7) by norm_num)⟩

/-- Approved open interval throughout the closed mass range. -/
theorem singleIIc_muon_bounds {y : ℝ} (hy : y ∈ Icc 0.00483633159 0.00483633181) :
    singleIIc y ∈ Ioo (-0.00009510125070) (-0.00009510124343) := by
  have h := singleIIc_muon_tight hy
  exact ⟨(show (-0.00009510125070:ℝ) < (-9.510125069372e-5) by norm_num).trans_le h.1,
    h.2.trans_lt (show (-9.510124343907e-5:ℝ) < (-0.00009510124343) by norm_num)⟩

/-- Approved open interval throughout the closed mass range. -/
theorem singleIIc_tau_bounds {y : ℝ} (hy : y ∈ Icc 0.000287566 0.000287604) :
    singleIIc y ∈ Ioo (-7.17758e-7) (-7.17588e-7) := by
  have h := singleIIc_tau_tight hy
  exact ⟨(show (-7.17758e-7:ℝ) < (-7.177570544e-7) by norm_num).trans_le h.1,
    h.2.trans_lt (show (-7.175887542e-7:ℝ) < (-7.17588e-7) by norm_num)⟩

/-- Approved open interval for the mixed signed coefficient throughout the rectangle. -/
theorem mixedIIc_bounds {y z : ℝ} (hy : y ∈ Icc 0.00483633159 0.00483633181)
    (hz : z ∈ Icc 0.000287566 0.000287604) :
    mixedIIc y z ∈ Ioo (-1.18849e-7) (-1.18825e-7) := by
  have h := mixedIIc_tight hy hz
  exact ⟨(show (-1.18849e-7:ℝ) < -1.188488061e-7 by norm_num).trans_le h.1,
    h.2.trans_lt (show (-1.188255378e-7:ℝ) < -1.18825e-7 by norm_num)⟩

end QED.FourLoop.MuonTau
end
