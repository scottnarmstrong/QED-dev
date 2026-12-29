/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.FaceQuotient
public import QED.FourLoop.GroupV.OneCrossing
public import QED.FourLoop.GroupV.HardLimit.HardFactor
public import QED.FourLoop.GroupV.HardLimit.HardReading
public import QED.FourLoop.GroupV.HardLimit.HardWords

/-!
# The renormalized moment vanishes when photons become hard

`vanishesAtFaces_hard`: if the photons of a nonempty set `S` become hard at the same rate, the
renormalized moment tends to zero. This is so for all sides of the photons and in all dimensions of
the band.

* The words converge (`hasHardWordLimits`), so the two vertex series converge to the series of the
  words in which the hard blocks are replaced (`tendsto_rescaledSeries_vertexSeries`).
* These series are a factor for the hard photons times the vertex series without the photons of `S`
  (`vertexSeries_reducedValues`). The factor `hardVertexSeries` is the same for the magnetic moment
  and for the charge, so it drops out of the quotient (`vanishesAtFaces_of_common_factor`).
* Without a crossing photon the magnetic moment is zero.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set
open QED.DimReg.DilVal
open QED.FourLoop.ProperTime (dimBand)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The limit of a vertex series for the photons of `S` hard is the factor of the hard photons times
the part without the photons of `S`. -/
private theorem tendsto_vertexSeries_mul {D : BlockNumbers} (hD : HasWardIdentity D)
    {S : Finset Photon} {d : ℝ} {t : Times} {c : Sides}
    (hc : 0 < sideCount c Side.crossing Finset.univ) {mag : Bool}
    (h : HasWordLimits c mag wickWords (reducedValues D S (slowWordValues d t)) d t S) :
    Tendsto (rescaledSeries true d t S fun u => vertexSeries wickWords mag d u c) (𝓝[>] 0)
      (𝓝 (Series.mul (hardVertexSeries D S c)
        (Series.awayFrom S
          (vertexSeries (reducedValues D ∅ (slowWordValues d t)) mag d t c)))) := by
  have hRest : (slowWordValues d t).rest [.external] = 0 := by
    simp [slowWordValues, pauliRest_external_eq_zero d t]
  have hCharge : (slowWordValues d t).charge [.external] = 1 := by
    simp [slowWordValues, chargeReading_external_eq_one d t]
  rw [← vertexSeries_reducedValues D hD S (slowWordValues d t) hRest hCharge d t c mag]
  exact tendsto_rescaledSeries_vertexSeries wickWords _ d t S c mag hc h

/-- If no photon is hard, the words with replaced blocks give the vertex series itself. -/
private theorem vertexSeries_reducedValues_empty {D : BlockNumbers} {d : ℝ} {t : Times} {c : Sides}
    (hc : 0 < sideCount c Side.crossing Finset.univ) {mag : Bool}
    (h : HasWordLimits c mag wickWords (reducedValues D ∅ (slowWordValues d t)) d t ∅) :
    vertexSeries (reducedValues D ∅ (slowWordValues d t)) mag d t c =
      vertexSeries wickWords mag d t c := by
  have hlim := tendsto_rescaledSeries_vertexSeries wickWords _ d t ∅ c mag hc h
  have ht (τ : ℝ) : rescaledTimes true ∅ τ t = t := by
    funext i
    simp [rescaledTimes]
  have hconst : rescaledSeries true d t ∅ (fun u => vertexSeries wickWords mag d u c) =
      fun _ => vertexSeries wickWords mag d t c := by
    funext τ T
    simp [rescaledSeries, scaleWeight, ht]
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- If a photon crosses the external vertex, the sides are those of one of the six sets. -/
private theorem exists_isInSet {c : Sides} (hc : 0 < sideCount c Side.crossing Finset.univ) :
    ∃ s, IsInSet s c := by
  revert c
  simp only [IsInSet, sideCount]
  decide

/-- **The renormalized moment vanishes at the hard faces**: it tends to zero when the photons of a
nonempty set become hard at the same rate. -/
theorem vanishesAtFaces_hard (c : Sides) {d : ℝ} (hd : d ∈ dimBand) :
    RealDim.VanishesAtFaces wickWords c true d := by
  rcases Nat.eq_zero_or_pos (sideCount c Side.crossing Finset.univ) with hc | hc
  · have h0 (u : Times) : renormalizedMoment wickWords d u c Finset.univ = 0 := by
      apply mul_eq_zero_of_left
      intro U hU
      rw [vertexSeries_eq_of_no_crossing _ _ _ _ _
        (Nat.eq_zero_of_le_zero ((sideCount_mono c Side.crossing hU).trans_eq hc))]
      rfl
    intro t _ S _
    simp only [rescaledSeries, h0, mul_zero]
    exact tendsto_const_nhds
  · obtain ⟨s, hs⟩ := exists_isInSet hc
    apply vanishesAtFaces_of_common_factor
    intro t ht S _
    obtain ⟨D, hD, hlimits⟩ := hasHardWordLimits s c hs d hd t ht
    refine ⟨hardVertexSeries D S c, hardVertexSeries_empty D S c, fun mag T => ?_⟩
    rw [← vertexSeries_reducedValues_empty hc (hlimits ∅ mag trivial)]
    exact tendsto_pi_nhds.mp (tendsto_vertexSeries_mul hD hc (hlimits S mag trivial)) T

end

end QED.FourLoop.GroupV.Word

end
