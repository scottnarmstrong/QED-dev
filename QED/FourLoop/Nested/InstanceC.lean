/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Nested.Assembly

/-!
# Group I(c) as an instance of the nested vertex with an abstract polarization

The six interface statements of group I(c) give the hypotheses of `Nested.vertexValue` for the
functions `regulatedPol`, `decoupledPol` and `dressedPol`. So the general theorem contains the one
for group I(c), with the same coefficient.
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.WickModel QED.OrderNine
open QED.ChainPilot.KS (VertexValue)
open QED.FourLoop.DressedLoop

namespace QED.FourLoop.Nested

attribute [local irreducible] twoLoopDensity

theorem regulatedPol_withPhoton (X : Params) (a b s : ℝ) :
    regulatedPol (withPhoton X a b) s = polAt X (a ^ 2 / X.m ^ 2) (b ^ 2 / X.m ^ 2) s := by
  have hS : densitySlope (withPhoton X a b) = densitySlope X := by
    funext s
    rw [densitySlope, twoLoopDensity_photon X a b, densitySlope]
  unfold regulatedPol polAt
  rw [hS]
  rfl

theorem euclideanLimit_dressed (h : PolarizationValueStatement) :
    EuclideanLimit dressedPolarization regulatedPol := by
  intro X D hX hd K hK
  have hk := ChainProof.SetANestedAt.dot_spVec hK.le
  have h := h X D hX hd (ChainProof.SetANestedAt.spVec K) (hk.symm ▸ hK) 2 2
  rw [hk] at h
  have hv (A : ℂ) : TwoLoop.VPHalfAtAssembly.vpT A 0 (ChainProof.SetANestedAt.spVec K) 2 2 =
      A * K := by
    unfold TwoLoop.VPHalfAtAssembly.vpT
    rw [hk]
    simp [ChainProof.SetANestedAt.spVec, Minkowski.metric]
  rw [hv, ← Complex.ofReal_mul] at h
  exact h

theorem photonLimit_dressed (hD : SlopeStatement) (hP : PairingStatement) :
    PhotonLimit regulatedPol decoupledPol := by
  intro X hX
  obtain ⟨B, r, h⟩ := exists_fixed hD hP hX
  have hm := hX.hm
  have ha {a : ℝ} (h0 : 0 < a) (h1 : a < X.m) : 0 < a ^ 2 / X.m ^ 2 ∧ a ^ 2 / X.m ^ 2 ≤ 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (pow_le_pow_left₀ h0.le h1.le 2)⟩
  have hb {b : ℝ} (h1 : X.m < b) : 1 ≤ b ^ 2 / X.m ^ 2 :=
    (one_le_div (by positivity)).mpr (pow_le_pow_left₀ hm.le h1.le 2)
  refine ⟨DressedLoop.total X * B, r, h.degree.2, fun a b h0 h1 h2 => ⟨?_, fun s hs => ?_⟩,
    fun s hs => ?_⟩
  · simp only [funext (regulatedPol_withPhoton X a b)]
    exact (h.polAt_cont hX (ha h0 h1).1 (ha h0 h1).2 (hb h2)).mono Ioi_subset_Ici_self
  · rw [regulatedPol_withPhoton]
    exact h.polAt_le hX hs.le (ha h0 h1).1 (ha h0 h1).2 (hb h2)
  · exact ((h.polAt_lim hX hs.le).comp (ratios hm)).congr fun p =>
      (regulatedPol_withPhoton X p.1 p.2 s).symm

theorem fermionLimit_dressed (h : DecouplingStatement) : FermionLimit decoupledPol dressedPol := by
  obtain ⟨⟨C, r, hr, hb⟩, hl⟩ := h
  exact ⟨⟨C, r, hr, hb.mono fun X h s hs => h s hs.le⟩, fun s hs => hl s hs.le⟩

/-- **The value of group I(c) from the general theorem**: the statement of
`DressedLoop.vertexValue_of_interfaces`. -/
theorem vertexValue_dressed (h1 : NestedVertexStatement) (h2 : SpectrumStatement)
    (h3 : PolarizationValueStatement) (hD : SlopeStatement) (hP : PairingStatement)
    (hH : DecouplingStatement) {P : Params} (he : P.e ≠ 0) (hm : 0 < P.m) :
    VertexValue dressedVertex P coefficientIc :=
  vertexValue (isNestedVertex_dressed.mpr h1) h2 (euclideanLimit_dressed h3)
    (photonLimit_dressed hD hP) (fermionLimit_dressed hH) he hm

end QED.FourLoop.Nested

end
