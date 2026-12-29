/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.FaceQuotient
public import QED.FourLoop.GroupV.RealDim.AllDimensions
public import QED.FourLoop.GroupV.SoftLimit.DeleteOne
public import QED.FourLoop.GroupV.SoftLimit.Mass
public import QED.FourLoop.GroupV.WordGaussianSum

/-!
# The soft limit of the renormalized moment

The photons of a set `S` are soft, at the scale `τ`. The soft photons that cross the external vertex
are deleted from the vertex series, one after the other; each leaves the factor `softWeight`. These
factors are the same for the magnetic moment and for the charge, and they drop out in the quotient.

* `hasSoftLimits`: the soft limits of the masses and of the vertex series, in the dimensions
  `4, 6, 8, …`, with an error of the order of `τ`.
* `vanishesAtFaces_soft`: the renormalized moment vanishes at the soft faces, for every distribution
  of the photons on the two sides and every real dimension from `4` on.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

/-- The soft limit of the vertex series, by induction over the number of crossing photons. -/
private theorem scaledReadingDefect_isBigO (m : ℕ) (t : Times) (ht : t ∈ orth Photon)
    (S : Finset Photon) (c : Sides) (mag : Bool) (k : ℕ) (T : Finset Photon)
    (hT : (photonsOfKind c T Side.crossing).card = k) :
    Asymptotics.IsBigO (𝓝[>] 0)
      (fun τ => scaledReadingDefect wickWords mag c t S (evenDim m) τ T) (fun τ : ℝ => τ) := by
  induction k generalizing T with
  | zero =>
    refine scaledReadingDefect_isBigO_of_no_soft_crossing 0 m t ht S c T hT (fun i hi hz => ?_) mag
    have h : i ∈ photonsOfKind c T Side.crossing :=
      Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hi).1, hz⟩
    simp [Finset.card_eq_zero.1 hT] at h
  | succ k ih =>
    by_cases hs : ∀ i ∈ T ∩ S, c i ≠ Side.crossing
    · exact scaledReadingDefect_isBigO_of_no_soft_crossing (k + 1) m t ht S c T hT hs mag
    · push Not at hs
      obtain ⟨i, hi, hz⟩ := hs
      have hc : (photonsOfKind c (T.erase i) Side.crossing).card = k := by
        have he : photonsOfKind c (T.erase i) Side.crossing =
            (photonsOfKind c T Side.crossing).erase i := Finset.filter_erase _ _ _
        have hm : i ∈ photonsOfKind c T Side.crossing :=
          Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hi).1, hz⟩
        rw [he, Finset.card_erase_of_mem hm, hT]
        rfl
      have h := (scaledReading_sub_erase_isBigO k m t ht S c T hT i hi hz mag).add
        ((ih _ hc).const_mul_left (softWeight (evenDim m) t i))
      refine h.congr_left fun τ => ?_
      simp only [scaledReadingDefect, Pi.sub_apply]
      rw [mul_softFactor_erase (evenDim m) t S c _ T i hi hz]
      ring

/-- **The soft limits** of the masses and of the vertex series, in the dimensions `4, 6, 8, …`. -/
theorem hasSoftLimits (m : ℕ) : HasSoftLimits wickWords (evenDim m) := fun t ht S _ c =>
  ⟨fun a ha => scaledMassDefect_isBigO m t ht S c a ha, fun mag T => by
    simpa using scaledReadingDefect_isBigO m t ht S c mag _ T rfl⟩

/-- If the soft limits hold in one dimension, the renormalized moment vanishes at the soft faces. -/
theorem HasSoftLimits.vanishesAtFaces {W : WordValues} {d : ℝ} (h : HasSoftLimits W d)
    (c : Sides) : RealDim.VanishesAtFaces W c false d := by
  refine vanishesAtFaces_of_common_factor fun t ht S hS =>
    ⟨softFactor d t S c, by simp [softFactor], fun mag T => ?_⟩
  have hT : Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun τ => scaledReadingDefect W mag c t S d τ T) (fun τ : ℝ => τ) := by
    simpa using (h t ht S hS c).2 mag T
  have hz := hT.trans_tendsto
    (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  simpa only [scaledReadingDefect, scaledReading, Pi.sub_apply, zero_add, sub_add_cancel] using
    hz.add_const (Series.mul (softFactor d t S c)
      (Series.awayFrom S (vertexSeries W mag d t c)) T)

/-- **The renormalized moment vanishes at the soft faces**, for every distribution of the photons on
the two sides and every real dimension from `4` on. -/
theorem vanishesAtFaces_soft (c : Sides) {d : ℝ} (hd : 4 ≤ d) :
    RealDim.VanishesAtFaces wickWords c false d :=
  RealDim.vanishesAtFaces_of_even (isRationalGaussianSum_renormalizedMoment c)
    (fun m => (hasSoftLimits m).vanishesAtFaces c) hd

end

end QED.FourLoop.GroupV.SoftLimit
