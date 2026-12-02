/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndRepeat
public import QED.TwoLoop.UnitSCReduceC
import Mathlib.Tactic.Ring

/-!
# Grouped resolvents for the two corner skeletons

The group sums and reflected coordinates are those of
`QED/TwoLoop/UnitSCReduceC.lean` and `QED/TwoLoop/UnitSCReduceCV.lean`.
Each light photon slot uses the corresponding width in the repeated resolvent.
-/

@[expose] public section

open Complex
open QED.WickModel QED.TwoLoop.Enumeration QED.TwoLoop.Bridge QED.TwoLoop.PauliZero
open QED.TwoLoop.PauliZeroExplicit QED.TwoLoop.UnitSCGraph QED.TwoLoop.UnitSCReduce
open QED.TwoLoop.LimitCovariance QED.TwoLoop.UnitLGraphTrace
open QED.ChainProof.SetCUnit QED.Integration.TwoLoop

namespace QED.ChainProof.SetCUnitM

/-- Select the reflected corner skeleton when `mirror` is true. -/
def cornerClass (mirror : Bool) : Class5 := if mirror then .Cm else .Cp

/-- The light slot of the dressed corner photon. -/
def cornerSlot (mirror outer : Bool) : Fin 8 := if mirror == outer then 5 else 4

/-- The split in the chosen skeleton's original slot order. -/
def cornerClassSplit (mirror : Bool) (w : Fin 5 → ℝ) (z t u : ℝ) : Fin 8 → ℝ :=
  if mirror then cornerSplit w z t u ∘ cmσ else cornerSplit w z t u

/-- First corner trace coefficient in the grouped factorial resolvent. -/
noncomputable def cornerTraceF (P : Params) (mirror : Bool) (z : Fin 8 → ℝ) : ℝ :=
  if mirror then (secondCoeff (classT1 .Cm permCm P z)).im / 6
  else (secondCoeff (classT1 .Cp permCp P z)).im / 6

/-- Second corner trace coefficient in the grouped factorial resolvent. -/
noncomputable def cornerTraceG (P : Params) (mirror : Bool) (z : Fin 8 → ℝ) : ℝ :=
  if mirror then -(secondCoeff (classT2 .Cm permCm P z)).im / 2
  else -(secondCoeff (classT2 .Cp permCp P z)).im / 2

/-- First corner coefficient in the common split coordinates. -/
noncomputable def cornerSplitCoef1 (P : Params) (w : Fin 5 → ℝ) (z : ℝ) : ℝ :=
  ((((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ) ^ 2) / kConst).im *
    (gCW (w 0) (w 1) (w 2) (w 4) * gCM1 (w 0) z (w 1) (w 2) (w 3) (w 4) /
      (2 * gCU (w 0) (w 1) (w 2) (w 3) (w 4) ^ 6))

/-- Second corner coefficient in the common split coordinates. -/
noncomputable def cornerSplitCoef2 (P : Params) (w : Fin 5 → ℝ) (z : ℝ) : ℝ :=
  ((((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ) ^ 2) / kConst).im *
    (gCM2 (w 0) z (w 1) (w 2) (w 3) (w 4) /
      (2 * gCU (w 0) (w 1) (w 2) (w 3) (w 4) ^ 5))

/-- The four photon masses enter the common corner denominator by their split weights. -/
noncomputable def cornerSplitV (a A b B : ℝ) (w : Fin 5 → ℝ) (t u : ℝ) : ℝ :=
  gCE (w 0) (w 1) (w 2) (w 3) (w 4) +
    a ^ 2 * t + A ^ 2 * (w 3 - t) + b ^ 2 * u + B ^ 2 * (w 4 - u)

private theorem corner_split_electron (w : Fin 5 → ℝ) (z t u : ℝ) :
    cornerSplit w z t u 0 + cornerSplit w z t u 1 = w 0 := by
  change z + (w 0 - z) = w 0
  ring

private theorem corner_split_spza (w : Fin 5 → ℝ) (z t u : ℝ) :
    spza (cornerSplit w z t u) = w 3 := by
  change t + (w 3 - t) = w 3
  ring

private theorem corner_split_spzb (w : Fin 5 → ℝ) (z t u : ℝ) :
    spzb (cornerSplit w z t u) = w 4 := by
  change u + (w 4 - u) = w 4
  ring

private theorem corner_split_U (w : Fin 5 → ℝ) (z t u : ℝ) :
    cpU (cornerSplit w z t u) = gCU (w 0) (w 1) (w 2) (w 3) (w 4) := by
  rw [cpU_eq_gCU, corner_split_electron, corner_split_spza, corner_split_spzb]
  rfl

private theorem corner_split_cmza (z : Fin 8 → ℝ) : cmza (z ∘ cmσ) = spza z := rfl
private theorem corner_split_cmzb (z : Fin 8 → ℝ) : cmzb (z ∘ cmσ) = spzb z := rfl

private theorem corner_split_mirror_U (z : Fin 8 → ℝ) : cmU (z ∘ cmσ) = cpU z := by
  rw [cmU_eq_gCU, cpU_eq_gCU, corner_split_cmza, corner_split_cmzb]
  change gCU (z 1 + z 0) (z 2) (z 3) (spza z) (spzb z) = _
  rw [add_comm (z 1) (z 0)]

private theorem corner_split_mirror_W (z : Fin 8 → ℝ) : cmW (z ∘ cmσ) = cpW z := by
  unfold cmW cpW
  rw [corner_split_cmzb]
  change z 3 * z 1 + z 3 * z 0 + z 2 * z 1 + z 2 * z 0 +
      z 2 * spzb z + z 1 * spzb z + z 0 * spzb z = _
  ring

private theorem corner_split_mirror_involution (z : Fin 8 → ℝ) :
    (z ∘ cmσ) ∘ cmσ = z := by
  have h : ∀ i : Fin 8, cmσ (cmσ i) = i := by decide
  funext i
  exact congrArg z (h i)

private theorem corner_im_normalize (g d : ℝ) (n : ℂ) (hn : n.im = 0) :
    (((g : ℂ) ^ 2 * (n / kConst)) * (d : ℂ)).im =
      n.re * (((g : ℂ) ^ 2 / kConst).im * d) := by
  rw [show (g : ℂ) ^ 2 * (n / kConst) = n * ((g : ℂ) ^ 2 / kConst) by ring]
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hn, mul_zero,
    zero_mul, add_zero, zero_add]
  ring

private theorem corner_split_FG {P : Params} (hm : P.m = 1) (he : P.e = 1)
    (mirror : Bool) (w : Fin 5 → ℝ) (hw : ∀ i, 0 < w i) (z t u : ℝ) :
    cornerTraceF P mirror (cornerClassSplit mirror w z t u) = cornerSplitCoef1 P w z ∧
    cornerTraceG P mirror (cornerClassSplit mirror w z t u) = cornerSplitCoef2 P w z := by
  let v := cornerSplit w z t u
  have hU : cpU v ≠ 0 := by
    rw [corner_split_U]
    exact (gCU_pos (hw 0) (hw 1) (hw 2) (hw 3) (hw 4)).ne'
  have hW : cpW v = gCW (w 0) (w 1) (w 2) (w 4) := by
    unfold cpW
    simp only [v, corner_split_electron, corner_split_spzb]
    rfl
  have hM1 : cpM1 v = gCM1 (w 0) z (w 1) (w 2) (w 3) (w 4) := by
    unfold cpM1 gCM1
    simp only [v, corner_split_spza, corner_split_spzb]
    rfl
  have hM2 : cpM2 v = gCM2 (w 0) z (w 1) (w 2) (w 3) (w 4) := by
    unfold cpM2 gCM2
    simp only [v, corner_split_spza, corner_split_spzb]
    rfl
  have eF : cornerTraceF P false v = cornerSplitCoef1 P w z := by
    change (secondCoeff (classT1 .Cp permCp P v)).im / 6 = _
    rw [secondCoeff_cpT1 hm he hU, corner_im_normalize _ _ 6 (by simp),
      Complex.re_ofNat, hW, hM1, corner_split_U]
    unfold cornerSplitCoef1
    ring
  have eG : cornerTraceG P false v = cornerSplitCoef2 P w z := by
    change -(secondCoeff (classT2 .Cp permCp P v)).im / 2 = _
    rw [secondCoeff_cpT2 hm he hU, corner_im_normalize _ _ 2 (by simp),
      Complex.re_ofNat, hM2, corner_split_U]
    unfold cornerSplitCoef2
    ring
  cases mirror
  · exact ⟨eF, eG⟩
  have hUm : cmU (v ∘ cmσ) ≠ 0 := (corner_split_mirror_U v).trans_ne hU
  constructor
  · rw [← eF]
    change (secondCoeff (classT1 .Cm permCm P (v ∘ cmσ))).im / 6 =
      (secondCoeff (classT1 .Cp permCp P v)).im / 6
    rw [secondCoeff_cmT1 hm he hUm, secondCoeff_cpT1 hm he hU, cmM1_eq,
      corner_split_mirror_involution, corner_split_mirror_U, corner_split_mirror_W]
  · rw [← eG]
    change -(secondCoeff (classT2 .Cm permCm P (v ∘ cmσ))).im / 2 =
      -(secondCoeff (classT2 .Cp permCp P v)).im / 2
    rw [secondCoeff_cmT2 hm he hUm, secondCoeff_cpT2 hm he hU, cmM2_eq,
      corner_split_mirror_involution, corner_split_mirror_U]

private theorem corner_massless_V {P : Params} (hm : P.m = 1)
    (mirror : Bool) (w : Fin 5 → ℝ) (hw : ∀ i, 0 < w i) (z t u : ℝ) :
    let P₀ := { P with mγ := 0, Λ := 0 }
    let c := cornerClass mirror
    symanzikV (classAlpha c) (pvMomentaE c (restMomentum P₀.m) (restMomentum P₀.m))
      (pvMasses P₀) (cornerClassSplit mirror w z t u) =
      gCE (w 0) (w 1) (w 2) (w 3) (w 4) := by
  intro P₀ c
  let v := cornerSplit w z t u
  have hU : cpU v ≠ 0 := by
    rw [corner_split_U]
    exact (gCU_pos (hw 0) (hw 1) (hw 2) (hw 3) (hw 4)).ne'
  cases mirror
  · change symanzikV (classAlpha .Cp) (pvMomentaE .Cp (restMomentum P.m) (restMomentum P.m))
      (pvMasses P₀) v = _
    rw [symanzikV_Cp P₀ hm hU, corner_split_electron, corner_split_spza, corner_split_spzb]
    simp [cornerV, P₀, v]
    rfl
  · change symanzikV (classAlpha .Cm) (pvMomentaE .Cm (restMomentum P.m) (restMomentum P.m))
      (pvMasses P₀) (v ∘ cmσ) = _
    have hUm : cmU (v ∘ cmσ) ≠ 0 := (corner_split_mirror_U v).trans_ne hU
    rw [symanzikV_Cm P₀ hm hUm, corner_split_cmza, corner_split_cmzb,
      corner_split_spza, corner_split_spzb]
    have h : (v ∘ cmσ) 2 + (v ∘ cmσ) 3 = w 0 := by
      change v 1 + v 0 = w 0
      rw [add_comm]
      exact corner_split_electron w z t u
    rw [h]
    simp [cornerV, P₀]
    rfl

private theorem corner_split_V {P : Params} (hm : P.m = 1)
    (mirror : Bool) (a A b B : ℝ) (w : Fin 5 → ℝ) (hw : ∀ i, 0 < w i) (z t u : ℝ) :
    let c := cornerClass mirror
    symanzikV (classAlpha c) (pvMomentaE c (restMomentum P.m) (restMomentum P.m))
      (unitMasses P.m (if mirror then b else a) (if mirror then B else A)
        (if mirror then a else b) (if mirror then A else B)) (cornerClassSplit mirror w z t u) =
      cornerSplitV a A b B w t u := by
  intro c
  have e := corner_massless_V (P := P) hm mirror w hw z t u
  dsimp only at e
  unfold cornerSplitV
  rw [← e]
  have hmass (l : Fin 8 → Fin 2 → ℝ) (p : Fin 8 → Fin 4 → ℝ)
      (a A b B : ℝ) (v : Fin 8 → ℝ) :
      symanzikV l p (unitMasses P.m a A b B) v =
        symanzikV l p (pvMasses { P with mγ := 0, Λ := 0 }) v +
          v 4 * a ^ 2 + v 5 * b ^ 2 + v 6 * A ^ 2 + v 7 * B ^ 2 := by
    unfold symanzikV
    simp [unitMasses, pvMasses, classPVMasses, Fin.sum_univ_succ]
    ring
  rw [hmass]
  generalize symanzikV _ _ _ _ = E
  cases mirror
  · change E + t * a ^ 2 + u * b ^ 2 + (w 3 - t) * A ^ 2 + (w 4 - u) * B ^ 2 = _
    ring
  · change E + u * b ^ 2 + t * a ^ 2 + (w 4 - u) * B ^ 2 + (w 3 - t) * A ^ 2 = _
    ring

private theorem corner_groupExtra_zero (s : Fin 8) (v : Fin 8 → ℝ) :
    groupExtra (r := 0) s v = v := by
  funext j
  have hj : mEmb 0 j = j := Fin.ext rfl
  simp [groupExtra, hj]

/-- Both corner skeletons give the same factorial resolvent in their common split coordinates. -/
theorem groupedParam_corner_split {P : Params} (hm : P.m = 1) (he : P.e = 1)
    (mirror outer : Bool) (a A b B : ℝ) (w : Fin 5 → ℝ) (hw : ∀ i, 0 < w i)
    (z t u : ℝ) :
    groupedParam (cornerClass mirror) P (cornerSlot mirror outer)
      (cornerTraceF P mirror) (cornerTraceG P mirror)
      (if mirror then b else a) (if mirror then B else A)
      (if mirror then a else b) (if mirror then A else B)
      Fin.elim0 (cornerClassSplit mirror w z t u) =
    factorialResolventPair 2 (cornerSplitCoef1 P w z) (cornerSplitCoef2 P w z)
      (cornerSplitV a A b B w t u) := by
  obtain ⟨hF, hG⟩ := corner_split_FG hm he mirror w hw z t u
  unfold groupedParam unitMMasses
  rw [symanzikV_unitM_group, corner_groupExtra_zero, hF, hG]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [corner_split_V hm mirror a A b B w hw z t u]

/-- The repeated light line multiplies the common corner resolvent by its split width. -/
theorem groupedParamRepeat_corner_split {P : Params} (hm : P.m = 1) (he : P.e = 1)
    (mirror outer : Bool) (a A b B : ℝ) (w : Fin 5 → ℝ) (hw : ∀ i, 0 < w i)
    (z t u : ℝ) :
    groupedParamRepeat (cornerClass mirror) P (cornerSlot mirror outer)
      (cornerTraceF P mirror) (cornerTraceG P mirror)
      (if mirror then b else a) (if mirror then B else A)
      (if mirror then a else b) (if mirror then A else B)
      Fin.elim0 (cornerClassSplit mirror w z t u) =
    (if outer then t else u) *
      factorialResolventPair 3 (cornerSplitCoef1 P w z) (cornerSplitCoef2 P w z)
        (cornerSplitV a A b B w t u) := by
  obtain ⟨hF, hG⟩ := corner_split_FG hm he mirror w hw z t u
  unfold groupedParamRepeat unitMMasses
  rw [symanzikV_unitM_group, corner_groupExtra_zero, hF, hG]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [corner_split_V hm mirror a A b B w hw z t u]
  cases mirror <;> cases outer <;> rfl

end QED.ChainProof.SetCUnitM

end
