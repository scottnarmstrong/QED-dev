/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndPhotonMerge
public import QED.ChainProof.SetCRegBndRepeat
public import QED.TwoLoop.UnitSCReduceS

/-!
# Affine photon masses on the self-energy simplex

For both self-energy placements the Pauli coefficients depend on the
grouped electron and photon parameters. The mirror permutes the electron
coordinates as in `QED/TwoLoop/UnitSCReduceSV.lean`.
-/

@[expose] public section

namespace QED.ChainProof.SetCUnitM

open QED.WickModel QED.TwoLoop.Bridge QED.TwoLoop.PauliZero
open QED.TwoLoop.PauliZeroExplicit QED.TwoLoop.UnitLGraphTrace
open QED.TwoLoop.UnitLGraphReduce QED.TwoLoop.UnitSCGraph
open QED.ChainProof.SetCUnit QED.Integration.TwoLoop
open QED.TwoLoop.Enumeration QED.TwoLoop.LimitCovariance
open QED.TwoLoop.UnitSCReduce (symanzikV_Sp symanzikV_Sm selfV)

/-- The simplex split with the inner electron in coordinate 1 for the minus
placement and in coordinate 2 for the plus placement. -/
def selfSplit (c : Class5) (w : Fin 4 → ℝ) (x y t u : ℝ) : Fin 8 → ℝ :=
  if c = .Sm then
    QED.TwoLoop.UnitSCReduce.selfSplit w x y t u ∘ QED.TwoLoop.UnitSCReduce.selfSwap
  else QED.TwoLoop.UnitSCReduce.selfSplit w x y t u

/-- The Pauli trace permutation of each self-energy placement. -/
noncomputable def selfPermOf (c : Class5) : Equiv.Perm (Fin 5) :=
  if c = .Sm then permSm else permSp

/-- The coefficient of the double resolvent after merging both photon pairs,
before multiplying by the electron fiber volume. -/
noncomputable def selfCoef1 (w : Fin 4 → ℝ) : ℝ :=
  QED.TwoLoop.UnitSCReduce.selfN1 (w 0) (w 1) (w 2) (w 3) /
    (6 * gU (w 0) (w 1) (w 2) (w 3) ^ 6)

/-- The coefficient of the single resolvent before multiplying by the
electron fiber volume. -/
noncomputable def selfCoef2 (w : Fin 4 → ℝ) : ℝ :=
  QED.TwoLoop.UnitSCReduce.selfN2 (w 0) (w 1) (w 2) (w 3) /
    (2 * gU (w 0) (w 1) (w 2) (w 3) ^ 5)

/-- The mass-independent part of the second Symanzik function. -/
noncomputable def selfE (w : Fin 4 → ℝ) : ℝ := gE (w 0) (w 1) (w 2) (w 3)

private theorem symanzikV_self_unitMasses {P : Params} {c : Class5}
    (a A b B E : ℝ) (z : Fin 8 → ℝ)
    (hE : symanzikV (classAlpha c) (pvMomentaE c (restMomentum P.m) (restMomentum P.m))
      (pvMasses { P with mγ := 0, Λ := 0 }) z = E) :
    symanzikV (classAlpha c) (pvMomentaE c (restMomentum P.m) (restMomentum P.m))
      (unitMasses P.m a A b B) z =
      E + z 4 * a ^ 2 + z 5 * b ^ 2 + z 6 * A ^ 2 + z 7 * B ^ 2 := by
  rw [← hE]
  unfold symanzikV
  simp [pvMasses, unitMasses, classPVMasses, Fin.sum_univ_succ]
  ring

private theorem self_scaled_im (C K : ℂ) (d n : ℝ) (hn : n ≠ 0) :
    (C * ((n : ℂ) / K) * (d : ℂ)).im / n = (C / K).im * d := by
  rw [show C * ((n : ℂ) / K) * (d : ℂ) = (C / K) * ((n * d : ℝ) : ℂ) by
    push_cast
    ring]
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  field_simp

private theorem selfSplit_groups (w : Fin 4 → ℝ) (x y t u : ℝ) :
    spzo (selfSplit .Sp w x y t u) = w 0 ∧ spY (selfSplit .Sp w x y t u) = w 1 ∧
    smzo (selfSplit .Sm w x y t u) = w 0 ∧ smY (selfSplit .Sm w x y t u) = w 1 := by
  simp [selfSplit, QED.TwoLoop.UnitSCReduce.selfSplit, spzo, spY, smzo, smY,
    QED.TwoLoop.UnitSCReduce.selfSwap, Equiv.swap_apply_def]

private theorem selfSplit_photons {c : Class5} (hc : c = .Sp ∨ c = .Sm)
    (w : Fin 4 → ℝ) (x y t u : ℝ) :
    let z := selfSplit c w x y t u
    z 4 = t ∧ z 5 = u ∧ z 6 = w 2 - t ∧ z 7 = w 3 - u ∧
      spza z = w 2 ∧ spzb z = w 3 := by
  rcases hc with rfl | rfl <;>
    simp [selfSplit, QED.TwoLoop.UnitSCReduce.selfSplit, spza, spzb,
      QED.TwoLoop.UnitSCReduce.selfSwap, Equiv.swap_apply_def]

private theorem selfSplit_symanzikJets {P : Params} (hm : P.m = 1) (he : P.e = 1)
    {c : Class5} (hc : c = .Sp ∨ c = .Sm) (a A b B : ℝ)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (x y t u : ℝ) :
    let k := ((((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ) ^ 2) / kConst).im
    let z := selfSplit c w x y t u
    (secondCoeff (classT1 c (selfPermOf c) P z)).im / 6 = k * selfCoef1 w ∧
    -(secondCoeff (classT2 c (selfPermOf c) P z)).im / 2 = -k * selfCoef2 w ∧
    symanzikV (classAlpha c) (pvMomentaE c (restMomentum P.m) (restMomentum P.m))
      (unitMasses P.m a A b B) z =
      selfE w + a ^ 2 * t + A ^ 2 * (w 2 - t) + b ^ 2 * u + B ^ 2 * (w 3 - u) := by
  intro k z
  obtain ⟨e4, e5, e6, e7, eza, ezb⟩ := selfSplit_photons hc w x y t u
  change z 4 = t at e4
  change z 5 = u at e5
  change z 6 = w 2 - t at e6
  change z 7 = w 3 - u at e7
  change spza z = w 2 at eza
  change spzb z = w 3 at ezb
  obtain ⟨ezoP, eYP, ezoM, eYM⟩ := selfSplit_groups w x y t u
  let U := gU (w 0) (w 1) (w 2) (w 3)
  have hU : U ≠ 0 := (gU_pos (hw 0) (hw 1) (hw 2) (hw 3)).ne'
  let P₀ := { P with mγ := 0, Λ := 0 }
  let C := ((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ) ^ 2
  have coeff (n : ℝ) (hn : n ≠ 0) (d : ℝ) :
      (C * ((n : ℂ) / kConst) * (d : ℂ)).im / n = k * d :=
    self_scaled_im C kConst d n hn
  have hv : symanzikV (classAlpha c) (pvMomentaE c (restMomentum P.m) (restMomentum P.m))
      (pvMasses P₀) z = selfE w := by
    rcases hc with rfl | rfl
    · change spzo z = w 0 at ezoP
      change spY z = w 1 at eYP
      have h : spU z = U := by
        simp only [spU, spa, spc, spS, ezoP, eYP, eza, ezb, U, gU, ga, gc, gS]
      rw [symanzikV_Sp P₀ hm (h.trans_ne hU)]
      simp [selfV, selfE, P₀, ezoP, eYP, eza, ezb]
    · change smzo z = w 0 at ezoM
      change smY z = w 1 at eYM
      have h : smU z = U := by
        simp only [smU, sma, smc, smS, ezoM, eYM, eza, ezb, U, gU, ga, gc, gS]
      rw [symanzikV_Sm P₀ hm (h.trans_ne hU)]
      simp [selfV, selfE, P₀, ezoM, eYM, eza, ezb]
  suffices h :
      (secondCoeff (classT1 c (selfPermOf c) P z)).im / 6 = k * selfCoef1 w ∧
      -(secondCoeff (classT2 c (selfPermOf c) P z)).im / 2 = -k * selfCoef2 w by
    refine ⟨h.1, h.2, ?_⟩
    rw [symanzikV_self_unitMasses a A b B _ z hv, e4, e5, e6, e7]
    ring
  have eF :
      (-(w 2 * gS (w 1) (w 3) * ga (w 0) (w 1) (w 3) ^ 2 *
        (2 * U + w 2 * w 3)) / (2 * U ^ 6)) = selfCoef1 w := by
    simp only [selfCoef1, QED.TwoLoop.UnitSCReduce.selfN1, U]
    ring
  have eG :
      w 2 * gS (w 1) (w 3) *
        (3 * w 1 * U + 2 * gS (w 1) (w 3) * w 2 * w 3) / U ^ 5 = selfCoef2 w := by
    simp only [selfCoef2, QED.TwoLoop.UnitSCReduce.selfN2, U]
    ring
  rcases hc with rfl | rfl
  · change spzo z = w 0 at ezoP
    change spY z = w 1 at eYP
    have h : spU z = U := by
      simp only [spU, spa, spc, spS, ezoP, eYP, eza, ezb, U, gU, ga, gc, gS]
    rw [show selfPermOf .Sp = permSp by simp [selfPermOf],
      secondCoeff_spT1 hm he (h.trans_ne hU), secondCoeff_spT2 hm he (h.trans_ne hU)]
    simp only [h, show spa z = ga (w 0) (w 1) (w 3) by
      simp only [spa, spc, spS, ezoP, eYP, ezb, ga, gc, gS],
      show spS z = gS (w 1) (w 3) by simp only [spS, eYP, ezb, gS],
      eYP, eza, ezb, eF, eG, neg_div]
    refine ⟨?_, ?_⟩
    · simpa only [C, Complex.ofReal_ofNat] using coeff 6 (by norm_num) (selfCoef1 w)
    · simpa only [C, Complex.ofReal_ofNat, neg_div, neg_mul] using
        congrArg (fun r : ℝ => -r) (coeff 2 (by norm_num) (selfCoef2 w))
  · change smzo z = w 0 at ezoM
    change smY z = w 1 at eYM
    have h : smU z = U := by
      simp only [smU, sma, smc, smS, ezoM, eYM, eza, ezb, U, gU, ga, gc, gS]
    rw [show selfPermOf .Sm = permSm by simp [selfPermOf],
      secondCoeff_smT1 hm he (h.trans_ne hU), secondCoeff_smT2 hm he (h.trans_ne hU)]
    simp only [h, show sma z = ga (w 0) (w 1) (w 3) by
      simp only [sma, smc, smS, ezoM, eYM, ezb, ga, gc, gS],
      show smS z = gS (w 1) (w 3) by simp only [smS, eYM, ezb, gS],
      eYM, eza, ezb, eF, eG, neg_div]
    refine ⟨?_, ?_⟩
    · simpa only [C, Complex.ofReal_ofNat] using coeff 6 (by norm_num) (selfCoef1 w)
    · simpa only [C, Complex.ofReal_ofNat, neg_div, neg_mul] using
        congrArg (fun r : ℝ => -r) (coeff 2 (by norm_num) (selfCoef2 w))

/-- At each split point the two mirrors have the same adjacent resolvents.
The four photon masses enter only in the common denominator. -/
theorem groupedParam_S_selfSplit {P : Params} (hm : P.m = 1) (he : P.e = 1)
    {c : Class5} (hc : c = .Sp ∨ c = .Sm) (s : Fin 8) (_hs : s = 4 ∨ s = 5)
    (a A b B : ℝ) (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (x y t u : ℝ) :
    let k := ((((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ) ^ 2) / kConst).im
    groupedParam c P s (fun z => (secondCoeff (classT1 c (selfPermOf c) P z)).im / 6)
      (fun z => -(secondCoeff (classT2 c (selfPermOf c) P z)).im / 2)
      a A b B Fin.elim0 (selfSplit c w x y t u) =
      factorialResolventPair 2 (k * selfCoef1 w) (-k * selfCoef2 w)
        (selfE w + a ^ 2 * t + A ^ 2 * (w 2 - t) + b ^ 2 * u + B ^ 2 * (w 3 - u)) := by
  intro k
  let z := selfSplit c w x y t u
  obtain ⟨ef, eg, ev⟩ := selfSplit_symanzikJets hm he hc a A b B w hw x y t u
  change _ = k * selfCoef1 w at ef
  change _ = -k * selfCoef2 w at eg
  have hz : groupExtra (r := 0) s z = z := by
    funext j
    have hj : mEmb 0 j = j := Fin.ext rfl
    simp [groupExtra, hj]
  unfold groupedParam unitMMasses
  rw [symanzikV_unitM_group, hz]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change factorialResolventPair 2 _ _
    (symanzikV (classAlpha c) (pvMomentaE c (restMomentum P.m) (restMomentum P.m))
      (unitMasses P.m a A b B) z) = _
  rw [ef, eg, ev]

/-- The repeated photon slot contributes its width and raises the
resolvent order, with the same self-energy coefficients. -/
theorem groupedParamRepeat_S_selfSplit {P : Params} (hm : P.m = 1) (he : P.e = 1)
    {c : Class5} (hc : c = .Sp ∨ c = .Sm) (s : Fin 8) (_hs : s = 4 ∨ s = 5)
    (a A b B : ℝ) (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (x y t u : ℝ) :
    let k := ((((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ) ^ 2) / kConst).im
    groupedParamRepeat c P s (fun z => (secondCoeff (classT1 c (selfPermOf c) P z)).im / 6)
      (fun z => -(secondCoeff (classT2 c (selfPermOf c) P z)).im / 2)
      a A b B Fin.elim0 (selfSplit c w x y t u) =
      selfSplit c w x y t u s * factorialResolventPair 3 (k * selfCoef1 w) (-k * selfCoef2 w)
        (selfE w + a ^ 2 * t + A ^ 2 * (w 2 - t) + b ^ 2 * u + B ^ 2 * (w 3 - u)) := by
  intro k
  let z := selfSplit c w x y t u
  obtain ⟨ef, eg, ev⟩ := selfSplit_symanzikJets hm he hc a A b B w hw x y t u
  change _ = k * selfCoef1 w at ef
  change _ = -k * selfCoef2 w at eg
  have hz : groupExtra (r := 0) s z = z := by
    funext j
    have hj : mEmb 0 j = j := Fin.ext rfl
    simp [groupExtra, hj]
  unfold groupedParamRepeat unitMMasses
  rw [symanzikV_unitM_group, hz]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [show mEmb 0 s = s from Fin.ext rfl]
  change z s * factorialResolventPair 3 _ _
    (symanzikV (classAlpha c) (pvMomentaE c (restMomentum P.m) (restMomentum P.m))
      (unitMasses P.m a A b B) z) = _
  rw [ef, eg, ev]

end QED.ChainProof.SetCUnitM

end
