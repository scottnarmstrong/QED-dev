/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndSelfMerge
public import QED.ChainProof.SetCRegBndPhotonFiber

/-!
# The dressed self-energy simplex

The electron fiber contributes half the square of its total width.
Both photon fibers use the affine resolvents of
`QED/ChainProof/SetCRegBndSelfMerge.lean`.
-/

public section

open MeasureTheory Set
open scoped Real

namespace QED.ChainProof.SetCRegDisp

open QED.WickModel QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroExplicit
open QED.TwoLoop.Enumeration QED.TwoLoop.UnitSCGraph QED.TwoLoop.UnitLGraphTrace
open QED.TwoLoop.UnitLGraphReduce QED.TwoLoop.Bridge
open QED.ChainProof.SetCUnit QED.ChainProof.SetCRegBubble
open QED.ChainProof.SetCUnitM
open QED.ChainProof.SetCRegX (massDividedDifference)
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.SimplexMerge

private noncomputable def selfPhotonMerged (c : Class5) (f : (Fin 8 → ℝ) → ℝ)
    (w : Fin 4 → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..w 0, ∫ y in (0 : ℝ)..x, ∫ t in (0 : ℝ)..w 2, ∫ u in (0 : ℝ)..w 3,
    f (selfSplit c w x y t u)

private theorem integral_simplex_selfPhotonMerged {c : Class5} (hc : c = .Sp ∨ c = .Sm)
    {f : (Fin 8 → ℝ) → ℝ} (hf : IntegrableOn (fun x => f (simplexPoint x)) (simplexSet 7)) :
    IntegrableOn (fun x => selfPhotonMerged c f (simplexPoint x)) (simplexSet 3) ∧
      (∫ x in simplexSet 7, f (simplexPoint x)) =
        ∫ x in simplexSet 3, selfPhotonMerged c f (simplexPoint x) := by
  rcases hc with rfl | rfl
  · exact QED.TwoLoop.UnitSCReduce.integral_simplex_selfSplit hf
  · let σ := QED.TwoLoop.UnitSCReduce.selfSwap
    have hσ := (integrableOn_simplex_comp_perm_iff σ f).2 hf
    obtain ⟨hi, he⟩ :=
      QED.TwoLoop.UnitSCReduce.integral_simplex_selfSplit (f := fun z => f (z ∘ σ)) hσ
    exact ⟨hi, (integral_simplex_comp_perm σ f).symm.trans he⟩

/-- The self-energy Pauli integrand with both photon pairs merged. The first mass
argument belongs to the dressed slot, whose repeat contributes its width. -/
private noncomputable def selfPhotonNode (P : Params) (outer : Bool) (repeatMass : Bool)
    (w : Fin 4 → ℝ) (x y : ℝ) : ℝ :=
  let E := selfE w
  let k := ((((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ) ^ 2) / kConst).im
  let F := k * selfCoef1 w
  let G := -k * selfCoef2 w
  let W := if outer then w 2 else w 3
  let H := if outer then w 3 else w 2
  (w 0 ^ 2 / 2) * (if repeatMass then W else 1) *
    photonFiberValue (if repeatMass then 1 else 0) F G E W H x y

private noncomputable def selfPhotonTrace (c : Class5) (P : Params) (outer repeatMass : Bool)
    (a A b B : ℝ) : (Fin 8 → ℝ) → ℝ :=
  let s : Fin 8 := if outer then 4 else 5
  let F := fun w => (secondCoeff (classT1 c (selfPermOf c) P w)).im / 6
  let G := fun w => -(secondCoeff (classT2 c (selfPermOf c) P w)).im / 2
  let l := if outer then a else b
  let L := if outer then A else B
  let r := if outer then b else a
  let R := if outer then B else A
  if repeatMass then groupedParamRepeat c P s F G l L r R Fin.elim0
  else groupedParam c P s F G l L r R Fin.elim0

private theorem selfPhotonMerged_selfPhotonTrace {P : Params} (hm : P.m = 1) (he : P.e = 1)
    {c : Class5} (hc : c = .Sp ∨ c = .Sm) (outer repeatMass : Bool) {a A b B : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hB : 0 < B)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) :
      let E := selfE w
    let k := ((((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ) ^ 2) / kConst).im
    let F := k * selfCoef1 w
    let G := -k * selfCoef2 w
    let W := if outer then w 2 else w 3
    let H := if outer then w 3 else w 2
    selfPhotonMerged c (selfPhotonTrace c P outer repeatMass a A b B) w =
      (w 0 ^ 2 / 2) * (∫ t in (0 : ℝ)..W, ∫ u in (0 : ℝ)..H,
        (if repeatMass then t else 1) * factorialResolventPair
          (if repeatMass then 3 else 2) F G
          (E + a ^ 2 * t + A ^ 2 * (W - t) + b ^ 2 * u + B ^ 2 * (H - u))) := by
  intro E k F G W H
  let s : Fin 8 := if outer then 4 else 5
  let l := if outer then a else b
  let L := if outer then A else B
  let r := if outer then b else a
  let R := if outer then B else A
  have hE : 0 ≤ E := gE_nonneg (hw 0) (hw 1) (hw 2) (hw 3)
  have e (x y t u : ℝ) :
      selfPhotonTrace c P outer repeatMass a A b B (selfSplit c w x y t u) =
        (if repeatMass then (selfSplit c w x y t u) s else 1) *
          factorialResolventPair (if repeatMass then 3 else 2) F G
            (E + l ^ 2 * t + L ^ 2 * (w 2 - t) + r ^ 2 * u + R ^ 2 * (w 3 - u)) := by
    have hs : s = 4 ∨ s = 5 := by cases outer; exact Or.inr rfl; exact Or.inl rfl
    have hv := groupedParam_S_selfSplit hm he hc s hs l L r R w hw x y t u
    dsimp only at hv
    cases repeatMass
    · simpa only [selfPhotonTrace, Bool.false_eq_true, ite_false, one_mul] using hv
    · simpa only [selfPhotonTrace, Bool.true_eq, ite_true] using
        groupedParamRepeat_S_selfSplit hm he hc s hs l L r R w hw x y t u
  unfold selfPhotonMerged
  simp_rw [e]
  have hxy (x y t u : ℝ) :
      (selfSplit c w x y t u) s = if outer then t else u := by
    rcases hc with rfl | rfl <;> cases outer <;> rfl
  simp_rw [hxy]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_mul_const, integral_id]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  congr 1
  cases outer
  · have hh := integral_photonBox_swap (W := w 2) (H := w 3)
      (x := b ^ 2) (X := B ^ 2) (y := a ^ 2) (Y := A ^ 2)
      hE (hw 2) (hw 3) (pow_pos hb _) (pow_pos hB _) (pow_pos ha _) (pow_pos hA _)
      (if repeatMass then 3 else 2) F G
      (g := fun _ u => if repeatMass then u else 1) (by
        cases repeatMass
        · exact continuous_const
        · exact continuous_snd)
    simp only [W, H, l, L, r, R, Bool.false_eq_true, ite_false]
    rw [hh]
    simp_rw [show ∀ t u : ℝ,
      E + b ^ 2 * t + B ^ 2 * (w 2 - t) + a ^ 2 * u + A ^ 2 * (w 3 - u) =
      E + a ^ 2 * u + A ^ 2 * (w 3 - u) + b ^ 2 * t + B ^ 2 * (w 2 - t) by
        intro t u
        ring]
  · rfl

/-- A self-energy partial-fraction node with the ordinary photon difference retained. -/
private noncomputable def selfPhotonDifference (P : Params) (outer repeatMass : Bool)
    (w : Fin 4 → ℝ) (x y Y : ℝ) : ℝ :=
  massDividedDifference y Y (selfPhotonNode P outer repeatMass w x y)
    (selfPhotonNode P outer repeatMass w x Y)

private theorem selfPhotonMerged_selfPhotonTrace_of_ne {P : Params} (hm : P.m = 1) (he : P.e = 1)
    {c : Class5} (hc : c = .Sp ∨ c = .Sm) (outer repeatMass : Bool) {a A b B : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hB : 0 < B)
    (haA : a ^ 2 ≠ A ^ 2) (hbB : b ^ 2 ≠ B ^ 2)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) :
    let D := massDividedDifference
    let f := fun x => selfPhotonDifference P outer false w x (b ^ 2) (B ^ 2)
    let r := selfPhotonDifference P outer true w (a ^ 2) (b ^ 2) (B ^ 2)
    selfPhotonMerged c (selfPhotonTrace c P outer repeatMass a A b B) w =
      if repeatMass then D (a ^ 2) (A ^ 2) r (D (a ^ 2) (A ^ 2) (f (a ^ 2)) (f (A ^ 2)))
      else D (a ^ 2) (A ^ 2) (f (a ^ 2)) (f (A ^ 2)) := by
  dsimp only
  rw [selfPhotonMerged_selfPhotonTrace hm he hc outer repeatMass ha hA hb hB w hw]
  have hE : 0 ≤ selfE w := gE_nonneg (hw 0) (hw 1) (hw 2) (hw 3)
  have hW : 0 < (if outer then w 2 else w 3) := by cases outer; exact hw 3; exact hw 2
  have hH : 0 < (if outer then w 3 else w 2) := by cases outer; exact hw 2; exact hw 3
  cases repeatMass
  · simp only [Bool.false_eq_true, ite_false, one_mul]
    rw [integral_photonFiber (n := 0) hE hW hH
      (pow_pos ha _) (pow_pos hA _) (pow_pos hb _) (pow_pos hB _) haA hbB]
    unfold selfPhotonDifference selfPhotonNode massDividedDifference
    simp only [Bool.false_eq_true, ite_false]
    ring
  · simp only [ite_true]
    rw [integral_mul_photonFiber (n := 0) hE hW hH
      (pow_pos ha _) (pow_pos hA _) (pow_pos hb _) (pow_pos hB _) haA hbB]
    unfold selfPhotonDifference selfPhotonNode massDividedDifference
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring

private theorem selfPhotonMerged_selfPhotonTrace_eq {P : Params} (hm : P.m = 1) (he : P.e = 1)
    {c : Class5} (hc : c = .Sp ∨ c = .Sm) (outer : Bool) {a b B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (hbB : b ^ 2 ≠ B ^ 2)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) :
    selfPhotonMerged c (selfPhotonTrace c P outer false a a b B) w =
      selfPhotonDifference P outer true w (a ^ 2) (b ^ 2) (B ^ 2) := by
  rw [selfPhotonMerged_selfPhotonTrace hm he hc outer false ha ha hb hB w hw]
  have hE : 0 ≤ selfE w := gE_nonneg (hw 0) (hw 1) (hw 2) (hw 3)
  have hW : 0 < (if outer then w 2 else w 3) := by cases outer; exact hw 3; exact hw 2
  have hH : 0 < (if outer then w 3 else w 2) := by cases outer; exact hw 2; exact hw 3
  simp only [Bool.false_eq_true, ite_false, one_mul]
  rw [integral_photonFiber_eq (n := 0) hE hW hH (pow_pos ha _) (pow_pos hb _) (pow_pos hB _) hbB]
  unfold selfPhotonDifference selfPhotonNode massDividedDifference
  simp only [ite_true]
  ring

private theorem integrableOn_selfPhotonTrace {P : Params} (hm : P.m = 1) (he : P.e = 1)
    {c : Class5} (hc : c = .Sp ∨ c = .Sm) (outer repeatMass : Bool) {a A b B : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hB : 0 < B) :
    IntegrableOn (fun x => selfPhotonTrace c P outer repeatMass a A b B (simplexPoint x))
      (simplexSet 7) := by
  let s : Fin 8 := if outer then 4 else 5
  let l := if outer then a else b
  let L := if outer then A else B
  let rMass := if outer then b else a
  let R := if outer then B else A
  let F := fun w => (secondCoeff (classT1 c (selfPermOf c) P w)).im / 6
  let G := fun w => -(secondCoeff (classT2 c (selfPermOf c) P w)).im / 2
  let μ := min (min a A) (min b B)
  have hμ : 0 < μ := lt_min (lt_min ha hA) (lt_min hb hB)
  have hμa : μ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hμA : μ ≤ A := (min_le_left _ _).trans (min_le_right _ _)
  have hμb : μ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hμB : μ ≤ B := (min_le_right _ _).trans (min_le_right _ _)
  have hM : MassesGe μ l L rMass R := by
    cases outer
    · exact ⟨hμb, hμB, hμa, hμA⟩
    · exact ⟨hμa, hμA, hμb, hμB⟩
  have hs : 4 ≤ s.val := by cases outer <;> decide
  have hg {r : ℕ} {cs : Fin r → ℝ} (hcs : ∀ i, μ ≤ cs i) :
      IntegrableOn (fun x => groupedParam c P s F G l L rMass R cs (simplexPoint x))
        (simplexSet (r + 7)) := by
    rcases hc with rfl | rfl
    · exact (unitMPauliZero_Sp_im_eq_pair hm he hs hμ hM hcs).1
    · exact (unitMPauliZero_Sm_im_eq_pair hm he hs hμ hM hcs).1
  cases repeatMass
  · exact hg (cs := Fin.elim0) (fun j => j.elim0)
  · have hcs (j : Fin 1) : μ ≤ (![a] : Fin 1 → ℝ) j := by
      fin_cases j
      exact hμa
    have heq : (![a] : Fin 1 → ℝ) (Fin.last 0) ^ 2 = unitMasses P.m l L rMass R s ^ 2 := by
      cases outer <;> rfl
    have hI := hg hcs
    have h := (integral_groupedParam_repeat c P s F G hI heq).1
    have e : Fin.init (![a] : Fin 1 → ℝ) = Fin.elim0 := Subsingleton.elim _ _
    rw [e] at h
    exact h

/-- The five dressed partial fractions on the self-energy simplex, with the
ordinary Pauli–Villars difference represented by a divided difference. -/
private noncomputable def selfPhotonPFMassSq (P : Params) (outer : Bool) (w : Fin 4 → ℝ)
    (a b c : ℝ) : ℝ :=
  let f := fun x => selfPhotonDifference P outer false w x a b
  let r := fun x => selfPhotonDifference P outer true w x a b
  bubCoefC a b c * f c + bubCoefA a b c * f a + bubCoefB a b c * f b +
    bubCoefA2 a c * r a + bubCoefB2 b c * r b

private theorem integral_massDividedDifference {u v : (Fin 3 → ℝ) → ℝ}
    (hu : IntegrableOn u (simplexSet 3)) (hv : IntegrableOn v (simplexSet 3))
    (a b : ℝ) :
    IntegrableOn (fun x => massDividedDifference a b (u x) (v x)) (simplexSet 3) ∧
    massDividedDifference a b (∫ x in simplexSet 3, u x) (∫ x in simplexSet 3, v x) =
      ∫ x in simplexSet 3, massDividedDifference a b (u x) (v x) := by
  unfold massDividedDifference
  exact ⟨(hu.sub hv).div_const _, by rw [integral_div, integral_sub hu hv]⟩

/-- The actual self-energy transverse trace after merging both photon pairs.
The result holds for both dressed placements, away from the two spectral
coincidences. Integrability is for the combined five-term integrand. -/
private theorem kerT_S_im_eq_integral_selfPhotonPFMassSq {P : Params} (hm : P.m = 1) (he : P.e = 1)
    {c : Class5} (hc : c = .Sp ∨ c = .Sm) (outer : Bool) {p q T : ℝ}
    (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : p ^ 2 ≠ T) (hqT : q ^ 2 ≠ T) :
    let s : Fin 8 := if outer then 4 else 5
    let f := fun x => selfPhotonPFMassSq P outer (simplexPoint x) (p ^ 2) (q ^ 2) T
    IntegrableOn f (simplexSet 3) ∧
      (q ^ 2 - p ^ 2) ^ 2 * (kerT c P s p q T).im = ∫ x in simplexSet 3, f x := by
  intro s f
  let M := √T
  have hM : 0 < M := Real.sqrt_pos.2 hT
  have hM2 : M ^ 2 = T := Real.sq_sqrt hT.le
  have hq := hp.trans hpq
  have hab : p ^ 2 ≠ q ^ 2 := (pow_lt_pow_left₀ hpq hp.le (by decide)).ne
  have hac : p ^ 2 ≠ M ^ 2 := hM2.symm ▸ hpT
  have hbc : q ^ 2 ≠ M ^ 2 := hM2.symm ▸ hqT
  have hs : s = 4 ∨ s = 5 := by cases outer; exact Or.inr rfl; exact Or.inl rfl
  let a := p ^ 2
  let b := q ^ 2
  let tMass := M ^ 2
  let D := massDividedDifference
  let J := fun (rep : Bool) (m n : ℝ) (x : Fin 3 → ℝ) =>
    selfPhotonMerged c (selfPhotonTrace c P outer rep m n p q) (simplexPoint x)
  have hJ (rep : Bool) {m n : ℝ} (hm' : 0 < m) (hn' : 0 < n) :=
    integral_simplex_selfPhotonMerged hc
      (integrableOn_selfPhotonTrace hm he hc outer rep hm' hn' hp hq)
  let u := J false p q
  let v := J false q q
  let w := J false M q
  let r := J true p q
  let S := fun x => D a tMass (u x) (w x)
  let B := fun x => D b tMass (v x) (w x)
  let SS := fun x => D a tMass (r x) (S x)
  let SB := fun x => D a b (S x) (B x)
  let SSB := fun x => D a b (SS x) (SB x)
  let K := fun x => S x - a * SS x - b * (SB x - a * SSB x)
  have hS := integral_massDividedDifference (hJ false hp hq).1 (hJ false hM hq).1 a tMass
  have hB := integral_massDividedDifference (hJ false hq hq).1 (hJ false hM hq).1 b tMass
  have hSS := integral_massDividedDifference (hJ true hp hq).1 hS.1 a tMass
  have hSB := integral_massDividedDifference hS.1 hB.1 a b
  have hSSB := integral_massDividedDifference hSS.1 hSB.1 a b
  have hG := hSB.1.sub (hSSB.1.const_mul a)
  have hK : IntegrableOn K (simplexSet 3) :=
    (hS.1.sub (hSS.1.const_mul a)).sub (hG.const_mul b)
  have eK : (kerT c P s p q T).im = ∫ x in simplexSet 3, K x := by
    have ek : (kerT c P s p q T).im =
        groupedParamFourTerms c P s
          (fun w => (secondCoeff (classT1 c (selfPermOf c) P w)).im / 6)
          (fun w => -(secondCoeff (classT2 c (selfPermOf c) P w)).im / 2)
          p q p q p q (√T) := by
      rcases hc with rfl | rfl
      · exact kerT_Sp_im_eq_four_terms hm he hs hp hpq hT hpT hqT
      · exact kerT_Sm_im_eq_four_terms hm he hs hp hpq hT hpT hqT
    rw [ek]
    have e (t : ℝ) :
        (fun z => groupedParam c P s (fun w => (secondCoeff (classT1 c (selfPermOf c) P w)).im / 6)
          (fun w => -(secondCoeff (classT2 c (selfPermOf c) P w)).im / 2)
          (slotMa s t p) (slotMA s t q)
          (slotMb s t p) (slotMB s t q) Fin.elim0 z) =
          selfPhotonTrace c P outer false t q p q := by cases outer <;> rfl
    have er :
        (fun z => groupedParamRepeat c P s
          (fun w => (secondCoeff (classT1 c (selfPermOf c) P w)).im / 6)
          (fun w => -(secondCoeff (classT2 c (selfPermOf c) P w)).im / 2)
          (slotMa s p p) (slotMA s p q)
          (slotMb s p p) (slotMB s p q) Fin.elim0 z) =
          selfPhotonTrace c P outer true p q p q := by cases outer <;> rfl
    unfold groupedParamFourTerms
    dsimp only
    simp_rw [show ∀ t z, _ = _ from fun t z => congrFun (e t) z,
      show ∀ z, _ = _ from congrFun er]
    rw [(hJ false hp hq).2, (hJ false hM hq).2, (hJ false hq hq).2, (hJ true hp hq).2]
    rw [hS.2, hB.2, hSS.2, hSB.2, hSSB.2]
    symm
    calc
      (∫ x in simplexSet 3, K x) =
          (∫ x in simplexSet 3, S x - a * SS x) -
            ∫ x in simplexSet 3, b * (SB x - a * SSB x) :=
        integral_sub (hS.1.sub (hSS.1.const_mul a)) (hG.const_mul b)
      _ = (∫ x in simplexSet 3, S x) - a * (∫ x in simplexSet 3, SS x) -
          b * ((∫ x in simplexSet 3, SB x) - a * (∫ x in simplexSet 3, SSB x)) := by
        rw [integral_sub (f := S) (g := fun x => a * SS x) hS.1 (hSS.1.const_mul a),
          integral_const_mul, integral_const_mul,
          integral_sub (f := SB) (g := fun x => a * SSB x) hSB.1 (hSSB.1.const_mul a),
          integral_const_mul]
  have hae : (fun x => (b - a) ^ 2 * K x) =ᵐ[volume.restrict (simplexSet 3)] f := by
    filter_upwards [ae_simplexPoint_pos (by decide : 0 < 3)] with x hx
    let z := simplexPoint x
    let F := fun m => selfPhotonDifference P outer false z m a b
    let R := fun m => selfPhotonDifference P outer true z m a b
    have eu : u x = D a b (F a) (F b) :=
      selfPhotonMerged_selfPhotonTrace_of_ne hm he hc outer false hp hq hp hq hab hab z hx
    have ev : v x = R b :=
      selfPhotonMerged_selfPhotonTrace_eq hm he hc outer hq hp hq hab z hx
    have ew : w x = D tMass b (F tMass) (F b) :=
      selfPhotonMerged_selfPhotonTrace_of_ne hm he hc outer false hM hq hp hq hbc.symm hab z hx
    have er : r x = D a b (R a) (D a b (F a) (F b)) :=
      selfPhotonMerged_selfPhotonTrace_of_ne hm he hc outer true hp hq hp hq hab hab z hx
    dsimp only [K, S, B, SS, SB, SSB]
    rw [eu, ev, ew, er]
    change _ = selfPhotonPFMassSq P outer z a b T
    rw [← hM2]
    exact photonPair_four_terms_eq_partialFractions hab hac hbc (F a) (F b) (F tMass) (R a) (R b)
  refine ⟨(hK.const_mul _).congr hae, ?_⟩
  rw [eK, ← integral_const_mul, integral_congr_ae hae]

open QED.TwoLoop.MassScaling
open Filter Topology

/-- Both self-energy placements in the normalized real kernel, in electron-mass
units and with the fixed-regulator trace integrals already merged. -/
private theorem uBDT_self_eq_integral_selfPhotonPFMassSq (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    (mirror outer : Bool) {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if mirror then (if outer then 6 else 7) else (if outer then 10 else 11)
    let a := p / P.m
    let b := q / P.m
    let N := { massScale (1 / P.m) { P with e := 1 } with mγ := a, Λ := b }
    let f := fun x => π ^ 4 / (4 * (b ^ 2 - a ^ 2)) *
      selfPhotonPFMassSq N outer (simplexPoint x) (a ^ 2) (b ^ 2) T
    IntegrableOn f (simplexSet 3) ∧
      64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P i p q T).re =
        ∫ x in simplexSet 3, f x := by
  intro i a b N f
  have hq := hp.trans hpq
  have hpa : 0 < a := div_pos hp hm
  have hpab : a < b := div_lt_div_of_pos_right hpq hm
  have hgap : b ^ 2 - a ^ 2 ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_pow_left₀ hpab hpa.le two_ne_zero).ne.symm
  let N₀ := massScale (1 / P.m) { P with e := 1 }
  have hNm : N₀.m = 1 := by change (1 / P.m) * P.m = 1; field_simp
  have hNe : N₀.e = 1 := rfl
  let c : Class5 := if mirror then .Sm else .Sp
  have hc : c = .Sp ∨ c = .Sm := by cases mirror; exact Or.inl rfl; exact Or.inr rfl
  have hC : repBClass i = c := by cases mirror <;> cases outer <;> rfl
  have hS : repBSlot i = (if outer then 4 else 5 : Fin 8) := by cases mirror <;> cases outer <;> rfl
  obtain ⟨hI, hEq⟩ :=
    kerT_S_im_eq_integral_selfPhotonPFMassSq (P := N) hNm hNe hc outer hpa hpab hT hpT hqT
  refine ⟨hI.const_mul _, ?_⟩
  have hx : repBClass i ≠ .X := by
    rw [hC]
    rcases hc with h | h <;> rw [h] <;> decide
  rw [uBDT_normalized_real_of_ne_X P hm he i hx hp hq hT]
  change 64 * π ^ 6 * ((1 / Complex.I) * uBDT N₀ i a b T).re = _
  have eq := uBDT_normalized_real N₀ (by rw [hNe]; exact one_ne_zero)
    (by rw [hNm]; exact one_ne_zero) i a b T
  have ePow : N₀.e ^ 6 = 1 := by rw [hNe, one_pow]
  have eDen : 4 * N₀.e ^ 5 * N₀.m ^ 5 = 4 := by rw [hNe, hNm, one_pow, mul_one, mul_one]
  rw [ePow, div_one, eDen, hC, hS] at eq
  rw [eq]
  dsimp only [f]
  rw [integral_const_mul, ← hEq]
  field_simp [hgap]
  rfl

/-- In either self-energy placement, the five poles combine into the dressed
photon and its derivative before taking the ordinary photon difference. -/
private theorem selfPhotonPFMassSq_eq_vpPhotonT (P : Params) (outer : Bool)
    {p q T : ℝ} (hp : 0 < p) (hq : 0 < q) (hT : 0 ≤ T)
    (hab : p ^ 2 ≠ q ^ 2) (hac : p ^ 2 ≠ T) (hbc : q ^ 2 ≠ T)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) :
      let E := selfE w
    let k := ((((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ) ^ 2) / kConst).im
    let F := k * selfCoef1 w
    let G := -k * selfCoef2 w
    let W := if outer then w 2 else w 3
    let H := if outer then w 3 else w 2
    let R := vpPhotonT 1 p q T
    let L := fun μ => -(F / W ^ 2) * deriv R ((E + μ * H) / W) -
      (G / W) * R ((E + μ * H) / W)
    selfPhotonPFMassSq P outer w (p ^ 2) (q ^ 2) T =
      (w 0 ^ 2 / 2) * massDividedDifference (p ^ 2) (q ^ 2) (L (p ^ 2)) (L (q ^ 2)) := by
  intro E k F G W H R L
  let a := p ^ 2
  let b := q ^ 2
  let f := selfPhotonNode P outer false w
  let r := selfPhotonNode P outer true w
  let S := fun μ => bubCoefC a b T * f T μ + bubCoefA a b T * f a μ +
    bubCoefB a b T * f b μ + bubCoefA2 a T * r a μ + bubCoefB2 b T * r b μ
  have hW : 0 < W := by cases outer; exact hw 3; exact hw 2
  have hH : 0 < H := by cases outer; exact hw 2; exact hw 3
  have hE : 0 ≤ E := gE_nonneg (hw 0) (hw 1) (hw 2) (hw 3)
  have hS (μ : ℝ) (hμ : 0 < μ) : S μ = (w 0 ^ 2 / 2) * L μ := by
    have he := photonFiberValue_partialFractions_eq
      (add_pos_of_nonneg_of_pos hE (mul_pos hμ hH)) hW hT hab hac hbc F G
    change _ = L μ at he
    rw [← he]
    have e (x : ℝ) : E + x * W + μ * H = E + μ * H + x * W := by ring
    have ef (x : ℝ) :
        f x μ = (w 0 ^ 2 / 2) * factorialResolventPair 0 F G (E + μ * H + x * W) := by
      change ((w 0 ^ 2 / 2) * 1) * factorialResolventPair 0 F G (E + x * W + μ * H) = _
      rw [mul_one, e]
    have er (x : ℝ) :
        r x μ = ((w 0 ^ 2 / 2) * W) * factorialResolventPair 1 F G (E + μ * H + x * W) := by
      change ((w 0 ^ 2 / 2) * W) * factorialResolventPair 1 F G (E + x * W + μ * H) = _
      rw [e]
    simp only [S, ef, er, a, b]
    ring
  calc
    _ = massDividedDifference a b (S a) (S b) := by
      unfold selfPhotonPFMassSq selfPhotonDifference
      dsimp only [S, f, r]
      change _ = massDividedDifference (p ^ 2) (q ^ 2) _ _
      unfold massDividedDifference
      ring
    _ = _ := by
      rw [hS a (sq_pos_of_pos hp), hS b (sq_pos_of_pos hq)]
      unfold massDividedDifference
      ring

/-- Self-energy partial fractions at the unsquared regulator masses. -/
noncomputable def selfPhotonPF (P : Params) (outer : Bool) (w : Fin 4 → ℝ)
    (p q T : ℝ) : ℝ :=
  ((q ^ 2 - p ^ 2) ^ 2)⁻¹ * selfPhotonPFMassSq P outer w (p ^ 2) (q ^ 2) T

/-- The transverse trace equals the integrable self-energy fiber integral. -/
theorem kerT_S_im_eq_integral_selfPhotonPF {P : Params} (hm : P.m = 1) (he : P.e = 1)
    {c : Class5} (hc : c = .Sp ∨ c = .Sm) (outer : Bool) {p q T : ℝ}
    (hp : 0 < p) (hpq : p < q) (hT : 0 < T) (hpT : p ^ 2 ≠ T) (hqT : q ^ 2 ≠ T) :
    (kerT c P (if outer then 4 else 5) p q T).im =
      ∫ y in simplexSet 3, selfPhotonPF P outer (simplexPoint y) p q T := by
  obtain ⟨_, e⟩ := kerT_S_im_eq_integral_selfPhotonPFMassSq hm he hc outer hp hpq hT hpT hqT
  have hgap : q ^ 2 - p ^ 2 ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_pow_left₀ hpq hp.le two_ne_zero).ne'
  simp only [selfPhotonPF, integral_const_mul, ← e, inv_mul_cancel_left₀ (pow_ne_zero _ hgap)]

/-- The dressed self-energy term for one mass of the ordinary photon. -/
@[expose]
noncomputable def selfDressedTerm (R : ℝ → ℝ) (outer : Bool) (μ : ℝ)
    (w : Fin 4 → ℝ) : ℝ :=
  let W := if outer then w 2 else w 3
  let H := if outer then w 3 else w 2
  let s := (selfE w + μ * H) / W
  w 0 ^ 2 / 2 * (-(selfCoef1 w / W ^ 2) * deriv R s + selfCoef2 w / W * R s)

/-- The single and double poles sum to the dressed photon and its derivative. -/
theorem selfPhotonPF_eq_vpPhotonT (P : Params) (outer : Bool)
    {p q T : ℝ} (hp : 0 < p) (hq : 0 < q) (hT : 0 ≤ T)
    (hab : p ^ 2 ≠ q ^ 2) (hac : p ^ 2 ≠ T) (hbc : q ^ 2 ≠ T)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) :
    let k := ((((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ) ^ 2) / kConst).im
    let R := vpPhotonT 1 p q T
    selfPhotonPF P outer w p q T = (k / (q ^ 2 - p ^ 2) ^ 3) *
      (selfDressedTerm R outer (p ^ 2) w - selfDressedTerm R outer (q ^ 2) w) := by
  intro k R
  rw [selfPhotonPF, selfPhotonPFMassSq_eq_vpPhotonT P outer hp hq hT hab hac hbc hw]
  unfold selfDressedTerm massDividedDifference
  dsimp only
  field_simp [sub_ne_zero.mpr hab.symm]
  ring

/-- Both self-energy mirrors in the normalized kernel, expressed as partial fractions. -/
theorem uBDT_self_eq_integral_selfPhotonPF (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    (i : Fin 12) (hi : i = 6 ∨ i = 7 ∨ i = 10 ∨ i = 11)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let N := { massScale (1 / P.m) { P with e := 1 } with mγ := a, Λ := b }
    let f := fun x => (π ^ 4 * (b ^ 2 - a ^ 2) / 4) *
      selfPhotonPF N (repBSlot i == 4) (simplexPoint x) a b T
    IntegrableOn f (simplexSet 3) ∧
      64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P i p q T).re =
        ∫ x in simplexSet 3, f x := by
  intro a b N f
  have ha : 0 < a := div_pos hp hm
  have hb : a < b := div_lt_div_of_pos_right hpq hm
  have hg : b ^ 2 - a ^ 2 ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_pow_left₀ hb ha.le two_ne_zero).ne'
  have help (mirror outer : Bool)
      (hi : i = if mirror then (if outer then 6 else 7) else (if outer then 10 else 11)) :
      IntegrableOn f (simplexSet 3) ∧
        64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P i p q T).re =
          ∫ x in simplexSet 3, f x := by
    have ho : (repBSlot i == 4) = outer := by rw [hi]; cases mirror <;> cases outer <;> rfl
    have ef : f = fun x => π ^ 4 / (4 * (b ^ 2 - a ^ 2)) *
        selfPhotonPFMassSq N outer (simplexPoint x) (a ^ 2) (b ^ 2) T := by
      funext x
      simp only [f, ho, selfPhotonPF]
      field_simp [hg]
    rw [hi, ef]
    exact uBDT_self_eq_integral_selfPhotonPFMassSq P he hm mirror outer hp hpq hT hpT hqT
  rcases hi with h | h | h | h
  · exact help true true h
  · exact help true false h
  · exact help false true h
  · exact help false false h

end QED.ChainProof.SetCRegDisp

end
