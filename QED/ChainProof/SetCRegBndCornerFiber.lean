/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndCornerMerge
public import QED.ChainProof.SetCRegBndPhotonFiber
public import QED.TwoLoop.UnitSCReduceCV
public import QED.TwoLoop.UnitSCReduceCMerge
import QED.TwoLoop.UnitSCReduceC
import Mathlib.Tactic.Ring

/-!
# Photon fiber integrals for the corner skeletons

The repeated and ordinary photon widths in
`QED/ChainProof/SetCRegBndCornerMerge.lean` give the five poles of the
dressed photon, with the electron fiber evaluated at its midpoint.
-/

public section

open Complex MeasureTheory Set
open scoped Real
open QED.WickModel QED.TwoLoop.Enumeration QED.TwoLoop.Bridge QED.TwoLoop.PauliZero
open QED.TwoLoop.UnitSCReduce QED.TwoLoop.UnitXGraph QED.TwoLoop.UnitLGraphTrace
open QED.TwoLoop.UnitLGraphReduce
open QED.TwoLoop.LimitCovariance QED.ChainProof.SetCUnit QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCRegX QED.ChainProof.SetCRegBubble QED.Integration.SimplexMerge
open QED.Integration.Feynman (simplexSet simplexPoint)

namespace QED.ChainProof.SetCUnitM

private noncomputable def cornerPhotonTrace (P : Params) (mirror outer repeated : Bool)
    (a A b B : ℝ) : (Fin 8 → ℝ) → ℝ :=
  let c := cornerClass mirror
  let s := cornerSlot mirror outer
  let l := if mirror == outer then b else a
  let L := if mirror == outer then B else A
  let r := if mirror == outer then a else b
  let R := if mirror == outer then A else B
  if repeated then groupedParamRepeat c P s (cornerTraceF P mirror) (cornerTraceG P mirror)
    l L r R Fin.elim0
  else groupedParam c P s (cornerTraceF P mirror) (cornerTraceG P mirror)
    l L r R Fin.elim0

private noncomputable def cornerTraceInCpOrder (P : Params) (mirror outer repeated : Bool)
    (a A b B : ℝ) (z : Fin 8 → ℝ) : ℝ :=
  cornerPhotonTrace P mirror outer repeated a A b B (if mirror then z ∘ cmσ else z)

private theorem integral_cornerPhotonTrace (P : Params) (mirror outer repeated : Bool)
    (a A b B : ℝ) :
    (∫ x in simplexSet 7, cornerPhotonTrace P mirror outer repeated a A b B (simplexPoint x)) =
      ∫ x in simplexSet 7,
        cornerTraceInCpOrder P mirror outer repeated a A b B (simplexPoint x) := by
  cases mirror
  · rfl
  · exact (integral_simplex_comp_perm cmσ
      (cornerPhotonTrace P true outer repeated a A b B)).symm

private theorem kerT_corner_im_eq_four_terms {P : Params} (hm : P.m = 1) (he : P.e = 1)
    (mirror outer : Bool) {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : p ^ 2 ≠ T) (hqT : q ^ 2 ≠ T) :
    (kerT (cornerClass mirror) P (cornerSlot mirror outer) p q T).im =
      groupedParamFourTerms (cornerClass mirror) P (cornerSlot mirror outer)
        (cornerTraceF P mirror) (cornerTraceG P mirror) p q p q p q (√T) := by
  have hs : cornerSlot mirror outer = 4 ∨ cornerSlot mirror outer = 5 := by
    cases mirror <;> cases outer <;> decide
  cases mirror
  · exact kerT_Cp_im_eq_four_terms hm he hs hp hpq hT hpT hqT
  · exact kerT_Cm_im_eq_four_terms hm he hs hp hpq hT hpT hqT

private theorem cornerPhotonTrace_integrable {P : Params} (hm : P.m = 1) (he : P.e = 1)
    (mirror outer repeated : Bool) {a A b B : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hB : 0 < B) :
    IntegrableOn (fun x => cornerPhotonTrace P mirror outer repeated a A b B (simplexPoint x))
      (simplexSet 7) := by
  let c := cornerClass mirror
  let s := cornerSlot mirror outer
  let l := if mirror == outer then b else a
  let L := if mirror == outer then B else A
  let r := if mirror == outer then a else b
  let R := if mirror == outer then A else B
  let F := cornerTraceF P mirror
  let G := cornerTraceG P mirror
  let μ := min (min a A) (min b B)
  have hμ : 0 < μ := lt_min (lt_min ha hA) (lt_min hb hB)
  have hμa : μ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hμA : μ ≤ A := (min_le_left _ _).trans (min_le_right _ _)
  have hμb : μ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hμB : μ ≤ B := (min_le_right _ _).trans (min_le_right _ _)
  have hM : MassesGe μ l L r R := by
    cases mirror <;> cases outer
    · exact ⟨hμb, hμB, hμa, hμA⟩
    · exact ⟨hμa, hμA, hμb, hμB⟩
    · exact ⟨hμa, hμA, hμb, hμB⟩
    · exact ⟨hμb, hμB, hμa, hμA⟩
  have hs : 4 ≤ s.val := by cases mirror <;> cases outer <;> decide
  have integrable (n : ℕ) (cs : Fin n → ℝ) (hcs : ∀ j, μ ≤ cs j) :
      IntegrableOn (fun x => groupedParam c P s F G l L r R cs (simplexPoint x))
        (simplexSet (n + 7)) := by
    cases mirror
    · exact (unitMPauliZero_Cp_im_eq_pair hm he hs hμ hM hcs).1
    · exact (unitMPauliZero_Cm_im_eq_pair hm he hs hμ hM hcs).1
  cases repeated
  · exact integrable 0 Fin.elim0 (fun j => j.elim0)
  · have hcs (j : Fin 1) : μ ≤ (![a] : Fin 1 → ℝ) j := by
      fin_cases j
      exact hμa
    have heq : (![a] : Fin 1 → ℝ) (Fin.last 0) ^ 2 = unitMasses P.m l L r R s ^ 2 := by
      cases mirror <;> cases outer <;> rfl
    have h := (integral_groupedParam_repeat c P s F G (integrable 1 ![a] hcs) heq).1
    rw [show Fin.init (![a] : Fin 1 → ℝ) = Fin.elim0 from Subsingleton.elim _ _] at h
    exact h

private theorem integrableOn_cornerTraceInCpOrder {P : Params} (hm : P.m = 1)
    (he : P.e = 1) (mirror outer repeated : Bool) {a A b B : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hB : 0 < B) :
    IntegrableOn (fun x => cornerTraceInCpOrder P mirror outer repeated a A b B (simplexPoint x))
      (simplexSet 7) := by
  have hi := cornerPhotonTrace_integrable hm he mirror outer repeated ha hA hb hB
  cases mirror
  · exact hi
  · exact (integrableOn_simplex_comp_perm_iff cmσ
      (cornerPhotonTrace P true outer repeated a A b B)).2 hi

private theorem corner_electron_midpoint (P : Params) (w : Fin 5 → ℝ) (φ : ℝ → ℝ → ℝ)
    (hφ : ∀ F G f g t, φ (F + t * f) (G + t * g) = φ F G + t * φ f g) :
    (∫ t in (0 : ℝ)..w 0, φ (cornerSplitCoef1 P w t) (cornerSplitCoef2 P w t)) =
      w 0 * φ (cornerSplitCoef1 P w (w 0 / 2)) (cornerSplitCoef2 P w (w 0 / 2)) := by
  apply integral_affine_eq_mid (φ (cornerSplitCoef1 P w 0) (cornerSplitCoef2 P w 0))
    (φ (cornerSplitCoef1 P w 1 - cornerSplitCoef1 P w 0)
      (cornerSplitCoef2 P w 1 - cornerSplitCoef2 P w 0))
  intro t
  have hF : cornerSplitCoef1 P w t =
      cornerSplitCoef1 P w 0 + t * (cornerSplitCoef1 P w 1 - cornerSplitCoef1 P w 0) := by
    unfold cornerSplitCoef1
    rw [gCM1_affine (w 0) t]
    ring
  have hG : cornerSplitCoef2 P w t =
      cornerSplitCoef2 P w 0 + t * (cornerSplitCoef2 P w 1 - cornerSplitCoef2 P w 0) := by
    unfold cornerSplitCoef2
    rw [gCM2_affine (w 0) t]
    ring
  rw [hF, hG, hφ]

private theorem corner_trace_box {P : Params} (hm : P.m = 1) (he : P.e = 1)
    (mirror outer repeated : Bool) {a A b B : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hB : 0 < B)
    (w : Fin 5 → ℝ) (hw : ∀ i, 0 < w i) (z : ℝ) :
    let E := gCE (w 0) (w 1) (w 2) (w 3) (w 4)
    let W := if outer then w 3 else w 4
    let H := if outer then w 4 else w 3
    let n := if repeated then 3 else 2
    let F := cornerSplitCoef1 P w z
    let G := cornerSplitCoef2 P w z
    (∫ t in (0 : ℝ)..w 3, ∫ u in (0 : ℝ)..w 4,
      cornerTraceInCpOrder P mirror outer repeated a A b B (cornerSplit w z t u)) =
    ∫ t in (0 : ℝ)..W, ∫ u in (0 : ℝ)..H, (if repeated then t else 1) *
      factorialResolventPair n F G
        (E + a ^ 2 * t + A ^ 2 * (W - t) + b ^ 2 * u + B ^ 2 * (H - u)) := by
  intro E W H n F G
  let l := if outer then a else b
  let L := if outer then A else B
  let r := if outer then b else a
  let R := if outer then B else A
  have e (t u : ℝ) :
      cornerTraceInCpOrder P mirror outer repeated a A b B (cornerSplit w z t u) =
      (if repeated then (if outer then t else u) else 1) *
        factorialResolventPair n F G (cornerSplitV l L r R w t u) := by
    have h (rep : Bool) :
        cornerTraceInCpOrder P mirror outer rep a A b B (cornerSplit w z t u) =
        (if rep then groupedParamRepeat (cornerClass mirror) P (cornerSlot mirror outer)
          (cornerTraceF P mirror) (cornerTraceG P mirror)
          (if mirror then r else l) (if mirror then R else L)
          (if mirror then l else r) (if mirror then L else R)
          Fin.elim0 (cornerClassSplit mirror w z t u)
        else groupedParam (cornerClass mirror) P (cornerSlot mirror outer)
          (cornerTraceF P mirror) (cornerTraceG P mirror)
          (if mirror then r else l) (if mirror then R else L)
          (if mirror then l else r) (if mirror then L else R)
          Fin.elim0 (cornerClassSplit mirror w z t u)) := by
      cases mirror <;> cases outer <;> cases rep <;> rfl
    rw [h]
    cases repeated
    · simpa only [n, Bool.false_eq_true, ite_false, one_mul] using
        groupedParam_corner_split hm he mirror outer l L r R w hw z t u
    · exact groupedParamRepeat_corner_split hm he mirror outer l L r R w hw z t u
  simp_rw [e, cornerSplitV]
  cases outer
  · change (∫ t in (0 : ℝ)..w 3, ∫ u in (0 : ℝ)..w 4, (if repeated then u else 1) *
      factorialResolventPair n F G
        (E + b ^ 2 * t + B ^ 2 * (w 3 - t) + a ^ 2 * u + A ^ 2 * (w 4 - u))) = _
    have hE := gCE_nonneg (hw 0) (hw 1) (hw 2) (hw 3) (hw 4)
    rw [integral_photonBox_swap (W := w 3) (H := w 4) (x := b ^ 2) (X := B ^ 2)
      (y := a ^ 2) (Y := A ^ 2)
      hE (hw 3) (hw 4) (pow_pos hb _) (pow_pos hB _) (pow_pos ha _) (pow_pos hA _)
      n F G (g := fun _ u => if repeated then u else 1) (by
        cases repeated
        · exact continuous_const
        · exact continuous_snd)]
    change (∫ t in (0 : ℝ)..w 4, ∫ u in (0 : ℝ)..w 3, (if repeated then t else 1) *
      factorialResolventPair n F G
        (E + b ^ 2 * u + B ^ 2 * (w 3 - u) + a ^ 2 * t + A ^ 2 * (w 4 - t))) = _
    simp_rw [show ∀ t u : ℝ,
      E + b ^ 2 * u + B ^ 2 * (w 3 - u) + a ^ 2 * t + A ^ 2 * (w 4 - t) =
      E + a ^ 2 * t + A ^ 2 * (w 4 - t) + b ^ 2 * u + B ^ 2 * (w 3 - u) by
        intro t u
        ring]
    rfl
  · rfl

private noncomputable def cornerFiberNode (repeated : Bool) (F G E W H x y : ℝ) : ℝ :=
  (if repeated then W else 1) * photonFiberValue (if repeated then 1 else 0) F G E W H x y

private noncomputable def cornerFiberDifference (repeated : Bool) (F G E W H x y Y : ℝ) : ℝ :=
  massDividedDifference y Y (cornerFiberNode repeated F G E W H x y)
    (cornerFiberNode repeated F G E W H x Y)

/-- A corner partial-fraction node, integrated over the electron width. -/
private noncomputable def cornerPhotonDifference (P : Params) (outer repeated : Bool)
    (w : Fin 5 → ℝ) (x y Y : ℝ) : ℝ :=
  w 0 * cornerFiberDifference repeated (cornerSplitCoef1 P w (w 0 / 2))
    (cornerSplitCoef2 P w (w 0 / 2)) (gCE (w 0) (w 1) (w 2) (w 3) (w 4))
    (if outer then w 3 else w 4) (if outer then w 4 else w 3) x y Y

private noncomputable def cornerFiberTrace (repeated : Bool) (E W H a A b B F G : ℝ) : ℝ :=
  let f := fun x => cornerFiberDifference false F G E W H x b B
  let r := cornerFiberDifference true F G E W H a b B
  let d := massDividedDifference a A (f a) (f A)
  if repeated then massDividedDifference a A r d else d

private theorem cornerMerged_cornerPhotonTrace_of_ne {P : Params} (hm : P.m = 1) (he : P.e = 1)
    (mirror outer repeated : Bool) {a A b B : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hB : 0 < B)
    (haA : a ^ 2 ≠ A ^ 2) (hbB : b ^ 2 ≠ B ^ 2)
    (w : Fin 5 → ℝ) (hw : ∀ i, 0 < w i) :
    let D := massDividedDifference
    let f := fun x => cornerPhotonDifference P outer false w x (b ^ 2) (B ^ 2)
    let r := cornerPhotonDifference P outer true w (a ^ 2) (b ^ 2) (B ^ 2)
    cornerMerged (cornerTraceInCpOrder P mirror outer repeated a A b B) w =
      if repeated then D (a ^ 2) (A ^ 2) r (D (a ^ 2) (A ^ 2) (f (a ^ 2)) (f (A ^ 2)))
      else D (a ^ 2) (A ^ 2) (f (a ^ 2)) (f (A ^ 2)) := by
  dsimp only
  let E := gCE (w 0) (w 1) (w 2) (w 3) (w 4)
  let W := if outer then w 3 else w 4
  let H := if outer then w 4 else w 3
  have hE : 0 ≤ E := gCE_nonneg (hw 0) (hw 1) (hw 2) (hw 3) (hw 4)
  have hW : 0 < W := by cases outer; exact hw 4; exact hw 3
  have hH : 0 < H := by cases outer; exact hw 3; exact hw 4
  let φ := cornerFiberTrace repeated E W H (a ^ 2) (A ^ 2) (b ^ 2) (B ^ 2)
  have e (z : ℝ) :
      (∫ t in (0 : ℝ)..w 3, ∫ u in (0 : ℝ)..w 4,
        cornerTraceInCpOrder P mirror outer repeated a A b B (cornerSplit w z t u)) =
      φ (cornerSplitCoef1 P w z) (cornerSplitCoef2 P w z) := by
    rw [corner_trace_box hm he mirror outer repeated ha hA hb hB w hw z]
    cases repeated
    · simp only [Bool.false_eq_true, ite_false, one_mul]
      rw [integral_photonFiber (n := 0) hE hW hH
        (pow_pos ha _) (pow_pos hA _) (pow_pos hb _) (pow_pos hB _) haA hbB]
      simp only [φ, cornerFiberTrace, cornerFiberDifference, cornerFiberNode,
        Bool.false_eq_true, ite_false, one_mul]
    · simp only [ite_true]
      rw [integral_mul_photonFiber (n := 0) hE hW hH
        (pow_pos ha _) (pow_pos hA _) (pow_pos hb _) (pow_pos hB _) haA hbB]
      simp only [φ, cornerFiberTrace, cornerFiberDifference, cornerFiberNode,
        ite_true, Bool.false_eq_true, ite_false, one_mul]
  unfold cornerMerged
  simp_rw [e]
  rw [corner_electron_midpoint P w φ (fun F G f g t => by
    unfold φ cornerFiberTrace cornerFiberDifference cornerFiberNode photonFiberValue
      factorialResolventPair massDividedDifference
    cases repeated <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring)]
  unfold φ cornerFiberTrace cornerPhotonDifference massDividedDifference
  cases repeated <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

private theorem cornerMerged_cornerPhotonTrace_eq {P : Params} (hm : P.m = 1) (he : P.e = 1)
    (mirror outer : Bool) {a b B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (hbB : b ^ 2 ≠ B ^ 2)
    (w : Fin 5 → ℝ) (hw : ∀ i, 0 < w i) :
    cornerMerged (cornerTraceInCpOrder P mirror outer false a a b B) w =
      cornerPhotonDifference P outer true w (a ^ 2) (b ^ 2) (B ^ 2) := by
  let E := gCE (w 0) (w 1) (w 2) (w 3) (w 4)
  let W := if outer then w 3 else w 4
  let H := if outer then w 4 else w 3
  have hE : 0 ≤ E := gCE_nonneg (hw 0) (hw 1) (hw 2) (hw 3) (hw 4)
  have hW : 0 < W := by cases outer; exact hw 4; exact hw 3
  have hH : 0 < H := by cases outer; exact hw 3; exact hw 4
  let φ := fun F G => cornerFiberDifference true F G E W H (a ^ 2) (b ^ 2) (B ^ 2)
  have e (z : ℝ) :
      (∫ t in (0 : ℝ)..w 3, ∫ u in (0 : ℝ)..w 4,
        cornerTraceInCpOrder P mirror outer false a a b B (cornerSplit w z t u)) =
      φ (cornerSplitCoef1 P w z) (cornerSplitCoef2 P w z) := by
    rw [corner_trace_box hm he mirror outer false ha ha hb hB w hw z]
    simp only [Bool.false_eq_true, ite_false, one_mul]
    rw [integral_photonFiber_eq (n := 0) hE hW hH (pow_pos ha _) (pow_pos hb _) (pow_pos hB _) hbB]
    unfold φ cornerFiberDifference cornerFiberNode massDividedDifference
    simp only [ite_true]
  unfold cornerMerged
  simp_rw [e]
  rw [corner_electron_midpoint P w φ (fun F G f g t => by
    unfold φ cornerFiberDifference cornerFiberNode photonFiberValue
      factorialResolventPair massDividedDifference
    ring)]
  rfl

noncomputable def cornerPhotonPF (P : Params) (outer : Bool) (w : Fin 5 → ℝ)
    (a b c : ℝ) : ℝ :=
  let f := fun x => cornerPhotonDifference P outer false w x a b
  let r := fun x => cornerPhotonDifference P outer true w x a b
  bubCoefC a b c * f c + bubCoefA a b c * f a + bubCoefB a b c * f b +
    bubCoefA2 a c * r a + bubCoefB2 b c * r b

private theorem integral_corner_massDividedDifference {u v : (Fin 4 → ℝ) → ℝ}
    (hu : IntegrableOn u (simplexSet 4)) (hv : IntegrableOn v (simplexSet 4))
    (a b : ℝ) :
    IntegrableOn (fun x => massDividedDifference a b (u x) (v x)) (simplexSet 4) ∧
    massDividedDifference a b (∫ x in simplexSet 4, u x) (∫ x in simplexSet 4, v x) =
      ∫ x in simplexSet 4, massDividedDifference a b (u x) (v x) := by
  unfold massDividedDifference
  exact ⟨(hu.sub hv).div_const _, by rw [integral_div, integral_sub hu hv]⟩

/-- The actual corner transverse trace after merging both photon pairs.
The result holds for both dressed placements, away from the two spectral
coincidences. Integrability is for the combined five-term integrand. -/
theorem kerT_corner_im_eq_integral_cornerPhotonPF {P : Params} (hm : P.m = 1) (he : P.e = 1)
    (mirror outer : Bool) {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : p ^ 2 ≠ T) (hqT : q ^ 2 ≠ T) :
    let f := fun x => cornerPhotonPF P outer (simplexPoint x) (p ^ 2) (q ^ 2) T
    IntegrableOn f (simplexSet 4) ∧
      (q ^ 2 - p ^ 2) ^ 2 * (kerT (cornerClass mirror) P (cornerSlot mirror outer) p q T).im =
        ∫ x in simplexSet 4, f x := by
  intro f
  let s := cornerSlot mirror outer
  let M := √T
  have hM : 0 < M := Real.sqrt_pos.2 hT
  have hM2 : M ^ 2 = T := Real.sq_sqrt hT.le
  have hq := hp.trans hpq
  have hab : p ^ 2 ≠ q ^ 2 := (pow_lt_pow_left₀ hpq hp.le (by decide)).ne
  have hac : p ^ 2 ≠ M ^ 2 := hM2.symm ▸ hpT
  have hbc : q ^ 2 ≠ M ^ 2 := hM2.symm ▸ hqT
  let a := p ^ 2
  let b := q ^ 2
  let c := M ^ 2
  let D := massDividedDifference
  let J := fun (rep : Bool) (m n : ℝ) (x : Fin 4 → ℝ) =>
    cornerMerged (cornerTraceInCpOrder P mirror outer rep m n p q) (simplexPoint x)
  have hJ (rep : Bool) {m n : ℝ} (hm' : 0 < m) (hn' : 0 < n) :=
    integral_simplex_cornerSplit
      (integrableOn_cornerTraceInCpOrder hm he mirror outer rep hm' hn' hp hq)
  let u := J false p q
  let v := J false q q
  let w := J false M q
  let r := J true p q
  let S := fun x => D a c (u x) (w x)
  let B := fun x => D b c (v x) (w x)
  let SS := fun x => D a c (r x) (S x)
  let SB := fun x => D a b (S x) (B x)
  let SSB := fun x => D a b (SS x) (SB x)
  let K := fun x => S x - a * SS x - b * (SB x - a * SSB x)
  have hS := integral_corner_massDividedDifference (hJ false hp hq).1 (hJ false hM hq).1 a c
  have hB := integral_corner_massDividedDifference (hJ false hq hq).1 (hJ false hM hq).1 b c
  have hSS := integral_corner_massDividedDifference (hJ true hp hq).1 hS.1 a c
  have hSB := integral_corner_massDividedDifference hS.1 hB.1 a b
  have hSSB := integral_corner_massDividedDifference hSS.1 hSB.1 a b
  have hG := hSB.1.sub (hSSB.1.const_mul a)
  have hK : IntegrableOn K (simplexSet 4) :=
    (hS.1.sub (hSS.1.const_mul a)).sub (hG.const_mul b)
  have eK : (kerT (cornerClass mirror) P s p q T).im = ∫ x in simplexSet 4, K x := by
    rw [kerT_corner_im_eq_four_terms hm he mirror outer hp hpq hT hpT hqT]
    unfold groupedParamFourTerms
    dsimp only
    have e₀ (t : ℝ) :
        groupedParam (cornerClass mirror) P s (cornerTraceF P mirror)
          (cornerTraceG P mirror) (slotMa s t p) (slotMA s t q)
          (slotMb s t p) (slotMB s t q) Fin.elim0 =
          cornerPhotonTrace P mirror outer false t q p q := by
      cases mirror <;> cases outer <;> rfl
    have e₁ :
        groupedParamRepeat (cornerClass mirror) P s (cornerTraceF P mirror)
          (cornerTraceG P mirror) (slotMa s p p) (slotMA s p q)
          (slotMb s p p) (slotMB s p q) Fin.elim0 =
          cornerPhotonTrace P mirror outer true p q p q := by
      cases mirror <;> cases outer <;> rfl
    change _ = ∫ x in simplexSet 4, K x
    rw [e₀ p, e₀ q, e₀ M, e₁]
    rw [integral_cornerPhotonTrace P mirror outer false p q p q,
      integral_cornerPhotonTrace P mirror outer false q q p q,
      integral_cornerPhotonTrace P mirror outer false M q p q,
      integral_cornerPhotonTrace P mirror outer true p q p q]
    rw [(hJ false hp hq).2, (hJ false hM hq).2, (hJ false hq hq).2, (hJ true hp hq).2]
    rw [hS.2, hB.2, hSS.2, hSB.2, hSSB.2]
    symm
    calc
      (∫ x in simplexSet 4, K x) =
          (∫ x in simplexSet 4, S x - a * SS x) -
            ∫ x in simplexSet 4, b * (SB x - a * SSB x) :=
        integral_sub (hS.1.sub (hSS.1.const_mul a)) (hG.const_mul b)
      _ = (∫ x in simplexSet 4, S x) - a * (∫ x in simplexSet 4, SS x) -
          b * ((∫ x in simplexSet 4, SB x) - a * (∫ x in simplexSet 4, SSB x)) := by
        rw [integral_sub (f := S) (g := fun x => a * SS x) hS.1 (hSS.1.const_mul a),
          integral_const_mul, integral_const_mul,
          integral_sub (f := SB) (g := fun x => a * SSB x) hSB.1 (hSSB.1.const_mul a),
          integral_const_mul]
  have hae : (fun x => (b - a) ^ 2 * K x) =ᵐ[volume.restrict (simplexSet 4)] f := by
    filter_upwards [ae_simplexPoint_pos (by decide : 0 < 4)] with x hx
    let z := simplexPoint x
    let F := fun m => cornerPhotonDifference P outer false z m a b
    let R := fun m => cornerPhotonDifference P outer true z m a b
    have eu : u x = D a b (F a) (F b) :=
      cornerMerged_cornerPhotonTrace_of_ne hm he mirror outer false hp hq hp hq hab hab z hx
    have ev : v x = R b :=
      cornerMerged_cornerPhotonTrace_eq hm he mirror outer hq hp hq hab z hx
    have ew : w x = D c b (F c) (F b) :=
      cornerMerged_cornerPhotonTrace_of_ne hm he mirror outer false hM hq hp hq hbc.symm hab z hx
    have er : r x = D a b (R a) (D a b (F a) (F b)) :=
      cornerMerged_cornerPhotonTrace_of_ne hm he mirror outer true hp hq hp hq hab hab z hx
    dsimp only [K, S, B, SS, SB, SSB]
    rw [eu, ev, ew, er]
    change _ = cornerPhotonPF P outer z a b T
    rw [← hM2]
    exact photonPair_four_terms_eq_partialFractions hab hac hbc (F a) (F b) (F c) (R a) (R b)
  refine ⟨(hK.const_mul _).congr hae, ?_⟩
  rw [eK, ← integral_const_mul, integral_congr_ae hae]

open QED.TwoLoop.MassScaling QED.ChainProof.SetCRegDisp
open Filter Topology

/-- Both corner placements in the normalized real kernel, in electron-mass
units and with the fixed-regulator trace integrals already merged. -/
theorem uBDT_corner_eq_integral_cornerPhotonPF (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    (mirror outer : Bool) {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if mirror then (if outer then 4 else 5) else (if outer then 9 else 8)
    let a := p / P.m
    let b := q / P.m
    let N := { massScale (1 / P.m) { P with e := 1 } with mγ := a, Λ := b }
    let f := fun x => π ^ 4 / (4 * (b ^ 2 - a ^ 2)) *
      cornerPhotonPF N outer (simplexPoint x) (a ^ 2) (b ^ 2) T
    IntegrableOn f (simplexSet 4) ∧
      64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P i p q T).re =
        ∫ x in simplexSet 4, f x := by
  intro i a b N f
  have hq := hp.trans hpq
  have hpa : 0 < a := div_pos hp hm
  have hpab : a < b := div_lt_div_of_pos_right hpq hm
  have hgap : b ^ 2 - a ^ 2 ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_pow_left₀ hpab hpa.le two_ne_zero).ne.symm
  let N₀ := massScale (1 / P.m) { P with e := 1 }
  have hNm : N₀.m = 1 := by change (1 / P.m) * P.m = 1; field_simp
  have hNe : N₀.e = 1 := rfl
  have hC : repBClass i = cornerClass mirror := by
    cases mirror <;> cases outer <;> rfl
  have hS : repBSlot i = cornerSlot mirror outer := by
    cases mirror <;> cases outer <;> rfl
  obtain ⟨hI, hEq⟩ :=
    kerT_corner_im_eq_integral_cornerPhotonPF (P := N) hNm hNe mirror outer hpa hpab hT hpT hqT
  refine ⟨hI.const_mul _, ?_⟩
  rw [uBDT_normalized_real_of_ne_X P hm he i (by rw [hC]; cases mirror <;> decide) hp hq hT]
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


/-- The five poles give the dressed photon and its derivative at the positive affine argument. -/
theorem cornerPhotonPF_eq_vpPhotonT (P : Params) (outer : Bool)
    {p q T : ℝ} (hp : 0 < p) (hq : 0 < q) (hT : 0 ≤ T)
    (hab : p ^ 2 ≠ q ^ 2) (hac : p ^ 2 ≠ T) (hbc : q ^ 2 ≠ T)
    {w : Fin 5 → ℝ} (hw : ∀ i, 0 < w i) :
    let E := gCE (w 0) (w 1) (w 2) (w 3) (w 4)
    let W := if outer then w 3 else w 4
    let H := if outer then w 4 else w 3
    let F := cornerSplitCoef1 P w (w 0 / 2)
    let G := cornerSplitCoef2 P w (w 0 / 2)
    let R := vpPhotonT 1 p q T
    let L := fun μ => -(F / W ^ 2) * deriv R ((E + μ * H) / W) -
      (G / W) * R ((E + μ * H) / W)
    cornerPhotonPF P outer w (p ^ 2) (q ^ 2) T =
      w 0 * massDividedDifference (p ^ 2) (q ^ 2) (L (p ^ 2)) (L (q ^ 2)) := by
  intro E W H F G R L
  let a := p ^ 2
  let b := q ^ 2
  let f := cornerFiberNode false F G E W H
  let r := cornerFiberNode true F G E W H
  let S := fun μ => bubCoefC a b T * f T μ + bubCoefA a b T * f a μ +
    bubCoefB a b T * f b μ + bubCoefA2 a T * r a μ + bubCoefB2 b T * r b μ
  have hW : 0 < W := by cases outer; exact hw 4; exact hw 3
  have hH : 0 < H := by cases outer; exact hw 3; exact hw 4
  have hE : 0 ≤ E := gCE_nonneg (hw 0) (hw 1) (hw 2) (hw 3) (hw 4)
  have hS (μ : ℝ) (hμ : 0 < μ) : S μ = L μ := by
    have e := photonFiberValue_partialFractions_eq
      (add_pos_of_nonneg_of_pos hE (mul_pos hμ hH)) hW hT hab hac hbc F G
    change _ = L μ at e
    unfold S f r cornerFiberNode photonFiberValue
    simp only [Bool.false_eq_true, ite_false, ite_true, one_mul]
    simp only [show ∀ x : ℝ, E + x * W + μ * H = E + μ * H + x * W by intro x; ring]
    exact e
  calc
    _ = w 0 * massDividedDifference a b (S a) (S b) := by
      unfold cornerPhotonPF cornerPhotonDifference cornerFiberDifference massDividedDifference
      dsimp only [S, a, b, f, r, E, W, H, F, G]
      ring
    _ = _ := by rw [hS a (sq_pos_of_pos hp), hS b (sq_pos_of_pos hq)]

end QED.ChainProof.SetCUnitM

end
