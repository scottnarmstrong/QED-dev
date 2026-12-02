/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamWordData
import QED.ChainProof.SetDWardParamWordBounds
import QED.ChainProof.SetDWardParamOnShell

/-! # The regulator limits for every differentiated set (d) word -/

public section

open Complex Filter MvPolynomial
open scoped Topology
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint_mem_stdSimplex)
open QED.ChainProof.SetALinkV
open QED.ChainProof.SetDNest
open QED.TwoLoop

namespace QED.ChainProof.SetDWard

/-- The regulator-dependent word after affine polynomial substitution. -/
@[expose] noncomputable def sdParamWordKernel (o : Bool) (g : Fin 3)
    (γ : Fin 3 → ℝ) (m M ε : ℝ) (p q v : Fin 4 → ℝ) (masked : Bool)
    (mode : Option Bool) (j : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ)
    (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  let α := sdParamAlpha o g
  let d := sdParamOffsets g p q
  let mass := sdParamMasses γ m M
  let P := sdParamWordPoly m M v masked g mode j rs
  let extra := if mode = some true then (lineDenom α d mass ε (j.natAdd 5) ℓ)⁻¹ else 1
  (loopParamEval (sdProductPoly α d P K) ℓ * ∏ i, (lineDenom α d mass ε i ℓ)⁻¹) * extra

/-- The same word's zero-regulator parametric value. A doubled line carries two parameters. -/
@[expose] noncomputable def sdParamWordValue (o : Bool) (g : Fin 3)
    (γ : Fin 3 → ℝ) (m M : ℝ) (p q v : Fin 4 → ℝ) (masked : Bool)
    (mode : Option Bool) (j : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ) : ℂ :=
  let α := sdParamAlpha o g
  let d := sdParamOffsets g p q
  let mass := sdParamMasses γ m M
  let P := sdParamWordPoly m M v masked g mode j rs
  if mode = some true then
    let a := sdParamRepeat α j
    let s := sdParamRepeat d j
    pvL a s (sdParamRepeat mass j) (sdProductPoly a s (Fin.snoc P 1) K)
  else pvL α d mass (sdProductPoly α d P K)

private theorem sd_productPoly_repeat_one (a : Fin 9 → Fin 3 → ℝ) (p : Fin 9 → Fin 4 → ℝ)
    (P : Fin 9 → MvPolynomial (Fin 4) ℂ) (K : ℂ) (j : Fin 4) :
    sdProductPoly (sdParamRepeat a j) (sdParamRepeat p j) (Fin.snoc P 1) K =
      sdProductPoly a p P K := by
  unfold sdProductPoly
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, map_one, mul_one]
  congr 1

private theorem sd_repeated_alpha (o : Bool) (g : Fin 3) (j : Fin 4) :
    (fun (i : Fin 10) (s : Fin 3) => (sdParamRepeat (sdParamRows o g) j i s : ℝ)) =
      sdParamRepeat (sdParamAlpha o g) j := by
  funext i s
  induction i using Fin.lastCases <;>
    simp only [sdParamRepeat, sdParamAlpha, Fin.snoc_castSucc, Fin.snoc_last]

private theorem sd_repeated_span (o : Bool) (g : Fin 3) (j : Fin 4) (y : Fin 3 → ℝ)
    (h : ∀ i, ∑ s, sdParamRepeat (sdParamAlpha o g) j i s * y s = 0) : y = 0 := by
  apply sd_paramAlpha_span o g y
  intro i
  simpa only [sdParamRepeat, Fin.snoc_castSucc] using h i.castSucc

private theorem sd_paramWord_nine (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ)
    (m M b : ℝ) (p' p v : Fin 4 → ℝ) (masked : Bool) (mode : Option Bool)
    (j : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ)
    (hne : mode ≠ some true)
    (hsum : (∑ i, sdParamWordDegree masked g mode j i) + 12 < 2 * (8 + 1))
    (hcrit : BasisCrit (sdWardRows o) (fun x => mergeE (sdParamClass g)
      (fun i => 2 - sdParamWordDegree masked g mode j i) x * 3) 13)
    (hm : 0 < m) (hb : 0 < b) (hγ : ∀ i, b ≤ γ i ^ 2) (hM : b ≤ M ^ 2)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) :
    (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3
      (sdParamWordKernel o g γ m M ε p (p' - p) v masked mode j rs K)) ∧
    Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3
      (sdParamWordKernel o g γ m M ε p (p' - p) v masked mode j rs K))
      (𝓝[>] 0) (𝓝 (sdParamWordValue o g γ m M p (p' - p) v masked mode j rs K)) := by
  have hc : 0 < min (m ^ 2) b / 8 := by positivity
  have hh := sd_factorizedWord_limit_and_integrable (n := 8) (sdParamRows o g)
    (sdWardRows o) (sdParamClass g) (sd_paramRows_class o g)
    (sdParamOffsets g p (p' - p)) (sdParamMasses γ m M)
    (sdParamWordPoly m M v masked g mode j rs) K (sdParamWordDegree masked g mode j)
    (sd_paramWordPoly_degree m M v masked g mode j rs)
    (sd_paramWordDegree_le_two masked g mode j) hsum hcrit (sd_paramAlpha_span o g) hc
    (fun x hx hU => sd_paramWord_gap_onShell o g γ m M b p' p hm hb hγ hM hp' hp hq _
      (simplexPoint_mem_stdSimplex hx).1 (simplexPoint_mem_stdSimplex hx).2 hU)
  have he (ε : ℝ) : sdParamWordKernel o g γ m M ε p (p' - p) v masked mode j rs K =
      fun ℓ => loopParamEval (sdProductPoly (sdParamAlpha o g) (sdParamOffsets g p (p' - p))
        (sdParamWordPoly m M v masked g mode j rs) K) ℓ *
        ∏ i, (lineDenom (sdParamAlpha o g) (sdParamOffsets g p (p' - p))
          (sdParamMasses γ m M) ε i ℓ)⁻¹ := by
    funext ℓ
    simp only [sdParamWordKernel, hne, ↓reduceIte, mul_one]
  simp only [he, sdParamWordValue, hne, ↓reduceIte]
  exact hh

private theorem sd_paramWord_ten (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ)
    (m M b : ℝ) (p' p v : Fin 4 → ℝ) (masked : Bool)
    (j : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ)
    (hm : 0 < m) (hb : 0 < b) (hγ : ∀ i, b ≤ γ i ^ 2) (hM : b ≤ M ^ 2)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) :
    (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3
      (sdParamWordKernel o g γ m M ε p (p' - p) v masked (some true) j rs K)) ∧
    Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3
      (sdParamWordKernel o g γ m M ε p (p' - p) v masked (some true) j rs K))
      (𝓝[>] 0) (𝓝 (sdParamWordValue o g γ m M p (p' - p) v masked (some true) j rs K)) := by
  have hc : 0 < min (m ^ 2) b / 8 := by positivity
  let A := sdParamRepeat (sdParamAlpha o g) j
  let S := sdParamRepeat (sdParamOffsets g p (p' - p)) j
  let B := sdParamRepeat (sdParamMasses γ m M) j
  let P := sdParamWordPoly m M v masked g (some true) j rs
  let d := sdParamWordDegree masked g (some true) j
  let R : Fin 10 → MvPolynomial (Fin 4) ℂ := Fin.snoc P 1
  let d' : Fin 10 → ℕ := Fin.snoc d 0
  have hd (i : Fin 10) : (R i).totalDegree ≤ d' i := by
    induction i using Fin.lastCases with
    | last => simp only [R, d', Fin.snoc_last, totalDegree_one, le_refl]
    | cast i =>
      simp only [R, d', Fin.snoc_castSucc, P, d]
      exact sd_paramWordPoly_degree _ _ _ _ _ _ _ _ _
  have hd₂ (i : Fin 10) : d' i ≤ 2 := by
    induction i using Fin.lastCases with
    | last => simp only [d', Fin.snoc_last, Nat.zero_le]
    | cast i =>
      simp only [d', Fin.snoc_castSucc, d]
      exact sd_paramWordDegree_le_two _ _ _ _ _
  have hspan : ∀ y : Fin 3 → ℝ,
      (∀ i, ∑ s, (sdParamRepeat (sdParamRows o g) j i s : ℝ) * y s = 0) → y = 0 := by
    intro y hy
    apply sd_repeated_span o g j y
    intro i
    have ha (s : Fin 3) := congrFun (congrFun (sd_repeated_alpha o g j) i) s
    exact (by simpa only [ha] using hy i)
  have hh := sd_factorizedWord_limit_and_integrable (n := 9)
    (sdParamRepeat (sdParamRows o g) j) (sdWardRows o) (sdParamRepeat (sdParamClass g) j)
    (sd_paramRepeatedRows_class o g j) S B R K d' hd hd₂
    (sd_paramWordDegree_den_total masked g j) (sd_paramBasis_wordDenominator o masked g j)
    hspan hc (fun x hx hU => by
      change symanzikU (fun i s => (sdParamRepeat (sdParamRows o g) j i s : ℝ)) _ ≠ 0 at hU
      rw [sd_repeated_alpha] at hU ⊢
      exact sd_paramRepeatedWord_gap_onShell o g j γ m M b p' p hm hb hγ hM hp' hp hq _
        (simplexPoint_mem_stdSimplex hx).1 (simplexPoint_mem_stdSimplex hx).2 hU)
  have he (ε : ℝ) :
      (fun ℓ => loopParamEval (sdProductPoly A S (Fin.snoc P 1) K) ℓ *
        ∏ i, (lineDenom A S B ε i ℓ)⁻¹) =
      sdParamWordKernel o g γ m M ε p (p' - p) v masked (some true) j rs K := by
    funext ℓ
    dsimp only [A, S, B, P]
    rw [sd_productPoly_repeat_one, sd_paramRepeat_prod_inv]
    simp only [sdParamWordKernel, ↓reduceIte, mul_assoc]
  dsimp only at hh
  rw [sd_repeated_alpha] at hh
  constructor
  · intro ε hε
    rw [← he]
    exact hh.1 ε hε
  · simp only [← he, sdParamWordValue, ↓reduceIte]
    exact hh.2

/-- Every scalar differentiated word and every scalar remainder word has a genuine
positive-regulator integral and converges to the corresponding explicit Feynman value. -/
theorem sd_paramWord_integrable_and_limit (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ)
    (m M b : ℝ) (p' p v : Fin 4 → ℝ) (masked : Bool) (mode : Option Bool) (j : Fin 4)
    (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ) (hmask : mode = none → masked = true)
    (hm : 0 < m) (hb : 0 < b) (hγ : ∀ i, b ≤ γ i ^ 2) (hM : b ≤ M ^ 2)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) :
    (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3
      (sdParamWordKernel o g γ m M ε p (p' - p) v masked mode j rs K)) ∧
    Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3
      (sdParamWordKernel o g γ m M ε p (p' - p) v masked mode j rs K))
      (𝓝[>] 0) (𝓝 (sdParamWordValue o g γ m M p (p' - p) v masked mode j rs K)) := by
  cases mode with
  | none =>
    have h := hmask rfl
    subst masked
    exact sd_paramWord_nine o g γ m M b p' p v true none j rs K (by decide)
      (sd_paramWordDegree_current_total g j) (sd_paramBasis_wordCurrent o g j)
      hm hb hγ hM hp' hp hq
  | some bump =>
    cases bump
    · exact sd_paramWord_nine o g γ m M b p' p v masked (some false) j rs K (by decide)
        (sd_paramWordDegree_num_total masked g j) (sd_paramBasis_wordNumerator o masked g j)
        hm hb hγ hM hp' hp hq
    · exact sd_paramWord_ten o g γ m M b p' p v masked j rs K hm hb hγ hM hp' hp hq

end QED.ChainProof.SetDWard

end
