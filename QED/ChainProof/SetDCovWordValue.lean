/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDCovNumerator
public import QED.ChainProof.SetDCovIntegrable
public import QED.ChainProof.SetDCovTransport
import QED.ChainProof.SetDWardParamWordBounds
import QED.ChainProof.SetDWardParamOnShell

/-! # Covariance of one summed parametric word at fixed photon masses -/

public section

open Complex Matrix MeasureTheory MvPolynomial
open QED.ChainProof.SetDNest QED.ChainProof.SetDWard
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)
open QED.TwoLoop.LimitCovariance
open QED.Dirac (gamma)

namespace QED.ChainProof.SetDCov

variable {L : Matrix (Fin 4) (Fin 4) ℝ} {S T : SetDSpinMatrix}

private theorem repeated_alpha_cov (o : Bool) (g : Fin 3) (j : Fin 4) :
    (fun (i : Fin 10) (s : Fin 3) => (sdParamRepeat (sdParamRows o g) j i s : ℝ)) =
      sdParamRepeat (sdParamAlpha o g) j := by
  funext i s
  induction i using Fin.lastCases <;>
    simp only [sdParamRepeat, sdParamAlpha, Fin.snoc_castSucc, Fin.snoc_last]

private theorem repeated_span_cov (o : Bool) (g : Fin 3) (j : Fin 4) (y : Fin 3 → ℝ)
    (h : ∀ i, ∑ s, sdParamRepeat (sdParamAlpha o g) j i s * y s = 0) : y = 0 := by
  apply sd_paramAlpha_span o g y
  intro i
  simpa only [sdParamRepeat, Fin.snoc_castSucc] using h i.castSucc

private theorem repeat_map_cov {A B : Type*} (f : A → B) (v : Fin 9 → A) (j : Fin 4) :
    sdParamRepeat (fun i => f (v i)) j = fun i => f (sdParamRepeat v j i) := by
  funext i
  induction i using Fin.lastCases <;>
    simp only [sdParamRepeat, Fin.snoc_castSucc, Fin.snoc_last]

private theorem productPoly_repeat_cov (a : Fin 9 → Fin 3 → ℝ) (p : Fin 9 → Fin 4 → ℝ)
    (P : Fin 9 → MvPolynomial (Fin 4) ℂ) (c : ℂ) (j : Fin 4) :
    sdProductPoly (sdParamRepeat a j) (sdParamRepeat p j) (Fin.snoc P 1) c =
      sdProductPoly a p P c := by
  unfold sdProductPoly
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, map_one, mul_one]
  congr 1

private theorem sdCovAtom_degree (o : Bool) (g : Fin 3) (m M : ℝ)
    (p q : Fin 4 → ℝ) (bump : Bool) (j μ ρ α β : Fin 4) (s : Fin 3 → Bool)
    (u : Fin 3 → Fin 4) (a : SdOpenSpin) (b : SdClosedSpin) :
    (sdCovAtom o g m M p q bump j μ ρ α β s u a b).totalDegree ≤
      ∑ i, sdParamWordDegree false g (some bump) j i := by
  exact sd_productPoly_degree_le _ _ _ _ _
    (sd_paramWordPoly_degree m M (sdRaisedDirection ρ) false g (some bump) j (sdParamSpinPairs a b))

private theorem sdCovNumerator_degree (o : Bool) (g : Fin 3) (m M : ℝ)
    (p q : Fin 4 → ℝ) (bump : Bool) (j μ ρ α β : Fin 4) (s : Fin 3 → Bool) :
    (sdCovNumerator o g m M p q bump j μ ρ α β s).totalDegree ≤
      ∑ i, sdParamWordDegree false g (some bump) j i := by
  unfold sdCovNumerator
  exact totalDegree_finsetSum_le fun u _ => totalDegree_finsetSum_le fun a _ =>
    totalDegree_finsetSum_le fun b _ => sdCovAtom_degree o g m M p q bump j μ ρ α β s u a b

private theorem sdCovAtom_integrable_nine (o : Bool) (g : Fin 3) (m M b : ℝ)
    (p' p : Fin 4 → ℝ) (j μ ρ α β : Fin 4) (s : Fin 3 → Bool) (γ : Fin 3 → ℝ)
    (u : Fin 3 → Fin 4) (x : SdOpenSpin) (y : SdClosedSpin)
    (hm : 0 < m) (hb : 0 < b) (hγ : ∀ i, b ≤ γ i ^ 2) (hM : b ≤ M ^ 2)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) :
    Integrable (fun z : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      euclNumeratorKernelLoopParam (sdParamAlpha o g) (sdParamOffsets g p (p' - p))
        (sdParamMasses γ m M) (sdCovAtom o g m M p (p' - p) false j μ ρ α β s u x y) 0 z.1 z.2)
      ((volume.restrict (simplexSet 8)).prod volume) := by
  have hc : 0 < min (m ^ 2) b / 8 := by positivity
  exact sd_cov_integrable_factorized (n := 8) (sdParamRows o g)
    (sdWardRows o) (sdParamClass g) (sd_paramRows_class o g)
    (sdParamOffsets g p (p' - p)) (sdParamMasses γ m M)
    _ _ (sdParamWordDegree false g (some false) j)
    (sd_paramWordPoly_degree m M (sdRaisedDirection ρ) false g (some false) j
      (sdParamSpinPairs x y))
    (sd_paramWordDegree_le_two false g (some false) j)
    (sd_paramBasis_wordNumerator o false g j) (sd_paramAlpha_span o g) hc
    (fun z hz hU => sd_paramWord_gap_onShell o g γ m M b p' p hm hb hγ hM hp' hp hq _
      (simplexPoint_mem_stdSimplex hz).1 (simplexPoint_mem_stdSimplex hz).2 hU)

private theorem sdCovAtom_integrable_ten (o : Bool) (g : Fin 3) (m M b : ℝ)
    (p' p : Fin 4 → ℝ) (j μ ρ α β : Fin 4) (s : Fin 3 → Bool) (γ : Fin 3 → ℝ)
    (u : Fin 3 → Fin 4) (x : SdOpenSpin) (y : SdClosedSpin)
    (hm : 0 < m) (hb : 0 < b) (hγ : ∀ i, b ≤ γ i ^ 2) (hM : b ≤ M ^ 2)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) :
    Integrable (fun z : (Fin 9 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      euclNumeratorKernelLoopParam (sdParamRepeat (sdParamAlpha o g) j)
        (sdParamRepeat (sdParamOffsets g p (p' - p)) j) (sdParamRepeat (sdParamMasses γ m M) j)
        (sdCovAtom o g m M p (p' - p) true j μ ρ α β s u x y) 0 z.1 z.2)
      ((volume.restrict (simplexSet 9)).prod volume) := by
  have hc : 0 < min (m ^ 2) b / 8 := by positivity
  let R := sdParamWordPoly m M (sdRaisedDirection ρ) false g (some true) j (sdParamSpinPairs x y)
  let d := sdParamWordDegree false g (some true) j
  let c := (∏ i, sdParamPhotonFactor u i (s i)) *
    sdParamSpinCoeff (fun i => gamma (u i)) (sdParamGammas o g u (gamma μ)) α β x y
  let R₁ : Fin 10 → MvPolynomial (Fin 4) ℂ := Fin.snoc R 1
  let d₁ : Fin 10 → ℕ := Fin.snoc d 0
  have hd (i : Fin 10) : (R₁ i).totalDegree ≤ d₁ i := by
    induction i using Fin.lastCases with
    | last => simp only [R₁, d₁, Fin.snoc_last, totalDegree_one, le_refl]
    | cast i =>
      simp only [R₁, d₁, Fin.snoc_castSucc, R, d]
      exact sd_paramWordPoly_degree _ _ _ _ _ _ _ _ _
  have hd₂ (i : Fin 10) : d₁ i ≤ 2 := by
    induction i using Fin.lastCases with
    | last => simp only [d₁, Fin.snoc_last, Nat.zero_le]
    | cast i =>
      simp only [d₁, Fin.snoc_castSucc, d]
      exact sd_paramWordDegree_le_two _ _ _ _ _
  have hspan : ∀ t : Fin 3 → ℝ,
      (∀ i, ∑ s, (sdParamRepeat (sdParamRows o g) j i s : ℝ) * t s = 0) → t = 0 := by
    intro t ht
    apply repeated_span_cov o g j t
    intro i
    have he (k : Fin 3) := congrFun (congrFun (repeated_alpha_cov o g j) i) k
    simpa only [he] using ht i
  have h := sd_cov_integrable_factorized (n := 9)
    (sdParamRepeat (sdParamRows o g) j) (sdWardRows o) (sdParamRepeat (sdParamClass g) j)
    (sd_paramRepeatedRows_class o g j)
    (sdParamRepeat (sdParamOffsets g p (p' - p)) j) (sdParamRepeat (sdParamMasses γ m M) j)
    R₁ c d₁ hd hd₂ (sd_paramBasis_wordDenominator o false g j)
    hspan hc (fun z hz hU => by
      change symanzikU (fun i k => (sdParamRepeat (sdParamRows o g) j i k : ℝ)) _ ≠ 0 at hU
      rw [repeated_alpha_cov] at hU ⊢
      exact sd_paramRepeatedWord_gap_onShell o g j γ m M b p' p hm hb hγ hM hp' hp hq _
        (simplexPoint_mem_stdSimplex hz).1 (simplexPoint_mem_stdSimplex hz).2 hU)
  dsimp only at h
  rw [repeated_alpha_cov, productPoly_repeat_cov] at h
  exact h

private theorem sdCov_sum_atoms {n : ℕ} (a : Fin (n + 1) → Fin 3 → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (M : Fin (n + 1) → ℝ)
    (R : (Fin 3 → Fin 4) → SdOpenSpin → SdClosedSpin → MvPolynomial (Fin 3 × Fin 4) ℂ)
    (hi : ∀ u x y, Integrable (fun z : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      euclNumeratorKernelLoopParam a p M (R u x y) 0 z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume)) :
    Integrable (fun z : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      euclNumeratorKernelLoopParam a p M (∑ u, ∑ x, ∑ y, R u x y) 0 z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume) ∧
    pvL a p M (∑ u, ∑ x, ∑ y, R u x y) = ∑ u, ∑ x, ∑ y, pvL a p M (R u x y) := by
  have hy (u x) := integrable_euclNumerator_sum_cov a p M Finset.univ (R u x)
    (fun y _ => hi u x y)
  have hx (u) := integrable_euclNumerator_sum_cov a p M Finset.univ (fun x => ∑ y, R u x y)
    (fun x _ => hy u x)
  refine ⟨integrable_euclNumerator_sum_cov a p M Finset.univ _ (fun u _ => hx u), ?_⟩
  rw [pvL_finsetSum_cov a p M _ _ (fun u _ => hx u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pvL_finsetSum_cov a p M _ _ (fun x _ => hy u x)]
  exact Finset.sum_congr rfl fun x _ => pvL_finsetSum_cov a p M _ _ (fun y _ => hi u x y)

/-- One ordering, gap, derivative slot, and photon assignment of the per-flavour value. -/
@[expose] noncomputable def sdCovWordValue (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m M : ℝ)
    (p q : Fin 4 → ℝ) (bump : Bool) (j : Fin 4) (s : Fin 3 → Bool) (μ ρ : Fin 4) :
    SetDSpinMatrix :=
  Matrix.of fun α β => ∑ u : Fin 3 → Fin 4, ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
    sdParamWordValue o g γ m M p q (sdRaisedDirection ρ) false (some bump) j
      (sdParamSpinPairs a b) ((∏ i, sdParamPhotonFactor u i (s i)) *
        sdParamSpinCoeff (fun i => gamma (u i)) (sdParamGammas o g u (gamma μ)) α β a b)

private theorem sdCovWordValue_parametric (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m M : ℝ)
    (p q : Fin 4 → ℝ) (bump : Bool) (j : Fin 4) (s : Fin 3 → Bool) (μ ρ α β : Fin 4) :
    sdCovWordValue o g γ m M p q bump j s μ ρ α β =
      if bump then
        ∑ u : Fin 3 → Fin 4, ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
          pvL (sdParamRepeat (sdParamAlpha o g) j) (sdParamRepeat (sdParamOffsets g p q) j)
            (sdParamRepeat (sdParamMasses γ m M) j) (sdCovAtom o g m M p q bump j μ ρ α β s u a b)
      else
        ∑ u : Fin 3 → Fin 4, ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
          pvL (sdParamAlpha o g) (sdParamOffsets g p q) (sdParamMasses γ m M)
            (sdCovAtom o g m M p q bump j μ ρ α β s u a b) := by
  cases bump <;>
    simp only [sdCovWordValue, Matrix.of_apply, sdParamWordValue, sdCovAtom, Bool.false_eq_true,
      Option.some.injEq, ite_false, ite_true, productPoly_repeat_cov]

/-- Lorentz covariance of a single parametric word, including its metric and spin sums. -/
theorem sdCovWordValue_map (hS : IsSpinLift L S T) (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ)
    (m M b : ℝ) (p' p : Fin 4 → ℝ) (bump : Bool) (j : Fin 4) (s : Fin 3 → Bool) (μ ρ : Fin 4)
    (hm : 0 < m) (hb : 0 < b) (hγ : ∀ i, b ≤ γ i ^ 2) (hM : b ≤ M ^ 2)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) :
    S * sdCovWordValue o g γ m M (L *ᵥ p) (L *ᵥ (p' - p)) bump j s μ ρ * T =
      ∑ a, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) •
        sdCovWordValue o g γ m M p (p' - p) bump j s a b := by
  let q := p' - p
  let U := sdParamOffsets g p q
  let U' := sdParamOffsets g (L *ᵥ p) (L *ᵥ q)
  have hU : U' = fun i => L *ᵥ U i := funext (sdCovParamOffsets_map g p q)
  have hU' : sdParamRepeat U' j = fun i => L *ᵥ sdParamRepeat U j i := by
    rw [hU, repeat_map_cov]
  have hdiff : L *ᵥ p' - L *ᵥ p = L *ᵥ q := (Matrix.mulVec_sub L p' p).symm
  have hpL : Minkowski.dot (L *ᵥ p) (L *ᵥ p) = -m ^ 2 := (hS.dot_mulVec p p).trans hp
  have hpL' : Minkowski.dot (L *ᵥ p') (L *ᵥ p') = -m ^ 2 := (hS.dot_mulVec p' p').trans hp'
  have hqL : 0 ≤ Minkowski.dot (L *ᵥ p' - L *ᵥ p) (L *ᵥ p' - L *ᵥ p) := by
    rw [hdiff, hS.dot_mulVec]
    exact hq
  have hc : 0 < min (m ^ 2) b / 8 := by positivity
  cases bump
  · let A := sdParamAlpha o g
    let B := sdParamMasses γ m M
    let R := sdCovNumerator o g m M p q false j
    let R' := sdCovNumerator o g m M (L *ᵥ p) (L *ᵥ q) false j
    have hi (a b α β : Fin 4) := sdCov_sum_atoms A U B
      (sdCovAtom o g m M p q false j a b α β s) (fun u x y =>
        sdCovAtom_integrable_nine o g m M _ p' p j a b α β s γ u x y hm hb hγ hM hp' hp hq)
    have hi' (a b α β : Fin 4) := sdCov_sum_atoms A U' B
      (sdCovAtom o g m M (L *ᵥ p) (L *ᵥ q) false j a b α β s) (fun u x y => by
        simpa only [hdiff] using (sdCovAtom_integrable_nine o g m M _ (L *ᵥ p') (L *ᵥ p)
          j a b α β s γ u x y hm hb hγ hM hpL' hpL hqL))
    have hgap (x) (hx : x ∈ simplexSet 8) (hAU : symanzikU A (simplexPoint x) ≠ 0) :
        0 < symanzikV A U B (simplexPoint x) :=
      hc.trans_le (sd_paramWord_gap_onShell o g γ m M _ p' p hm hb hγ hM hp' hp hq _
        (simplexPoint_mem_stdSimplex hx).1 (simplexPoint_mem_stdSimplex hx).2 hAU)
    have h₁ (a b : Fin 4) : Matrix.of (fun α β => pvL A U' B (R' a b α β s)) =
        sdCovWordValue o g γ m M (L *ᵥ p) (L *ᵥ q) false j s a b := by
      ext α β
      rw [Matrix.of_apply, sdCovWordValue_parametric]
      exact (hi' a b α β).2
    have h₂ (a b : Fin 4) : Matrix.of (fun α β => pvL A U B (R a b α β s)) =
        sdCovWordValue o g γ m M p q false j s a b := by
      ext α β
      rw [Matrix.of_apply, sdCovWordValue_parametric]
      exact (hi a b α β).2
    have H := pvL_bimatrix_map_cov A U B hS (fun a b α β => R' a b α β s)
      (fun a b α β => R a b α β s) (sd_paramAlpha_span o g) hgap _
      (sd_paramWordDegree_num_total false g j)
      (fun a b α β => sdCovNumerator_degree o g m M _ _ false j a b α β s)
      (fun a b α β => by rw [← hU]; exact (hi' a b α β).1)
      (fun a b α β => (hi a b α β).1)
      (fun k a b => sdCovNumerator_eval_map hS o g m M p q false j a b s k) μ ρ
    rw [← hU, h₁] at H
    simpa only [h₂] using H
  · let A := sdParamRepeat (sdParamAlpha o g) j
    let B := sdParamRepeat (sdParamMasses γ m M) j
    let R := sdCovNumerator o g m M p q true j
    let R' := sdCovNumerator o g m M (L *ᵥ p) (L *ᵥ q) true j
    have hi (a b α β : Fin 4) := sdCov_sum_atoms A (sdParamRepeat U j) B
      (sdCovAtom o g m M p q true j a b α β s) (fun u x y =>
        sdCovAtom_integrable_ten o g m M _ p' p j a b α β s γ u x y hm hb hγ hM hp' hp hq)
    have hi' (a b α β : Fin 4) := sdCov_sum_atoms A (sdParamRepeat U' j) B
      (sdCovAtom o g m M (L *ᵥ p) (L *ᵥ q) true j a b α β s) (fun u x y => by
        simpa only [hdiff] using (sdCovAtom_integrable_ten o g m M _ (L *ᵥ p') (L *ᵥ p)
          j a b α β s γ u x y hm hb hγ hM hpL' hpL hqL))
    have hgap (x) (hx : x ∈ simplexSet 9) (hAU : symanzikU A (simplexPoint x) ≠ 0) :
        0 < symanzikV A (sdParamRepeat U j) B (simplexPoint x) :=
      hc.trans_le (sd_paramRepeatedWord_gap_onShell o g j γ m M _ p' p hm hb hγ hM hp' hp hq _
        (simplexPoint_mem_stdSimplex hx).1 (simplexPoint_mem_stdSimplex hx).2 hAU)
    have h₁ (a b : Fin 4) :
        Matrix.of (fun α β => pvL A (sdParamRepeat U' j) B (R' a b α β s)) =
          sdCovWordValue o g γ m M (L *ᵥ p) (L *ᵥ q) true j s a b := by
      ext α β
      rw [Matrix.of_apply, sdCovWordValue_parametric]
      exact (hi' a b α β).2
    have h₂ (a b : Fin 4) :
        Matrix.of (fun α β => pvL A (sdParamRepeat U j) B (R a b α β s)) =
          sdCovWordValue o g γ m M p q true j s a b := by
      ext α β
      rw [Matrix.of_apply, sdCovWordValue_parametric]
      exact (hi a b α β).2
    have hd := sd_paramWordDegree_den_total false g j
    rw [Fin.sum_univ_castSucc] at hd
    simp only [Fin.snoc_castSucc, Fin.snoc_last, add_zero] at hd
    have H := pvL_bimatrix_map_cov A (sdParamRepeat U j) B hS (fun a b α β => R' a b α β s)
      (fun a b α β => R a b α β s) (repeated_span_cov o g j) hgap _ hd
      (fun a b α β => sdCovNumerator_degree o g m M _ _ true j a b α β s)
      (fun a b α β => by rw [← hU']; exact (hi' a b α β).1)
      (fun a b α β => (hi a b α β).1)
      (fun k a b => sdCovNumerator_eval_map hS o g m M p q true j a b s k) μ ρ
    rw [← hU', h₁] at H
    simpa only [h₂] using H

end QED.ChainProof.SetDCov

end
