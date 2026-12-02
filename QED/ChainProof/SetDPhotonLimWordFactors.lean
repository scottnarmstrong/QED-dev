/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimAffine
public import QED.ChainProof.SetDPhotonLimPatterns

/-! # The common six electron factors and the differentiated scalar factor -/

public section

open Complex Matrix MvPolynomial
open QED.ChainProof.SetDNest (sdRaisedDirection sd_slash_raisedDirection)
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint)
open QED.Integration.TwoLoop (mergeWeights)

namespace QED.ChainProof.SetDWard

/-- Kinematics and spin pairs of one scalar soft word. -/
structure SdSoftWord where
  o : Bool
  g : Fin 3
  j : Fin 4
  bump : Bool
  ρ : Fin 4
  m : ℝ
  M : ℝ
  rs : Fin 9 → Fin 4 × Fin 4

/-- One of the two open spin entries. -/
@[expose] def SdSoftWord.openPair (w : SdSoftWord) (i : Fin 2) : Fin 4 × Fin 4 :=
  w.rs ((i.natAdd 3).castAdd 4)

/-- One of the four closed spin entries. -/
@[expose] def SdSoftWord.closedPair (w : SdSoftWord) (i : Fin 4) : Fin 4 × Fin 4 :=
  w.rs (i.natAdd 5)

/-- The closed numerator derivative replaces the selected electron numerator. -/
@[expose] def SdSoftWord.isNumDeriv (w : SdSoftWord) (i : Fin 4) : Bool :=
  !w.bump && (i == w.j)

/-- The open rows in grouped coordinates. -/
@[expose] def sdSoftOpenRow (i : Fin 2) : Fin 8 := (i.natAdd 3).castAdd 3

/-- The constant part of each open electron numerator. -/
@[expose] noncomputable def sdSoftOpenConst (w : SdSoftWord) (z : Fin 8 → ℝ)
    (i : Fin 2) : ℂ :=
  sdSoftElectronConst w.m
    (w.m * (1 - sdSoftLineShift w.o z (sdSoftOpenRow i))) (w.openPair i).1 (w.openPair i).2

/-- The centered part of each open electron numerator. -/
@[expose] noncomputable def sdSoftOpenLinear (w : SdSoftWord) (ℓ : Fin 3 → Fin 4 → ℝ)
    (i : Fin 2) : ℂ :=
  sdSoftElectronLinear (sdSoftAlpha w.o (sdSoftOpenRow i))
    (w.openPair i).1 (w.openPair i).2 ℓ

/-- The constant part of each closed numerator, including the numerator derivative. -/
@[expose] noncomputable def sdSoftClosedConst (w : SdSoftWord) (z : Fin 8 → ℝ)
    (i : Fin 4) : ℂ :=
  if w.isNumDeriv i then -Dirac.gamma w.ρ (w.closedPair i).1 (w.closedPair i).2 else
    sdSoftElectronConst w.M (-w.m * sdSoftLineShift w.o z (sdClosedRow w.g i))
      (w.closedPair i).1 (w.closedPair i).2

/-- The centered part of each closed numerator. -/
@[expose] noncomputable def sdSoftClosedLinear (w : SdSoftWord) (ℓ : Fin 3 → Fin 4 → ℝ)
    (i : Fin 4) : ℂ :=
  if w.isNumDeriv i then 0 else
    sdSoftElectronLinear (sdSoftAlpha w.o (sdClosedRow w.g i))
      (w.closedPair i).1 (w.closedPair i).2 ℓ

/-- Scalar factor from differentiating a reciprocal denominator. -/
@[expose] noncomputable def sdSoftDotFactor (w : SdSoftWord) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  if w.bump then -2 * sdWickLine (sdSoftAlpha w.o (sdClosedRow w.g w.j)) ℓ w.ρ else 1

/-- Constant part of the six numerator entries and the extra derivative factor. -/
@[expose] noncomputable def sdSoftWordConst (w : SdSoftWord) (z : Fin 8 → ℝ) : Fin 7 → ℂ :=
  Fin.snoc (Fin.addCases (motive := fun _ => _) (sdSoftOpenConst w z) (sdSoftClosedConst w z))
    (if w.bump then 0 else 1)

/-- Centered part of the six numerator entries and the extra derivative factor. -/
@[expose] noncomputable def sdSoftWordLinear (w : SdSoftWord) (ℓ : Fin 3 → Fin 4 → ℝ) :
    Fin 7 → ℂ :=
  Fin.snoc (Fin.addCases (motive := fun _ => _) (sdSoftOpenLinear w ℓ) (sdSoftClosedLinear w ℓ))
    (if w.bump then -2 * sdWickLine (sdSoftAlpha w.o (sdClosedRow w.g w.j)) ℓ w.ρ else 0)

theorem sd_softWordLinear_neg (w : SdSoftWord) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 7) :
    sdSoftWordLinear w (-ℓ) i = -sdSoftWordLinear w ℓ i := by
  induction i using Fin.lastCases with
  | last =>
    simp only [sdSoftWordLinear, Fin.snoc_last, sd_wickLine_neg]
    cases w.bump <;> simp
  | cast i =>
    simp only [sdSoftWordLinear, Fin.snoc_castSucc]
    refine Fin.addCases (motive := fun i => _ = -Fin.addCases
      (motive := fun _ => _) (sdSoftOpenLinear w ℓ) (sdSoftClosedLinear w ℓ) i) ?_ ?_ i
    · intro k
      simp only [Fin.addCases_left, sdSoftOpenLinear, sd_softElectronLinear_neg]
    · intro k
      simp only [Fin.addCases_right, sdSoftClosedLinear, sd_softElectronLinear_neg]
      split <;> simp

private theorem sd_openRow_class (g : Fin 3) (i : Fin 2) :
    sdSoftClass g ((i.natAdd 3).castAdd 4) = sdSoftOpenRow i := by
  fin_cases i <;> rfl

private theorem sd_closedRow_class (g : Fin 3) (i : Fin 4) :
    sdSoftClass g (i.natAdd 5) = sdClosedRow g i := by
  exact Fin.addCases_right i

private theorem sd_softTime_openRow (i : Fin 2) : sdSoftTime (sdSoftOpenRow i) = 1 := by
  fin_cases i <;> rfl

private theorem sd_softTime_closedRow (g : Fin 3) (i : Fin 4) :
    sdSoftTime (sdClosedRow g i) = 0 := by
  fin_cases g <;> fin_cases i <;> rfl

/-- The evaluation of each grouped line, at the translated Wick loop tuple. -/
@[expose] noncomputable def sdSoftWordLine (w : SdSoftWord) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 9) (μ : Fin 4) : ℂ :=
  let r := sdSoftClass w.g i
  sdWickLine (sdSoftAlpha w.o r) ℓ μ +
    (if μ = 0 then ((w.m * (sdSoftTime r - sdSoftLineShift w.o z r) : ℝ) : ℂ) else 0)

theorem sd_softWordLine_prod (w : SdSoftWord) (hρ : w.ρ ≠ 0) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) :
    (∏ i : Fin 9, eval (sdSoftWordLine w z ℓ i)
      (sdParamWordPoly w.m w.M (sdRaisedDirection w.ρ) false w.g (some w.bump) w.j w.rs i)) =
      ∏ i : Fin 7, (sdSoftWordConst w z i + sdSoftWordLinear w ℓ i) := by
  have hopen (i : Fin 2) :
      eval (sdSoftWordLine w z ℓ ((i.natAdd 3).castAdd 4))
        (sdParamWordPoly w.m w.M (sdRaisedDirection w.ρ) false w.g (some w.bump) w.j
          w.rs ((i.natAdd 3).castAdd 4)) =
        sdSoftOpenConst w z i + sdSoftOpenLinear w ℓ i := by
    have hP : sdParamWordPoly w.m w.M (sdRaisedDirection w.ρ) false w.g (some w.bump) w.j
        w.rs ((i.natAdd 3).castAdd 4) = sdElectronPoly w.m (w.openPair i).1 (w.openPair i).2 := by
      fin_cases i <;> rfl
    have hl : sdSoftWordLine w z ℓ ((i.natAdd 3).castAdd 4) =
        fun μ => sdWickLine (sdSoftAlpha w.o (sdSoftOpenRow i)) ℓ μ +
          (if μ = 0 then ((w.m * (1 - sdSoftLineShift w.o z (sdSoftOpenRow i)) : ℝ) : ℂ)
            else 0) := by
      funext μ
      simp only [sdSoftWordLine, sd_openRow_class, sd_softTime_openRow]
    rw [hP, hl, sd_electronPoly_eval_soft, sdSoftOpenConst, sdSoftOpenLinear]
  have hclosed (i : Fin 4) :
      eval (sdSoftWordLine w z ℓ (i.natAdd 5))
        (sdParamWordPoly w.m w.M (sdRaisedDirection w.ρ) false w.g (some w.bump) w.j
          w.rs (i.natAdd 5)) =
        (sdSoftClosedConst w z i + sdSoftClosedLinear w ℓ i) *
          (if i = w.j then sdSoftDotFactor w ℓ else 1) := by
    have hl : sdSoftWordLine w z ℓ (i.natAdd 5) =
        fun μ => sdWickLine (sdSoftAlpha w.o (sdClosedRow w.g i)) ℓ μ +
          (if μ = 0 then ((-w.m * sdSoftLineShift w.o z (sdClosedRow w.g i) : ℝ) : ℂ)
            else 0) := by
      funext μ
      simp only [sdSoftWordLine, sd_closedRow_class, sd_softTime_closedRow, zero_sub,
        mul_neg, neg_mul]
    rw [hl]
    simp only [sdParamWordPoly, Fin.addCases_right]
    unfold sdParamSlotPoly sdUnchangedSlotPoly sdParamMask sdSoftClosedConst sdSoftClosedLinear
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    have hEval := sd_electronPoly_eval_soft w.M
      (-w.m * sdSoftLineShift w.o z (sdClosedRow w.g i)) (sdSoftAlpha w.o (sdClosedRow w.g i))
      (w.closedPair i).1 (w.closedPair i).2 ℓ
    have hDot := sd_eval_sdDotPoly_soft (sdSoftAlpha w.o (sdClosedRow w.g i))
      (-w.m * sdSoftLineShift w.o z (sdClosedRow w.g i)) ℓ w.ρ hρ
    by_cases h : i = w.j
    · subst i
      cases hb : w.bump
      · simp [hb, SdSoftWord.isNumDeriv, SdSoftWord.closedPair, sd_slash_raisedDirection,
          sdSoftDotFactor]
      · simp only [hb, ↓reduceIte, SdSoftWord.isNumDeriv, Bool.not_true, Bool.false_and,
          Bool.false_eq_true, sdSoftDotFactor, map_mul, eval_C]
        change _ * _ * eval _ (sdElectronPoly w.M (w.closedPair w.j).1 (w.closedPair w.j).2) = _
        rw [hDot, hEval]
        ring
    · simpa only [ite_eq_right h, SdSoftWord.isNumDeriv, beq_eq_false_iff_ne.mpr h,
        Bool.and_false, Bool.false_eq_true, ite_false, mul_one, SdSoftWord.closedPair] using hEval
  have hphot (i : Fin 3) :
      eval (sdSoftWordLine w z ℓ ((i.castAdd 2).castAdd 4))
        (sdParamWordPoly w.m w.M (sdRaisedDirection w.ρ) false w.g (some w.bump) w.j
          w.rs ((i.castAdd 2).castAdd 4)) = 1 := by
    fin_cases i <;> exact map_one _
  rw [Fin.prod_univ_add (a := 5) (b := 4), Fin.prod_univ_add (a := 3) (b := 2)]
  simp only [hopen, hphot, Finset.prod_const_one, one_mul, hclosed, Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [Fin.prod_univ_castSucc (n := 6)]
  simp only [sdSoftWordConst, sdSoftWordLinear, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Fin.prod_univ_add (a := 2) (b := 4)]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have hd : (if w.bump then 0 else 1) + (if w.bump then
      -2 * sdWickLine (sdSoftAlpha w.o (sdClosedRow w.g w.j)) ℓ w.ρ else 0) =
      sdSoftDotFactor w ℓ := by cases hb : w.bump <;> simp [sdSoftDotFactor, hb]
  rw [hd, mul_assoc]

end QED.ChainProof.SetDWard

end
