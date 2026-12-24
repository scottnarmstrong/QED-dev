/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetESplitBlocks
public import QED.ThreeLoopE.SetEJ2aWard
import QED.ThreeLoopE.SetESplitEval
import QED.ThreeLoopE.SetESplitSound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The letters `C` and `P` of the crossed two-loop family from the splitting check

`trmC_split` and `trmP_split` are `J2aFix.trmC` and `J2aFix.trmP`, derived from certificates that
pass `Split.check`. They are tests of the method.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal QED.ThreeLoopE.ThmR QED.ThreeLoopE.J2aFix

namespace QED.ThreeLoopE.Engine

open CPoly

/-- The numerator of the letter `P`, times the parameters (generated). -/
def splitPNum : CPoly :=
  [([0, 0, 2, 2, 1, 1, 1], 512), ([0, 0, 3, 1, 1, 1, 1], 768), ([0, 0, 4, 0, 1, 1, 1], 512), ([0,
  1, 0, 3, 1, 1, 1], -128), ([0, 1, 2, 1, 1, 1, 1], 512), ([0, 1, 3, 0, 1, 1, 1], 768), ([0, 2, 0,
  2, 1, 1, 1], -256), ([0, 2, 2, 0, 1, 1, 1], 512), ([0, 3, 0, 1, 1, 1, 1], -128), ([1, 0, 2, 2,
  1, 1, 1], -1152), ([1, 0, 3, 1, 1, 1, 1], -2176), ([1, 0, 4, 0, 1, 1, 1], -1728), ([1, 1, 0, 3,
  1, 1, 1], 320), ([1, 1, 1, 2, 1, 1, 1], -256), ([1, 1, 2, 1, 1, 1, 1], -1792), ([1, 1, 3, 0, 1,
  1, 1], -2176), ([1, 2, 0, 2, 1, 1, 1], 320), ([1, 2, 1, 1, 1, 1, 1], -256), ([1, 2, 2, 0, 1, 1,
  1], -1152), ([1, 3, 0, 1, 1, 1, 1], 320), ([2, 0, 2, 2, 1, 1, 1], -832), ([2, 0, 3, 1, 1, 1, 1],
  -1280), ([2, 0, 4, 0, 1, 1, 1], -192), ([2, 1, 0, 3, 1, 1, 1], -64), ([2, 1, 1, 2, 1, 1, 1],
  -768), ([2, 1, 2, 1, 1, 1, 1], -2496), ([2, 1, 3, 0, 1, 1, 1], -1280), ([2, 2, 0, 2, 1, 1, 1],
  384), ([2, 2, 1, 1, 1, 1, 1], -768), ([2, 2, 2, 0, 1, 1, 1], -832), ([2, 3, 0, 1, 1, 1, 1],
  -64), ([3, 0, 2, 2, 1, 1, 1], 1344), ([3, 0, 3, 1, 1, 1, 1], 2560), ([3, 0, 4, 0, 1, 1, 1],
  1856), ([3, 1, 0, 3, 1, 1, 1], -384), ([3, 1, 1, 2, 1, 1, 1], 320), ([3, 1, 2, 1, 1, 1, 1],
  2624), ([3, 1, 3, 0, 1, 1, 1], 2560), ([3, 2, 0, 2, 1, 1, 1], -640), ([3, 2, 1, 1, 1, 1, 1],
  320), ([3, 2, 2, 0, 1, 1, 1], 1344), ([3, 3, 0, 1, 1, 1, 1], -384), ([4, 0, 2, 2, 1, 1, 1],
  320), ([4, 0, 3, 1, 1, 1, 1], 512), ([4, 0, 4, 0, 1, 1, 1], -320), ([4, 1, 0, 3, 1, 1, 1], 256),
  ([4, 1, 1, 2, 1, 1, 1], 960), ([4, 1, 2, 1, 1, 1, 1], 2112), ([4, 1, 3, 0, 1, 1, 1], 512), ([4,
  2, 1, 1, 1, 1, 1], 960), ([4, 2, 2, 0, 1, 1, 1], 320), ([4, 3, 0, 1, 1, 1, 1], 256), ([5, 0, 2,
  2, 1, 1, 1], -192), ([5, 0, 3, 1, 1, 1, 1], -384), ([5, 0, 4, 0, 1, 1, 1], -128), ([5, 1, 0, 3,
  1, 1, 1], 64), ([5, 1, 1, 2, 1, 1, 1], -64), ([5, 1, 2, 1, 1, 1, 1], -832), ([5, 1, 3, 0, 1, 1,
  1], -384), ([5, 2, 0, 2, 1, 1, 1], 320), ([5, 2, 1, 1, 1, 1, 1], -64), ([5, 2, 2, 0, 1, 1, 1],
  -192), ([5, 3, 0, 1, 1, 1, 1], 64), ([6, 1, 0, 3, 1, 1, 1], -64), ([6, 1, 1, 2, 1, 1, 1], -192),
  ([6, 1, 2, 1, 1, 1, 1], -128), ([6, 2, 0, 2, 1, 1, 1], -128), ([6, 2, 1, 1, 1, 1, 1], -192),
  ([6, 3, 0, 1, 1, 1, 1], -64)]

/-- The numerator of the letter `C` (generated). -/
def splitCNum : CPoly :=
  [([0, 0, 2], -1024), ([0, 0, 3], 2048), ([0, 0, 4], -1792), ([0, 0, 5], 768), ([0, 0, 6], -128),
  ([0, 1, 0], 512), ([0, 1, 1], -2560), ([0, 1, 2], 4864), ([0, 1, 3], -3584), ([0, 1, 4], 896),
  ([0, 2, 0], -1024), ([0, 2, 1], 2560), ([0, 2, 2], -1280), ([0, 3, 0], 256), ([1, 0, 4], 512),
  ([1, 0, 5], -512), ([1, 0, 6], 128), ([1, 1, 1], -1024), ([1, 1, 2], -768), ([1, 1, 3], 2048),
  ([1, 1, 4], -768), ([1, 2, 1], -1280), ([1, 2, 2], 896), ([1, 3, 0], -128), ([2, 1, 2], 512),
  ([2, 1, 4], -128), ([2, 2, 0], -512), ([2, 2, 1], -256), ([2, 2, 2], 512), ([2, 3, 0], -384),
  ([3, 2, 1], 512), ([3, 2, 2], -128), ([3, 3, 0], 128), ([4, 3, 0], 128)]

/-- The letter `P` is one sharp two-loop block. -/
def splitP : Split :=
  ⟨2, 3, [vtxFac 5 0 1 j2aPq [2, 3, 4]], [[]],
    [(0, var 6), (1, smul (-1) (var 7)), (2, var 8)], [[splitPNum]]⟩

/-- The letter `C` is a massive block with one line times a massive block with two lines. -/
def splitC : Split :=
  ⟨2, 3, [oneFac 5 0 2, twoFac 5 1 3 4], [[0], [1]], [(6, var 8), (11, var 9)],
    [[var 3, mulT ([0, 0, 0, 1, 1], 1) splitCNum]]⟩

theorem splitP_check : splitP.check J2a.data J2a.letP = true := by decide +kernel

theorem splitC_check : splitC.check J2a.data J2a.letC = true := by decide +kernel

/-- Control: the certificate of `P` does not pass for the letter `C`. -/
theorem splitP_control : splitP.check J2a.data J2a.letC = false := by decide +kernel

theorem trm_eq_letter (X : Term) (d : ℂ) (a b : ℝ) (y : Fin 3 → ℝ) :
    trm X d ![a, b, y 0, y 1, y 2] = J2a.data.letter X d (Fin.append ![a, b] y) := by
  have e : Fin.append ![a, b] y = ![a, b, y 0, y 1, y 2] := by
    funext i; fin_cases i <;> rfl
  rw [e, trm, Data.letter]
  congr 1
  simp [Fin.prod_univ_succ, J2a.data, mul_assoc]

theorem pair_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∀ i : Fin 2, 0 < ![a, b] i := by
  intro i; fin_cases i <;> simpa

/-- **The one-soft letter `C`**, as `J2aFix.trmC`. -/
theorem trmC_split {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y => trm J2a.letC d ![a, b, y 0, y 1, y 2]) (orth (Fin 3)) ∧
      ∫ y in orth (Fin 3), trm J2a.letC d ![a, b, y 0, y 1, y 2] =
        (8 * eikFix d a * v0Fix d b : ℝ) := by
  have hp := pair_pos ha hb
  have h1 := oneFac_val (N := 5) (i := 0) (l := 2) hp (by omega) (by omega) (by omega) hd (var 3)
  have h2 := twoFac_val (N := 5) (i := 1) (l := 3) (m := 4) hp (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hd (Q := splitCNum) (by decide +kernel)
  have eN (s : ℝ) : splitCNum.eval (oneVar (d / 2) b s) = cNum d (b + s)⁻¹ (s / (b + s)) := by
    simp only [splitCNum, eval_cons, eval_nil, Mono.eval_cons, Mono.eval_nil, oneVar, cNum]
    push_cast; ring
  have h := Split.sound splitC J2a.data J2a.letC splitC_check d ![a, b] hp fun Ns hN k hk => by
    obtain rfl := List.mem_singleton.1 hN
    match k, hk with
    | 0, _ => exact h1.1
    | 1, _ => exact h2.1
  simp only [trm_eq_letter]
  refine ⟨h.1, h.2.trans (congrArg _ ?_)⟩
  have ec : splitC.cst J2a.data J2a.letC ![a, b] = 0 := by
    simp [Split.cst, splitC, J2a.letC]
  rw [ec]
  change Real.exp (-0) * ([∏ k : Fin 2, _].sum) = _
  rw [List.sum_singleton, Fin.prod_univ_two]
  refine (congrArg _ (congrArg₂ (· * ·) h1.2 h2.2)).trans ?_
  have e1 : ∫ x in Ioi 0, (var 3).eval (oneVar (d / 2) a x) * OneFix.oneW d a x = eikFix d a := by
    simp only [eval_var, oneVar, eikFix]
  have e2 : (∫ s in Ioi 0, s ^ 3 * (splitCNum.eval (oneVar (d / 2) b s) *
      OneFix.oneW d b s)) / 6 = 8 * v0Fix d b := by
    simp only [eN]; exact (integral_cNum hd hb).2
  refine (congrArg _ (congrArg₂ (· * ·) e1 e2)).trans ?_
  simp; ring

/-- **The sharp two-loop letter `P`**, as `J2aFix.trmP`. -/
theorem trmP_split {d a b : ℝ} (hd : 3 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y => trm J2a.letP d ![a, b, y 0, y 1, y 2]) (orth (Fin 3)) ∧
      ∫ y in orth (Fin 3), trm J2a.letP d ![a, b, y 0, y 1, y 2] =
        (-16 * Real.exp (-(a + b)) * wSharp d a b : ℝ) := by
  have hp := pair_pos ha hb
  have hs : (block ha hb).s₀ < d / 2 := by simp only [block]; linarith
  set S := block ha hb with hS
  have iW := S.integrableOn (wPoly d) hs
  have iK (k : Fin 3) := S.integrableOn (Sharp.Block.ibp (d / 2) k (pPrim d k)) hs
  have iS := integrable_finsetSum Finset.univ fun k _ => iK k
  have l00 (x : Fin 3 → ℝ) : loop00 (vtxU j2aPq) a x = a + x 0 + x 1 := by
    refine (congrArg (a + ·) (Fin.sum_univ_three fun i : Fin 3 => x i * vtxU j2aPq i ^ 2)).trans ?_
    change a + (x 0 * ((1 : ℤ) : ℝ) ^ 2 + x 1 * ((1 : ℤ) : ℝ) ^ 2 + x 2 * ((0 : ℤ) : ℝ) ^ 2) = _
    push_cast; ring
  have l01 (x : Fin 3 → ℝ) : loop01 (vtxU j2aPq) (vtxV j2aPq) x = x 1 := by
    refine (Fin.sum_univ_three fun i : Fin 3 => x i * (vtxU j2aPq i * vtxV j2aPq i)).trans ?_
    change x 0 * (((1 : ℤ) : ℝ) * ((0 : ℤ) : ℝ)) + x 1 * (((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)) +
      x 2 * (((0 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)) = _
    push_cast; ring
  have l11 (x : Fin 3 → ℝ) : loop11 (vtxV j2aPq) b x = b + x 1 + x 2 := by
    refine (congrArg (b + ·) (Fin.sum_univ_three fun i : Fin 3 => x i * vtxV j2aPq i ^ 2)).trans ?_
    change b + (x 0 * ((0 : ℤ) : ℝ) ^ 2 + x 1 * ((1 : ℤ) : ℝ) ^ 2 + x 2 * ((1 : ℤ) : ℝ) ^ 2) = _
    push_cast; ring
  have eU (x : Fin 3 → ℝ) : loopU (vtxU j2aPq) (vtxV j2aPq) a b x = bU a b x := by
    change loop00 (vtxU j2aPq) a x * loop11 (vtxV j2aPq) b x -
      loop01 (vtxU j2aPq) (vtxV j2aPq) x ^ 2 = _
    rw [l00, l01, l11, bU]; ring
  have e0 (x : Fin 3 → ℝ) : splitPNum.eval (vtxVar j2aPq a b (d / 2) x) =
      x 0 * x 1 * x 2 * pNum d ((b + x 1 + x 2) / bU a b x) (-x 1 / bU a b x)
        ((a + x 0 + x 1) / bU a b x) := by
    have v1 : vtxVar j2aPq a b (d / 2) x 1 = (b + x 1 + x 2) / bU a b x := by
      simp only [vtxVar, loopR, eU, l11]
    have v2 : vtxVar j2aPq a b (d / 2) x 2 = -x 1 / bU a b x := by
      simp only [vtxVar, loopR, eU, l01]
    have v3 : vtxVar j2aPq a b (d / 2) x 3 = (a + x 0 + x 1) / bU a b x := by
      simp only [vtxVar, loopR, eU, l00]
    have v0 : vtxVar j2aPq a b (d / 2) x 0 = d / 2 := rfl
    have v4 : vtxVar j2aPq a b (d / 2) x 4 = x 0 := rfl
    have v5 : vtxVar j2aPq a b (d / 2) x 5 = x 1 := rfl
    have v6 : vtxVar j2aPq a b (d / 2) x 6 = x 2 := rfl
    simp only [splitPNum, eval_cons, eval_nil, Mono.eval_cons, Mono.eval_nil, zero_add,
      Nat.reduceAdd, v0, v1, v2, v3, v4, v5, v6, pNum]
    push_cast; ring
  have e1 (x : Fin 3 → ℝ) (_ : x ∈ orth (Fin 3)) :
      splitPNum.eval ((vtxFac 5 0 1 j2aPq [2, 3, 4]).pt 5 (d / 2) ![a, b] x) *
        (vtxFac 5 0 1 j2aPq [2, 3, 4]).w (d / 2) ![a, b] x =
      -16 * (MvPolynomial.aeval (S.pt x) (wPoly d) * S.U x ^ (-(d / 2))) + 16 *
        ∑ k, MvPolynomial.aeval (S.pt x) (Sharp.Block.ibp (d / 2) k (pPrim d k)) *
          S.U x ^ (-(d / 2)) := by
    have h1 := vtxFac_pt (N := 5) (i := 0) (j := 1) (q := j2aPq) (ls := [2, 3, 4])
      (a := ![a, b]) (by omega) (by omega) rfl (by decide) (by decide) x (d / 2)
    have h2 := vtxFac_w (N := 5) (i := 0) (j := 1) (q := j2aPq) (ls := [2, 3, 4])
      (a := ![a, b]) (by omega) (by omega) rfl (by decide) (by decide) x (d / 2)
    refine (congrArg₂ (· * ·) ((congrArg splitPNum.eval h1).trans (e0 x))
      (h2.trans (congrArg (· ^ (-(d / 2))) (eU x)))).trans ?_
    have h3 := pNum_eq (d := d) ha hb x
    rw [← Finset.sum_mul, show S.U x = bU a b x from rfl]
    linear_combination bU a b x ^ (-(d / 2)) * h3
  have i := (iW.const_mul (-16)).add (iS.const_mul 16)
  have h := Split.sound splitP J2a.data J2a.letP splitP_check d ![a, b] hp fun Ns hN k hk => by
    obtain rfl := List.mem_singleton.1 hN
    match k, hk with
    | 0, _ => exact IntegrableOn.congr_fun i (fun x hx => (e1 x hx).symm) measurableSet_orth
  simp only [trm_eq_letter]
  refine ⟨h.1, h.2.trans (congrArg _ ?_)⟩
  have ec : splitP.cst J2a.data J2a.letP ![a, b] = a + b := by
    simp [Split.cst, splitP, J2a.letP, J2a.data, J2a.polys, Data.p, Mono.eval_cons, Mono.eval_nil,
      place, add_comm]
  rw [ec]
  change Real.exp (-(a + b)) * ([∏ k : Fin 1, _].sum) = _
  rw [List.sum_singleton, Fin.prod_univ_one]
  have e2 := (setIntegral_congr_fun measurableSet_orth e1).trans
    (integral_add (iW.const_mul (-16)) (iS.const_mul 16))
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ => iK k,
    Finset.sum_eq_zero fun k _ => S.integral_ibp _ hs k] at e2
  simp only [S, aeval_wPoly] at e2
  simp only [block] at e2
  refine (congrArg _ e2).trans ?_
  rw [wSharp]
  ring

end QED.ThreeLoopE.Engine
