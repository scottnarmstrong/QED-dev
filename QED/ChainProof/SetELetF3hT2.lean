/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3hBlk
public import QED.ThreeLoopE.SetECtLiftB
public import QED.ThreeLoopE.SetEThmRF3hDat
import QED.ChainProof.SetELetterSplit
import QED.ThreeLoopE.SetESplitEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The term `2` (`10ES`) of the data of f3h

The electron line `5` with the photon `2` is a sharp one-loop block; the lines `3`, `4` with the
photons `0`, `1` are the two-loop block of f2b. The numerator is `w (A + x B)`, where `w`, `x`
belong to the one-loop block and `A`, `B` to the two-loop block. The integral over the line `5`
replaces `x` by `4 / (d + 2)`, and `A + 4 B / (d + 2)` is `d - 2` times the numerator of the labels
of the two-loop form factor, lifted to the powers `(4, 2)` (`t2_eqv`, `t2_ct`, checked by the
kernel).

* `letter_2`: the value is `12 (d - 2) / d * expSh * ctTwoB 3 2` with the labels of `V₀`.
-/

@[expose] public section

open MeasureTheory Set Real QED.DimReg.DilVal QED.Algebra.IBPCert
open QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.Engine.CPoly
open QED.ThreeLoopE.Engine.Rainbow QED.ThreeLoopE.SetECert
open QED.ThreeLoopE.SetEF3j.LetC hiding par
open QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.LabelNum QED.ThreeLoopE.CtLowB
open QED.ChainProof.SetEThree QED.ChainProof.SetECrossDom
open QED.ThreeLoopE.SetEF3h.R (data)

namespace QED.ChainProof.SetECrossMaj.F3h

/-! ### The certificates -/

/-- Part 0 of `t2Num`. -/
def t2Num_0 : Num :=
  [([-1024, 1280, -128, -128], [(1, 1), (8, 1), (9, 1)]), ([2816, -4480, 1088, 992, -448, 32],
  [(0, 1), (1, 1), (8, 1), (9, 1)]), ([13312, -13568, -11136, 15840, -4624, 176], [(1, 1), (8,
  2), (9, 1)]), ([768, -2368, 1792, 352, -656, 76, 40, -4], [(0, 1), (1, 1), (8, 2), (9, 1)]),
  ([18432, -47232, 37024, -5008, -4136, 764, 160, -4], [(1, 1), (8, 3), (9, 1)]), ([2304, -6528,
  6272, -2304, 256], [(1, 2), (8, 1), (9, 1)]), ([3328, -13248, 21760, -16048, 4320, -80, -32],
  [(1, 2), (8, 2), (9, 1)]), ([-20736, 48192, -34976, 4784, 3640, -784, -128, 8], [(1, 2), (8,
  3), (9, 1)]), ([-4352, 8960, -5952, 1408, -64], [(1, 3), (8, 1), (9, 1)]), ([11520, -16960,
  1760, 5648, -2056, 80, 8], [(1, 3), (8, 2), (9, 1)]), ([5376, -14272, 11968, -2240, -1184, 316,
  40, -4], [(1, 3), (8, 3), (9, 1)]), ([1536, -2304, 768], [(8, 1), (9, 1)]), ([-6400, 13568,
  -9088, 1888, 32], [(0, 1), (8, 1), (9, 1)]), ([-23040, 32640, -4224, -7584, 2208], [(8, 2), (9,
  1)])]

/-- Part 1 of `t2Num`. -/
def t2Num_1 : Num :=
  [([-768, 3264, -3872, 1216, 296, -124, -12], [(0, 1), (8, 2), (9, 1)]), ([-3072, 13312, -14016,
  2464, 1680, -296, -72], [(8, 3), (9, 1)]), ([-1024, 1536, -512], [(1, 1), (9, 2)]), ([5632,
  -11648, 7232, -1024, -192], [(1, 1), (8, 1), (9, 2)]), ([-2560, 2432, 1600, -1504, -176, 224,
  -16], [(0, 1), (1, 1), (8, 1), (9, 2)]), ([19456, -79488, 99296, -43360, 2584, 1528, -16], [(1,
  1), (8, 2), (9, 2)]), ([-1536, 2432, -320, -896, 256, 88, -20, -4], [(0, 1), (1, 1), (8, 2),
  (9, 2)]), ([-18432, 36096, -18240, -2112, 2784, 48, -132, -12], [(1, 1), (8, 3), (9, 2)]),
  ([512, -768, 128, 192, -64], [(0, 1), (1, 1), (9, 2)]), ([-1792, 6016, -4352, -832, 1056, -96],
  [(1, 2), (8, 1), (9, 2)]), ([-38912, 104192, -100992, 39712, -2704, -1344, 48], [(1, 2), (8,
  2), (9, 2)]), ([18432, -36096, 18240, 2112, -2784, -48, 132, 12], [(1, 2), (8, 3), (9, 2)]),
  ([-512, 1024, -640, 128], [(1, 3), (9, 2)]), ([14080, -27008, 15168, -1824, -448, 32], [(1, 3),
  (8, 1), (9, 2)])]

/-- Part 2 of `t2Num`. -/
def t2Num_2 : Num :=
  [([-768, -12096, 25056, -14256, 1656, 432, -24], [(1, 3), (8, 2), (9, 2)]), ([-6144, 12032,
  -6080, -704, 928, 16, -44, -4], [(1, 3), (8, 3), (9, 2)]), ([-16896, 30720, -16512, 2688], [(8,
  1), (9, 2)]), ([6656, -11520, 4224, 1248, -560, -48], [(0, 1), (8, 1), (9, 2)]), ([18432,
  -7680, -27840, 19200, -1392, -720], [(8, 2), (9, 2)]), ([2304, -4416, 2080, 384, -352, -20, 18,
  2], [(0, 1), (8, 2), (9, 2)]), ([6144, -12032, 6080, 704, -928, -16, 44, 4], [(8, 3), (9, 2)]),
  ([-1024, 2048, -1280, 256], [(0, 1), (9, 2)]), ([-1024, 1536, -512], [(9, 3)]), ([0, 512, -768,
  256], [(1, 1), (9, 3)]), ([-2048, -10368, 27200, -18688, 3840, 64], [(1, 1), (8, 1), (9, 3)]),
  ([-1536, 3968, -2752, -352, 848, -160, -16], [(0, 1), (1, 1), (8, 1), (9, 3)]), ([-55296,
  141696, -120864, 32832, 3480, -1728, -120], [(1, 1), (8, 2), (9, 3)]), ([-1536, 2304, -384,
  -576, 192], [(0, 1), (1, 1), (9, 3)])]

/-- Part 3 of `t2Num`. -/
def t2Num_3 : Num :=
  [([0, 512, -768, 256], [(1, 2), (9, 3)]), ([-12032, 32768, -36416, 19904, -4256, 32], [(1, 2),
  (8, 1), (9, 3)]), ([62208, -148032, 117888, -30672, -3072, 1584, 96], [(1, 2), (8, 2), (9,
  3)]), ([2560, -5120, 3200, -640], [(1, 3), (9, 3)]), ([-14592, 23168, -6080, -4128, 1664, -32],
  [(1, 3), (8, 1), (9, 3)]), ([-16128, 41664, -36384, 10704, 696, -528, -24], [(1, 3), (8, 2),
  (9, 3)]), ([30720, -47616, 13824, 4992, -1920], [(8, 1), (9, 3)]), ([1536, -4992, 5248, -1728,
  -176, 96, 16], [(0, 1), (8, 1), (9, 3)]), ([9216, -35328, 39360, -12864, -1104, 672, 48], [(8,
  2), (9, 3)]), ([4096, -8960, 6400, -1600, 64], [(0, 1), (9, 3)]), ([5120, -9216, 4864, -768],
  [(9, 4)]), ([1280, -3200, 3072, -1408, 256], [(1, 1), (9, 4)]), ([-20992, 71104, -82176, 37168,
  -4592, -512], [(1, 1), (8, 1), (9, 4)]), ([1536, -2816, 1024, 640, -416, 16, 16], [(0, 1), (1,
  1), (8, 1), (9, 4)])]

/-- Part 4 of `t2Num`. -/
def t2Num_4 : Num :=
  [([27648, -61056, 42624, -7488, -2304, 504, 72], [(1, 1), (8, 2), (9, 4)]), ([896, -1088, -160,
  400, -16, -32], [(0, 1), (1, 1), (9, 4)]), ([-768, 1152, -896, 768, -256], [(1, 2), (9, 4)]),
  ([33920, -88960, 85216, -34928, 4344, 408], [(1, 2), (8, 1), (9, 4)]), ([-27648, 61056, -42624,
  7488, 2304, -504, -72], [(1, 2), (8, 2), (9, 4)]), ([-4480, 8704, -5088, 800, 64], [(1, 3), (9,
  4)]), ([-384, 9408, -17376, 10128, -1680, -96], [(1, 3), (8, 1), (9, 4)]), ([9216, -20352,
  14208, -2496, -768, 168, 24], [(1, 3), (8, 2), (9, 4)]), ([-13824, 9984, 14592, -13056, 2112,
  192], [(8, 1), (9, 4)]), ([-2304, 4992, -3328, 448, 240, -40, -8], [(0, 1), (8, 1), (9, 4)]),
  ([-9216, 20352, -14208, 2496, 768, -168, -24], [(8, 2), (9, 4)]), ([-2560, 5248, -3392, 768,
  -96, 32], [(0, 1), (9, 4)]), ([-6400, 10624, -4224, -256, 256], [(9, 5)]), ([-1536, 6272,
  -8512, 4672, -896], [(1, 1), (9, 5)])]

/-- Part 5 of `t2Num`. -/
def t2Num_5 : Num :=
  [([27648, -73152, 67776, -24432, 1632, 528], [(1, 1), (8, 1), (9, 5)]), ([384, -960, 672, 48,
  -192, 48], [(0, 1), (1, 1), (9, 5)]), ([3456, -8896, 8960, -4352, 832], [(1, 2), (9, 5)]),
  ([-31104, 77184, -67296, 23232, -1536, -480], [(1, 2), (8, 1), (9, 5)]), ([2944, -4992, 1888,
  384, -224], [(1, 3), (9, 5)]), ([8064, -21312, 19872, -7344, 576, 144], [(1, 3), (8, 1), (9,
  5)]), ([-4608, 17280, -20352, 8544, -672, -192], [(8, 1), (9, 5)]), ([-384, 1152, -1152, 368,
  48, -32], [(0, 1), (9, 5)]), ([2048, -1920, -1472, 1728, -384], [(9, 6)]), ([3584, -11584,
  13280, -6368, 1088], [(1, 1), (9, 6)]), ([-9216, 21888, -17856, 5472, -144, -144], [(1, 1), (8,
  1), (9, 6)]), ([-256, 512, -256, -64, 80, -16], [(0, 1), (1, 1), (9, 6)]), ([-5376, 14208,
  -13888, 6048, -992], [(1, 2), (9, 6)]), ([9216, -21888, 17856, -5472, 144, 144], [(1, 2), (8,
  1), (9, 6)])]

/-- Part 6 of `t2Num`. -/
def t2Num_6 : Num :=
  [([128, -1408, 2464, -1472, 288], [(1, 3), (9, 6)]), ([-3072, 7296, -5952, 1824, -48, -48],
  [(1, 3), (8, 1), (9, 6)]), ([3072, -7296, 5952, -1824, 48, 48], [(8, 1), (9, 6)]), ([384, -896,
  704, -192, -8, 8], [(0, 1), (9, 6)]), ([512, -1920, 2368, -1152, 192], [(9, 7)]), ([-3072,
  8384, -8288, 3520, -544], [(1, 1), (9, 7)]), ([3456, -8896, 8320, -3392, 512], [(1, 2), (9,
  7)]), ([-896, 2432, -2400, 1024, -160], [(1, 3), (9, 7)]), ([-256, 640, -576, 224, -32], [(9,
  8)]), ([768, -1920, 1728, -672, 96], [(1, 1), (9, 8)]), ([-768, 1920, -1728, 672, -96], [(1,
  2), (9, 8)]), ([256, -640, 576, -224, 32], [(1, 3), (9, 8)]), ([512, -768, 256], [(1, 1), (8,
  1)]), ([-256, 384, -64, -96, 32], [(0, 1), (1, 1), (8, 1)])]

/-- Part 7 of `t2Num`. -/
def t2Num_7 : Num :=
  [([-4096, 8576, -5696, 1216], [(1, 1), (8, 2)]), ([768, -576, -832, 672, 80, -132, 20], [(0,
  1), (1, 1), (8, 2)]), ([1024, 6528, -14496, 7536, -72, -564, 44], [(1, 1), (8, 3)]), ([2048,
  -4736, 2688, 640, -752, 112], [(1, 2), (8, 2)]), ([3328, -11072, 13216, -6064, 160, 488, -54,
  -2], [(1, 2), (8, 3)]), ([256, -512, 320, -64], [(1, 3), (8, 1)]), ([-3840, 7232, -3744, 80,
  312, -40], [(1, 3), (8, 2)]), ([768, 1216, -4352, 2752, -224, -188, 28], [(1, 3), (8, 3)]),
  ([512, -1024, 640, -128], [(0, 1), (8, 1)]), ([4608, -8448, 4608, -768], [(8, 2)]), ([-1536,
  1920, 576, -1312, 336, 16], [(0, 1), (8, 2)]), ([-3072, 256, 6144, -3392, -192, 256], [(8,
  3)])]

/-- The numerator of the labels of `V₀` with the powers `(4, 2)`, in the atoms `0, 1, 8, 9`. -/
def t2Num : Num :=
  t2Num_0 ++ t2Num_1 ++ t2Num_2 ++ t2Num_3 ++ t2Num_4 ++ t2Num_5 ++ t2Num_6 ++ t2Num_7

theorem t2_ct : nChk ctLine2b ctExt2b sgT [1, 1, 0, 4, 2, 0, 0, 0, 0]
    (ctPad2 (f2bV0pTarget ++ ctF2bV0pRem)) F2bBare.blk t2Tab 1 t2Num = true := by decide +kernel

/-- The monomials with the power `s` of the atom `3`. -/
noncomputable def t2Part (s : ℕ) : Num := (data.tm 2).num.filter fun m => Nat.beq (ex m.2 3) s

theorem t2_eqv : eqv (add (mul (dP [2, 1]) (outP (t2Part 0))) (smul 4 (outP (t2Part 1))))
    (mul (dP [-4, 0, 1]) (outP t2Num)) = true := by decide +kernel

theorem t2_atoms : atOK (data.tm 2).num = true := by decide +kernel

theorem t2_atoms' : atOK t2Num = true := by decide +kernel

theorem t2_low : ∀ m ∈ t2Num, ex m.2 2 = 0 ∧ ex m.2 3 = 0 := by decide +kernel

theorem t2_shape : ((data.tm 2).num.all fun m =>
    Nat.beq (ex m.2 2) 1 && Nat.ble (ex m.2 3) 1) = true := by decide +kernel

/-! ### The integrals -/

/-- **The one-loop integral applied to the numerator.** -/
theorem t2_out (d w x r y : ℝ) : (d + 2) * outV (t2Part 0) d w x r y +
    4 * outV (t2Part 1) d w x r y = (d ^ 2 - 4) * outV t2Num d w x r y := by
  have h := CPoly.eval_of_eqv t2_eqv (fun j => [d / 2, w, x, r, y].getD j 0)
  simp only [eval_add, eval_mul, eval_smul, eval_outP, eval_dP] at h
  simp only [Poly.eval_cons, Poly.eval_nil, List.getD_cons_zero] at h
  push_cast at h
  linear_combination h

/-- **The integral of the two-loop block.** -/
theorem integral_outI {d a b : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (hb : 0 < b) :
    ((∫ x in orth (Fin 2), outI t2Num d a b x : ℝ) : ℂ) =
      6 * ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem) d a b := by
  rw [← ctTwoB_lift_fst 2 (by decide +kernel) (by simpa using hd) ha hb, ctTwoB, ← mul_assoc,
    show (6 : ℂ) * ctFac [4, 2] = 1 by simp [ctFac, Nat.factorial], one_mul, eInt,
    ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_orth fun x hx =>
    (ctInt_eq t2_ct t2_atoms' t2_low ha hb hx).symm

/-! ### The data -/

private theorem p4 : data.p 4 =
  [([1, 1, 1, 0, 0, 0], 1), ([1, 0, 1, 0, 1, 0], 1), ([0, 1, 1, 1, 0, 0], 1), ([0, 0, 1, 1, 1,
  0], 1), ([0, 1, 1, 0, 1, 0], 1), ([1, 1, 0, 0, 0, 1], 1), ([1, 0, 0, 0, 1, 1], 1), ([0, 1, 0,
  1, 0, 1], 1), ([0, 0, 0, 1, 1, 1], 1), ([0, 1, 0, 0, 1, 1], 1)] := by
  decide +kernel

private theorem p5 : data.p 5 =
  [([1, 1, 0, 0, 0, 0], 1), ([1, 0, 0, 0, 1, 0], 1), ([0, 1, 0, 1, 0, 0], 1), ([0, 0, 0, 1, 1,
  0], 1), ([0, 1, 0, 0, 1, 0], 1)] := by
  decide +kernel

private theorem p6 : data.p 6 =
  [([0, 2, 0, 2, 0, 0], 1), ([0, 1, 0, 2, 1, 0], 2), ([0, 2, 0, 1, 1, 0], 2), ([0, 0, 0, 2, 2,
  0], 1), ([0, 1, 0, 1, 2, 0], 2), ([0, 2, 0, 0, 2, 0], 1)] := by
  decide +kernel

private theorem p7 : data.p 7 =
  [([1, 2, 0, 0, 0, 0], 1), ([1, 1, 0, 0, 1, 0], 2), ([0, 2, 0, 1, 0, 0], 1), ([0, 1, 0, 1, 1,
  0], 2), ([0, 2, 0, 0, 1, 0], 1), ([1, 0, 0, 0, 2, 0], 1), ([0, 0, 0, 1, 2, 0], 1), ([0, 1, 0,
  0, 2, 0], 1)] := by
  decide +kernel

private theorem p16 : data.p 16 =
  [([0, 1, 0, 0, 0, 0], 1), ([0, 0, 0, 0, 1, 0], 1)] := by
  decide +kernel

private theorem p17 : data.p 17 =
  [([0, 0, 1, 0, 0, 0], 1), ([0, 0, 0, 0, 0, 1], 1)] := by
  decide +kernel

private theorem p18 : data.p 18 =
  [([0, 0, 0, 0, 2, 0], 1)] := by
  decide +kernel

private theorem p21 : data.p 21 =
  [([0, 0, 1, 0, 0, 0], 1)] := by
  decide +kernel

private theorem p22 : data.p 22 =
  [([0, 0, 0, 0, 0, 0], 1)] := by
  decide +kernel

private theorem at0 : data.at 0 =
  ([([0, 0, 0, 0, 0, 0], 1)], 16) := by
  decide +kernel

private theorem at1 : data.at 1 =
  ([([0, 0, 0, 0, 1, 0], 1)], 16) := by
  decide +kernel

private theorem at2 : data.at 2 =
  ([([0, 0, 0, 0, 0, 0], 1)], 17) := by
  decide +kernel

private theorem at3 : data.at 3 =
  ([([0, 0, 0, 0, 0, 1], 1)], 17) := by
  decide +kernel

private theorem at8 : data.at 8 =
  ([([0, 1, 0, 0, 0, 0], 1), ([0, 0, 0, 0, 1, 0], 1)], 5) := by
  decide +kernel

private theorem at9 : data.at 9 =
  ([([0, 1, 0, 1, 0, 0], 1), ([0, 0, 0, 1, 1, 0], 1), ([0, 1, 0, 0, 1, 0], 1)], 5) := by
  decide +kernel

/-- The parameters of f3h: the photon and the line of the one-loop block come first in `c`, `y`. -/
theorem data_eq {d a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {y : Fin 3 → ℝ}
    (hy : y ∈ orth (Fin 3)) : dataLetter (fun d => (d - 2) / 2) data 2 (d : ℂ)
      (![a, b, c, y 1, y 2, y 0] : Fin 6 → ℝ) =
    ((d - 2) / 2 * exp (-c) *
      (y 0 * ((c + y 0)⁻¹ * (1 + 0 * (y 0 / (c + y 0)))) * (c + y 0) ^ (-(d / 2)) *
        outI (t2Part 0) d a b (inn y) +
      y 0 * ((c + y 0)⁻¹ * (0 + 1 * (y 0 / (c + y 0)))) * (c + y 0) ^ (-(d / 2)) *
        outI (t2Part 1) d a b (inn y)) : ℝ) := by
  have p0 := mem_orth.1 hy 0
  have p1 := mem_orth.1 hy 1
  have p2 := mem_orth.1 hy 2
  have hS := sym_pos ha hb p1 p2
  have hT : 0 < c + y 0 := add_pos hc p0
  have hB : b + y 2 ≠ 0 := (add_pos hb p2).ne'
  have hBC : (b + y 2 : ℂ) ≠ 0 := mod_cast hB
  have hTC : (c + y 0 : ℂ) ≠ 0 := mod_cast hT.ne'
  have hSC : (sym a b (y 1) (y 2) : ℂ) ≠ 0 := mod_cast hS.ne'
  set z := ThmR.ext (![a, b, c, y 1, y 2, y 0] : Fin 6 → ℝ) with hz
  have q4 : ThmR.ev (data.p 4) z = (sym a b (y 1) (y 2) * (c + y 0) : ℝ) := by
    rw [p4]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz, sym]; ring
  have q5 : ThmR.ev (data.p 5) z = (sym a b (y 1) (y 2) : ℝ) := by
    rw [p5]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz, sym]; ring
  have q10 : ThmR.ev (data.p 6) z = ((y 1 * (b + y 2) + b * y 2) ^ 2 : ℝ) := by
    rw [p6]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz]; ring
  have q11 : ThmR.ev (data.p 7) z = (sym a b (y 1) (y 2) * (b + y 2) : ℝ) := by
    rw [p7]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz, sym]; ring
  have q16 : ThmR.ev (data.p 16) z = (b + y 2 : ℝ) := by
    rw [p16]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz]
  have q17 : ThmR.ev (data.p 17) z = (c + y 0 : ℝ) := by
    rw [p17]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz]
  have q19 : ThmR.ev (data.p 18) z = (y 2 ^ 2 : ℝ) := by
    rw [p18]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz]
  have q20 : ThmR.ev (data.p 21) z = (c : ℝ) := by
    rw [p21]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz]
  have q22 : ThmR.ev (data.p 22) z = (1 : ℝ) := by
    rw [p22]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz]
  have hN := sum_t2 (d := d) (w := uF b (y 2)) (x := xF b (y 2)) (r := vF a b (y 1) (y 2))
    (y := yF a b (y 1) (y 2)) (w' := (c + y 0)⁻¹) (x' := y 0 / (c + y 0))
    (f := fun j => ThmR.ev (data.at j).1 z / ThmR.ev (data.p (data.at j).2) z)
    (by rw [at0, q16, uF]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz])
    (by rw [at1, q16, xF, uF]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz, div_eq_mul_inv])
    (by rw [at8, q5, vF_eq hb p2]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz])
    (by rw [at9, q5, yF_eq hb p2]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz]; ring)
    (by rw [at2, q17]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz])
    (by rw [at3, q17]; simp [ThmR.ev, ThmR.evM, ThmR.ext, hz])
    (data.tm 2).num t2_atoms t2_shape
  have hE : ((data.tm 2).ex.map fun e => ThmR.ev (data.p e.1) z / ThmR.ev (data.p e.2) z).sum =
      (phi a b (y 1) (y 2) + c : ℝ) := by
    rw [show (data.tm 2).ex = [(6, 7), (18, 16), (21, 22)] by decide +kernel, phi_eq ha hb p1 p2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q10, q11, q16, q19, q20,
      q22]
    push_cast
    field_simp
    simp only [sym]
    push_cast
    ring
  have hP : (∏ i : Fin 6, (((![a, b, c, y 1, y 2, y 0] : Fin 6 → ℝ) i : ℝ) : ℂ) ^
      (data.nu.getD i 0 - 1)) = (y 1 ^ 3 * y 2 * y 0 : ℝ) := by
    rw [show data.nu = [1, 1, 1, 4, 2, 2] by decide +kernel]
    simp [Fin.prod_univ_succ]; ring
  have hu : (data.tm 2).u = 4 := by decide +kernel
  rw [dataLetter, ThmR.Data.letter, hP, ThmR.Data.tval]
  change _ * (_ * ((List.map (fun m => ThmR.evC m.1 (d : ℂ) * (m.2.map fun p =>
    (ThmR.ev (data.at p.1).1 z / ThmR.ev (data.p (data.at p.1).2) z) ^ p.2).prod)
      (data.tm 2).num).sum * ThmR.ev (data.p (data.tm 2).u) z ^ (-(d : ℂ) / 2) *
        Complex.exp (-(List.map _ (data.tm 2).ex).sum))) = _
  rw [hN, hE, hu, q4, show (-(d : ℂ) / 2) =
    ((-(d / 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (mul_pos hS hT).le,
    mul_rpow hS.le hT.le, ← Complex.ofReal_neg, ← Complex.ofReal_exp, neg_add, Real.exp_add]
  simp only [outI, wt, inn, t2Part, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-! ### The letter -/

/-- The term `2` with the one-loop block first. -/
theorem letter_2' : LetterEq (q := 3) (fun d α => dataLetter (fun d => (d - 2) / 2) data 2 d
      (![α 1, α 2, α 0, α 4, α 5, α 3] : Fin 6 → ℝ))
    [.two (fun d => 12 * (d - 2) / d) (cx expSh) (ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem))] := by
  refine letterEq_of fun d h4 _ a h => ?_
  have hd : (0 : ℝ) ≤ d := by linarith
  have h1 := h 1
  have h2 := h 2
  have hc := h 0
  obtain ⟨i0, e0⟩ := OneFix.integral_sharp (d := d) (by linarith) hc 1 0
  obtain ⟨i1, e1⟩ := OneFix.integral_sharp (d := d) (by linarith) hc 0 1
  have j0 := integrable_outI (t2Part 0) hd h1 h2
  have j1 := integrable_outI (t2Part 1) hd h1 h2
  obtain ⟨k0, f0⟩ := integral_split12 i0 j0
  obtain ⟨k1, f1⟩ := integral_split12 i1 j1
  have hD := fun (y : Fin 3 → ℝ) (hy : y ∈ orth (Fin 3)) => data_eq (d := d) h1 h2 hc hy
  have hT (y : Fin 3 → ℝ) : (![Fin.append a y 1, Fin.append a y 2, Fin.append a y 0,
      Fin.append a y 4, Fin.append a y 5, Fin.append a y 3] : Fin 6 → ℝ) =
      ![a 1, a 2, a 0, y 1, y 2, y 0] := rfl
  simp only [eInt, hT]
  have ho : (d + 2) * (∫ x in orth (Fin 2), outI (t2Part 0) d (a 1) (a 2) x) +
      4 * (∫ x in orth (Fin 2), outI (t2Part 1) d (a 1) (a 2) x) =
        (d ^ 2 - 4) * ∫ x in orth (Fin 2), outI t2Num d (a 1) (a 2) x := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (j0.const_mul _) (j1.const_mul _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [outI]
    linear_combination (x 0 ^ 3 * x 1 * wt d (a 1) (a 2) x) * t2_out d (uF (a 2) (x 1))
      (xF (a 2) (x 1)) (vF (a 1) (a 2) (x 0) (x 1)) (yF (a 1) (a 2) (x 0) (x 1))
  refine ⟨IntegrableOn.congr_fun ((k0.add k1).const_mul ((d - 2) / 2 * exp (-a 0))).ofReal
    (fun y hy => (hD y hy).symm) measurableSet_orth, ?_⟩
  rw [setIntegral_congr_fun measurableSet_orth hD, integral_complex_ofReal,
    integral_const_mul, integral_add k0 k1, f0, f1, e0, e1]
  have g0 : d ≠ 0 := by linarith
  have g1 : d + 2 ≠ 0 := by linarith
  have g2 : d - 2 ≠ 0 := by linarith
  have hr : (d - 2) / 2 * exp (-a 0) *
      ((4 * 1 / (d * (d - 2)) + 16 * 0 / ((d + 2) * d * (d - 2))) * a 0 ^ (1 - d / 2) *
        (∫ x in orth (Fin 2), outI (t2Part 0) d (a 1) (a 2) x) +
      (4 * 0 / (d * (d - 2)) + 16 * 1 / ((d + 2) * d * (d - 2))) * a 0 ^ (1 - d / 2) *
        ∫ x in orth (Fin 2), outI (t2Part 1) d (a 1) (a 2) x) =
      2 * (d - 2) / d * expSh d (a 0) * ∫ x in orth (Fin 2), outI t2Num d (a 1) (a 2) x := by
    rw [expSh, OneBlock.shFix]
    field_simp
    linear_combination 4 * ho
  rw [hr, Complex.ofReal_mul, integral_outI hd h1 h2]
  simp only [lsum, LVal.val, cx, List.map_cons, List.map_nil, List.sum_singleton, Complex.ofReal_re]
  push_cast
  ring

/-- **The term `2` of f3h.** -/
theorem letter_2 : LetterEq (q := 3) (dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data 2)
    [.two (fun d => 12 * (d - 2) / d) (cx expSh) (ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem))] := by
  refine letter_2'.rename (finRotate 3)⁻¹ (finRotate 3)⁻¹ fun d a y => ?_
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> rfl

end QED.ChainProof.SetECrossMaj.F3h
