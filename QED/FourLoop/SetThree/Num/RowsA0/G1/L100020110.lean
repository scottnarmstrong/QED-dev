/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.RowsA0.G1.Matrix
public import QED.FourLoop.SetThree.Num.RowsA0.G1.Checks

/-!
# The value of a label of the sector `0` (`f3a` with the photon `0` massive)

Generated file. The label `[1, 0, 0, 0, 2, 0, 1, 1, 0]` in terms of master integrals, modulo `(d -
4) ^ 6` for the numerators. The common denominator `q` has a zero of order 0 at `d = 4`. The
variables of all polynomials are the squared mass `T` and `d - 4`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.RowsA0.G1.L100020110

noncomputable section

open QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree
open QED.DimReg.GaussCert QED.FourLoop.SetThree.Num

/-- The dimensions of the encoding. -/
def box : Box := ⟨63, 48, 2, 6, 1⟩

/-- The common denominator, without the powers of `y` which are dropped. -/
def q : Poly3 := [(0, 0, 0, 8)]

/-- The target is one label; the others of the matrix have the coefficient zero. -/
def target : List (List Int × Poly3) := one labels 1
def primes : List Nat := [103096058117]
def fa_0 : Tree := (node 1 (leaf 0xd92a4aa2b410d93c) (leaf 0x19d643c25fbb230bb))
def facs : Tree := fa_0
def an_0 : Tree := (node 32 (node 16 (node 8 (t8 0x10101010100000000000000000000000100009403560d97dae38d 0x3010101020000000000000000000000010001a5ac06d864c2f2e3 0x10101010100000000000000000000000100002b28fef02b9c014e 0x10101010100000000000000000000000100003a1890c78092b4d4 0x1a0102010300000000000000000000000100000326324dfb695ffb 0x101010101000000000000000000000001000033138131c541013d 0x37010201030000000000000000000000020000eb8ac8ce8a245e6b 0x60101020200000000000000000000000200008c5fe8f8dc3bf364) (t8 0x1010101010000000000000000000000010000678a5aa33b6fe507 0x10101010100000000000000000000000100005804f92283868a29 0x1010101010000000000000000000000010000d8f33418f3d4e711 0x10101010100000000000000000000000100005a702cfa93ea5c4e 0x1010101010000000000000000000000010000e8e5b4617589a82b 0x1010101010000000000000000000000010000a8c24d4244ef7feb 0x10101010100000000000000000000000100009be3cecb8c497c68 0x1010101010000000000000000000000010000bab9f87ff5059285)) (node 8 (t8 0x101010101000000000000000000000001000062397bc701762741 0x1010101010000000000000000000000010000db610487c89da11b 0x1010101010000000000000000000000010000f463b337d20b5d59 0x1010101010000000000000000000000010000f03edca7e2dcaa37 0x101010101000000000000000000000001000083333218bd91a1b7 0x101010101000000000000000000000001000021167d8fcf23cae8 0x1010101010000000000000000000000010000c703806984c81999 0x1010101010000000000000000000000010000349aae908fb5262c) (t8 0x1010101010000000000000000000000010000f320cd576d14475b 0x10101010100000000000000000000000100007b297d0b0e5e18ba 0x10101010100000000000000000000000100005d5f576cdeb8fc4c 0x10101010100000000000000000000000100008ded3c9691eb79fa 0x1010101010000000000000000000000010000f0e642f43328ad08 0x101010101000000000000000000000001000069d495dd81355c53 0x1010101010000000000000000000000010000d037cdff7c240d49 0x10101010100000000000000000000000100006a17b9af5b569643))) (node 16 (node 8 (t8 0x10101010100000000000000000000000100000067dba858989008 0x10101010100000000000000000000000100008a449ebe89d9bf02 0x1010101010000000000000000000000010000c9546b439f9d0129 0x101010101000000000000000000000001000054c56c9a9cc9af4e 0x101010101000000000000000000000001000099901c0475491bc3 0x1010101010000000000000000000000010000cdf8440407295e42 0x1010101010000000000000000000000010000a2a7ae1f3ac7652c 0x10101010100000000000000000000000100008cfe5cd12d5db79b) (t8 0x10101010100000000000000000000000100002e47dc0e959f3a51 0x10101010100000000000000000000000100001773308cdc6b13ab 0x10101010100000000000000000000000100008d103ed3cc667e97 0x1010101010000000000000000000000010000d9ed17e3cc0e95ee 0x1010101010000000000000000000000010000ee52bdb6d1020a15 0x1010101010000000000000000000000010000084f3dd6415af341 0x1010101010000000000000000000000010000f18dd1eed77c96c0 0x101010101000000000000000000000001000012093d26ac512b01)) (node 8 (t8 0x1010101010000000000000000000000010000de3a5db5154ed512 0x101010101000000000000000000000001000073f7ba8e0445d656 0x3010101020000000000000000000000020000c10faa4003ba33db 0x101010102000000000000000000000001000047fc816ac16e2284 0x101010102000000000000000000000001000044c5b4763fe31d03 0x1010101010000000000000000000000010000cc1b0c3e1c07724e 0x10101010100000000000000000000000100002f429ce59ff3078f 0x10101010100000000000000000000000100004a5012dc582c18c9) (node 4 (node 2 (node 1 (leaf 0x10101010200000000000000000000000100002adf559a11cbc288) (leaf 0x10101010100000000000000000000000100004155d7ef28dd37eb)) (node 1 (leaf 0x1010101010000000000000000000000010000f3b37f32870266c4) (leaf 0x1010101010000000000000000000000010000a81aa40a2b0b8c12))) (leaf 0x1010101020000000000000000000000040000a5f09e6345ddb87d)))))

/-- The stored multipliers. -/
def anch : Tree := an_0

/-- The number packed in the word of a stored multiplier, up to a multiple of the modulus. -/
def first : Nat → Nat := fun w =>
  stored 63 189 1323 (Nat.add box.cfg.bias (Nat.shiftLeft (nat_lit 1) 2268))
    (facs.get fun e => Nat.mod (powers (unpack 63 189 1323 0 1) primes (Nat.shiftRight e 64))
      box.cut.M) (Nat.shiftRight w 64)

/-- The coefficient of a master, from the word of its multiplier. -/
def coeff (w : Nat) : Nat := Nat.land box.cfg.mask (first w)

/-- The masters, and their coefficients packed in numbers. -/
def masters : List (List Int × Nat) := [
  ([1, 0, 0, 0, 1, 0, 1, 0, 0], coeff 0x10101010100000000000000000000000100004b63e0efb62ac1fe),
  ([0, 0, 0, 1, 1, 0, 1, 0, 0], coeff 0x1010101010000000000000000000000010000b3df44a47467537a),
  ([1, 0, 1, 0, 1, 0, 1, 0, 0], coeff 0x1a0102010300000000000000000000000100007f1a355e526eb523),
  ([2, 0, 1, 0, 1, 0, 1, 0, 0], coeff 0x10101010100000000000000000000000100001d3b993f79490eab),
  ([1, 0, 0, 0, 1, 0, 1, 1, 0], coeff 0x370102010300000000000000000000000200004fdf8e1a060cea63),
  ([2, 0, 0, 0, 1, 0, 1, 1, 0], coeff 0x601010202000000000000000000000002000057e54acc62f5680c)]

theorem arith : arithOkC box.cut codes first anch layers rest 448 (fun v =>
      sideCut box 9 1 (rows.get fun k => k) v
        (q.at2 box.W (str1 box.W box.D) (str2 box.W box.D box.E)) q.norm 0 target 0 &&
      packOk 9 0 (rows.get fun k => k) v masters target.length) = true := by
  decide +kernel

/-- The checks of the certificate. -/
theorem checks : CutChecks box 1 9 rels zeros codes rows first anch layers rest q 0 target
    masters.length 448 3047 fun v => packOk 9 0 (rows.get fun k => k) v masters target.length :=
  ⟨smallCut_box small (by decide +kernel), arith, link, count_cols, count_rows, labels_ok⟩

theorem q_low : q.low 0 = [] := by
  decide +kernel

/-- The terms of `q` of lowest order in `d - 4`. -/
theorem q_lead (T : ℝ) : (q.high 0).eval T 0 1 =
    8 := by
  rw [eval_lead (l := [(0, 0, 0, 8)]) (by decide +kernel)]
  simp only [Poly3.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem q_ne (T₀ : ℝ) (_ : 0 < T₀) (_ : T₀ ∉ (∅ : Finset ℝ)) :
    (q.high 0).eval T₀ 0 1 ≠ 0 := by
  have hc : (8 : ℝ) ≠ 0 := by norm_num

  rw [q_lead]
  exact hc

/-- **The value of the label `[1, 0, 0, 0, 2, 0, 1, 1, 0]` for `d → 4`**, as a combination of the
values of the masters: the difference is at most a constant times `(d - 4) ^ 3`, locally
uniformly for `T > 0` outside the listed points. -/
theorem row : BigO ∅ 3 fun d T =>
    labelVal prob d T (packLab 0 [1, 0, 0, 0, 2, 0, 1, 1, 0]) -
      (rightComb box q (powSign [1, 0, 0, 0, 2, 0, 1, 1, 0]) 0 masters).val prob d T :=
  bigO_row (ns := labels) (j := 1) (r := 0) (p := 3) (m := 3) rfl checks rfl rfl solves
    (by decide +kernel) pole_sound cols_pole labels_pole q_low q_ne rfl

end

end QED.FourLoop.SetThree.Num.RowsA0.G1.L100020110
