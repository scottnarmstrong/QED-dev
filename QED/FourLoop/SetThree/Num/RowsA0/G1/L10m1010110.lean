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

Generated file. The label `[1, 0, -1, 0, 1, 0, 1, 1, 0]` in terms of master integrals, modulo `(d -
4) ^ 6` for the numerators. The common denominator `q` has a zero of order 0 at `d = 4`. The
variables of all polynomials are the squared mass `T` and `d - 4`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.RowsA0.G1.L10m1010110

noncomputable section

open QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree
open QED.DimReg.GaussCert QED.FourLoop.SetThree.Num

/-- The dimensions of the encoding. -/
def box : Box := ⟨63, 48, 5, 6, 1⟩

/-- The common denominator, without the powers of `y` which are dropped. -/
def q : Poly3 := [(0, 0, 0, -192), (0, 1, 0, -192), (0, 2, 0, -48), (1, 0, 0, 192), (1, 1, 0, 192), (1, 2, 0, 48)]

/-- The target is one label; the others of the matrix have the coefficient zero. -/
def target : List (List Int × Poly3) := one labels 0
def primes : List Nat := [0x260d0e0103804001030209, 55851418114, 197585404163]
def fa_0 : Tree := (node 4 (node 2 (node 1 (leaf 0x91b7584a2265b1f5) (leaf 0x1cd613e30d8f16adf)) (node 1 (leaf 0x2101027c4d1c386bbc4) (leaf 0x1101e2feb89414c343c))) (node 1 (leaf 0x10c2ce6f447ed4d57b) (leaf 0x10078e510617311d8a3)))
def facs : Tree := fa_0
def an_0 : Tree := (node 32 (node 16 (node 8 (t8 0x3010101020000000000000000000000010001612e7696a6cecc1b 0x101010101000000000000000000000001000035bf992dc9e9c616 0x30101010200000000000000000000002800027ce42c8218072e8c 0x3010101020000000000000000000000080002e4b06ce60741c7a8 0x5e11c01020205000000000000000000000004000363ca828dd5f4b3b2 0x9480101030400000000000000000000000800039b810e766ec9d286 0x238010102050000000000000000000000080002c4647159c324c985 0x1010101010000000000000000000000010000b2221a58008a05a6) (t8 0x6010102020000000000000000000000400004442e3d437204e52d 0x6010102020000000000000000000000200004cd447e35b8b6d8fe 0x1a0101030200000000000000000000002000049755d4c13a902931 0x251300101030600000000000000000000000200001a2b8f1ff1fd42a2 0x601010202000000000000000000000008000451431193e6c3f339 0x601010202000000000000000000000040000405b6e6e307d4bedc 0x3010101020000000000000000000000180003a648a7dd06839eb9 0x3010101020000000000000000000000080003025b413f8a9a021e)) (node 8 (t8 0xe010102020000000000000000000000100003e1988ad9f06c144a 0x6010102020000000000000000000000100004afbd67f9619699cf 0xbc8010103040000000000000000000000010000f8130c4237730edf 0x1a010103020000000000000000000000200004b9d179e06c0fd4f5 0x17880101030500000000000000000000000200008712b8bc076f3787 0x1a010103020000000000000000000000100004c381e88f38c0c8fd 0x6c98010103050000000000000000000000020000f06d3fef701966a0 0x9c80101030400000000000000000000000800048d88348a7eed8d14) (t8 0xe010102020000000000000000000000080003587fd2803bab6c39 0xe010102020000000000000000000000100003ad45f23d3b1a11df 0x6e88010103050000000000000000000000010000c2cd789a380208a9 0x19d1a010103060000000000000000000000040000f3c64af775a89294 0x1010101020000000000000000000000100004ed2f89d94a2f20aa 0xe0101020200000000000000000000001000046a8ac4ba05805975 0xe010102020000000000000000000000100004ea90a8f0d66b829e 0x9c8010103040000000000000000000000100004ec148cb48e73ca47))) (node 16 (node 8 (t8 0x7e9d001010405000000000000000000000010000019999e3fa46d6753 0x21230010103060000000000000000000000080000a11d459a2f978d87 0x9524c0010103080000000000000000000000020000b94067edfe175330 0x30101010200000000000000000000001000034be03db0dc2574bd 0xe010102020000000000000000000000100003be3edc0a1ef2a4f0 0xba310010104050000000000000000000000080000e5446dd4552b82f6 0xcdc210010105050000000000000000000000080000f9270f4eb8b333a8 0xeea20010104060000000000000000000000080000803468b6b610a9f7) (t8 0xbc88010104040000000000000000000000080000f79b17aeefba91fc 0x54801010304000000000000000000000008000081f9c1f66c0f3459 0x57d47880010104080000000000000000000000010000e901e35cd47d380d 0x30101010200000000000000000000003000033099fdf5ab99254a 0x101010102000000000000000000000020000348beab134da98f1d 0x3010101020000000000000000000000200003f9341c68966baea1 0x10101010200000000000000000000001000037fd63116e1ea24c4 0x4d98010103050000000000000000000000010005f0dfb4a5d8a064df)) (node 8 (t8 0x601010202000000000000000000000020000464b2d2bc815a47c5 0xba910010104050000000000000000000000040000da71144896c8da19 0x7a2040102020500000000000000000000000800047af027bc08d6af57 0x214e60ef228010203070000000000000000000000020000be6521cc3e2434e3 0xce39c010202050000000000000000000000040004677f6cbdcc22af58 0x1690010103050000000000000000000000010005aa2ca1af6a107b75 0x10101010200000000000000000000000800025dfbd3d12c4a3698 0x33718010103060000000000000000000000010005e1fab9d78c7e134f) (node 4 (node 2 (node 1 (leaf 0xae29c010202050000000000000000000000040004c69d4bd8b3fa7aa7) (leaf 0xa1882d320010203060000000000000000000000020000bcfbb050acab1a6b)) (node 1 (leaf 0x1b7300101030600000000000000000000000100051622bd795fec898f) (leaf 0x3010101020000000000000000000000400003a9ec0806705fca16))) (leaf 0x73b46076c8500102030800000000000000000000000400001ba1621582283d15)))))

/-- The stored multipliers. -/
def anch : Tree := an_0

/-- The number packed in the word of a stored multiplier, up to a multiple of the modulus. -/
def first : Nat → Nat := fun w =>
  stored 63 378 2646 (Nat.add box.cfg.bias (Nat.shiftLeft (nat_lit 1) 4536))
    (facs.get fun e => Nat.mod (powers (unpack 63 378 2646 0 1) primes (Nat.shiftRight e 64))
      box.cut.M) (Nat.shiftRight w 64)

/-- The coefficient of a master, from the word of its multiplier. -/
def coeff (w : Nat) : Nat := Nat.land box.cfg.mask (first w)

/-- The masters, and their coefficients packed in numbers. -/
def masters : List (List Int × Nat) := [
  ([1, 0, 0, 0, 1, 0, 1, 0, 0], coeff 0x301010102000000000000000000000028000229e821a4c74803e3),
  ([0, 0, 0, 1, 1, 0, 1, 0, 0], coeff 0x3010101020000000000000000000000080002d707107e855c3844),
  ([1, 0, 1, 0, 1, 0, 1, 0, 0], coeff 0x5e11c0102020500000000000000000000000400035eda92d864ac5db9),
  ([2, 0, 1, 0, 1, 0, 1, 0, 0], coeff 0x948010103040000000000000000000000080003bb968a437d5c8dfc),
  ([1, 0, 0, 0, 1, 0, 1, 1, 0], coeff 0x23801010205000000000000000000000008000278255d6807923986),
  ([2, 0, 0, 0, 1, 0, 1, 1, 0], coeff 0x10101010100000000000000000000000100004efbc8d60b21fbac)]

theorem arith : arithOkC box.cut codes first anch layers rest 448 (fun v =>
      sideCut box 9 1 (rows.get fun k => k) v
        (q.at2 box.W (str1 box.W box.D) (str2 box.W box.D box.E)) q.norm 1 target 0 &&
      packOk 9 0 (rows.get fun k => k) v masters target.length) = true := by
  decide +kernel

/-- The checks of the certificate. -/
theorem checks : CutChecks box 1 9 rels zeros codes rows first anch layers rest q 1 target
    masters.length 448 3047 fun v => packOk 9 0 (rows.get fun k => k) v masters target.length :=
  ⟨smallCut_box small (by decide +kernel), arith, link, count_cols, count_rows, labels_ok⟩

theorem q_low : q.low 0 = [] := by
  decide +kernel

/-- The terms of `q` of lowest order in `d - 4`. -/
theorem q_lead (T : ℝ) : (q.high 0).eval T 0 1 =
    192 * (T - 1) := by
  rw [eval_lead (l := [(0, 0, 0, -192), (1, 0, 0, 192)]) (by decide +kernel)]
  simp only [Poly3.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem q_ne (T₀ : ℝ) (h0 : 0 < T₀) (hb : T₀ ∉ ({1} : Finset ℝ)) :
    (q.high 0).eval T₀ 0 1 ≠ 0 := by
  have hc : (192 : ℝ) ≠ 0 := by norm_num
  have h0 : T₀ - 1 ≠ 0 := fun h => hb (by
    rw [show T₀ = 1 by linarith]; simp)
  rw [q_lead]
  exact mul_ne_zero hc h0

/-- **The value of the label `[1, 0, -1, 0, 1, 0, 1, 1, 0]` for `d → 4`**, as a combination of the
values of the masters: the difference is at most a constant times `(d - 4) ^ 3`, locally
uniformly for `T > 0` outside the listed points. -/
theorem row : BigO {1} 3 fun d T =>
    labelVal prob d T (packLab 0 [1, 0, -1, 0, 1, 0, 1, 1, 0]) -
      (rightComb box q (powSign [1, 0, -1, 0, 1, 0, 1, 1, 0]) 0 masters).val prob d T :=
  bigO_row (ns := labels) (j := 0) (r := 0) (p := 3) (m := 3) rfl checks rfl rfl solves
    (by decide +kernel) pole_sound cols_pole labels_pole q_low q_ne rfl

end

end QED.FourLoop.SetThree.Num.RowsA0.G1.L10m1010110
