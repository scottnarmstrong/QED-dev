/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Factor
public meta import QED.FourLoop.LineTrace.Text

/-!
# The factors of the counterterm products, part 10

Each factor is a sum of electron lines with their photons and, in a vertex, one external vertex.
The kernel multiplies the matrices out along the lines.

* `places`: the electron lines, with weights;
* `value_places`: **the sum of their values is the polynomial with the coefficients `target`**.
  It is used for the sum of all terms of the set.

The numbers are written by a program and tested here by the kernel. The text of `code` is read by
`codeOf` and the text of `target` by `targetOf` (`QED.FourLoop.LineTrace.Text`). An entry
`k:i,c₀,c₁,…;…` of `target` stands for the key `k`, in which the exponents of the labels are packed
with the widths of `lay`, and for coefficients of increasing powers of the dimension.
-/

set_option linter.style.longLine false

@[expose] public section

open QED.FourLoop.LineTrace QED.FourLoop.LineTrace.Kernel

namespace QED.FourLoop.GroupV.SetThree.Traces

/-! ### Factor 20, with the letters of host 0 -/

namespace Factor20

/-- The momenta of the lines. -/
def lines : List (List (ℕ × ℤ)) := [[(0, 1)],
  [(0, 1), (1, 1)],
  [(0, 1), (1, 1), (2, 1)]]

/-- The scalar products of `p, k₁, …, k₄` as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (9, -1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (9, 1)],
   [(14, -1)]],
  [[(3, 1), (9, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (9, 1)],
   [(3, -2)],
   [(9, 1), (10, -1), (11, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(14, -1)],
   [(9, 1), (10, -1), (11, 1)],
   [(4, -2)]]]

/-- The places of the variables. -/
def lay : Lay where
  K := [(1, 0), (2, 0), (3, 0), (4, 0), (6, 1), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0),
    (13, 0), (14, 0)]
  P := [(5, 2, 1)]
  a := 5
  n := 4
  W := 35
  N := 1471

/-- The program. -/
def code : List LineTrace.Ins := code% codeOf lines "
v,0,0,12,0 o,1,0,12,4 o,1,0,12,4 l,1,8,-4 l,1,0,-8,4 a,1,0 v,0,0,10,0 l,4,8,-4 a,1,0 o,8,0,12,5
o,0,0,12,4 o,8,0,12,5 l,0,-1 a,2,0 v,0,0,12,0 o,6,0,9,0 o,1,0,11,0 x,2 x,3 x,4 x,5 x,6 x,7 x,8 x,9
x,10 x,11 x,12 x,13 x,14 x,15 x,16 x,17 v,0,0,10,1 c,0,0,9,5 q,0,4 a,4,0 v,0,0,8,1 q,0,4 q,5,4
v,0,0,9,1 c,0,0,8,5 q,0,4 a,4,0 v,0,0,7,1 x,1 x,2 x,3 x,5 x,6 x,8 x,9 x,10 x,12 x,13 c,0,0,6,4
c,5,0,8,4 x,2 x,6 x,9 x,13 v,0,0,7,1 c,0,0,6,5 l,0,-1 q,0,4 a,5,0 v,0,0,5,1 x,1 x,2 x,3 x,4 x,6 x,7
o,0,0,4,1 o,6,0,6,1 x,2 x,7 v,0,0,5,2 c,0,0,4,5 l,0,-1 q,0,5 a,5,0 v,0,0,3,2 x,1 x,2 x,3 x,4 x,6 x,7
c,0,0,2,1 c,6,0,4,1 x,2 x,7 v,0,0,3,1 c,0,0,2,5 l,0,-1 q,0,4 a,5,0 v,0,0,1,1 x,1 x,2 x,3 x,4 x,6 x,7
c,0,0,0,0 x,1 x,6"

/-- The words. -/
noncomputable def ws : List Term := words% code

/-- The program of the kernel. -/
noncomputable def prog : Prog := prog% (lay.tab 14 gram) lay.k0 code

/-- The generators. -/
noncomputable def basis : ℕ → V := basis% lay.tab 14 gram

/-- **The coefficients of the sum of the traces.** -/
noncomputable def target : Target := target% targetOf "
0:3,256,-256,64;4,-256,256,-64 1:3,768,-896,320,-32 16:2,-512,512,-128;3,512,-512,128 17:2,-1280,1536,-576,64;3,512,-640,256,-32 18:2,-512,640,-256,32 32:2,-256,256,-64 33:2,-512,640,-256,32 65536:2,-1024,1280,-384;3,512,-1408,768,-96 65537:1,-3584,3328,-768;2,512,1024,-1024,192 65538:1,-1024,256,384,-128 65552:2,-256,512,-320,64;3,-512,640,-256,32 65553:1,-3840,5376,-2496,384;2,1024,-896,0,160,-32 65554:1,-512,128,512,-352,64 131072:1,256,-256,64;2,-1280,1664,-704,96;3,512,-256,-256,192,-32 131073:1,3328,-4736,2240,-352;2,-1024,384,768,-544,96 131074:1,512,-128,-512,352,-64 1048576:2,256,-256,64;3,256,-384,192,-32;4,-512,640,-256,32 1048577:2,-512,640,-256,32;3,512,-640,256,-32 1048592:2,256,-256,64;3,512,-640,256,-32 1048593:2,512,-640,256,-32 1114112:1,-256,256,-64;2,1024,-1536,768,-128;3,0,-384,512,-224,32 1114113:1,512,-640,256,-32;2,0,512,-768,384,-64 2097152:2,512,-640,256,-32;3,-512,640,-256,32"

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 8),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0

/-- The electron lines with the weights of the places of the external vertex. -/
def places : List (ℤ × List Point) := [
  (1, [.ph 0, .unit, .probe, .ph 1, .ph 1, .ph 0])]

/-- The program describes the words `ws`. -/
private theorem words_code : words code = some ws := by decide +kernel

/-- The program of the kernel belongs to `code`. -/
private theorem compile_code : (lay.tab 14 gram).compile code [⟨[], lay.k0⟩] = some prog := by
  decide +kernel

/-- The generators have the scalar products `gram`. -/
private theorem basis_eq : ∀ i < 5,
    basis i = .mk (compOf [(i, 1)]) ((lay.tab 14 gram).dots [(i, 1)]) := by decide +kernel

/-- The sizes of the numbers fit into the places. -/
theorem side : Side lay 14 gram ws lines 5 target := by constructor <;> decide +kernel

/-- **The test of the kernel**: the run of the program gives `target`. -/
private theorem run_eq : lay.run basis prog 931 target = true := by decide +kernel

/-- For each word its partner among the terms of the lines, the first letter, and the direction. -/
def hints : List (ℕ × ℕ × Bool) :=
  [(1, 10, true), (1, 10, true), (0, 10, true), (1, 12, true), (0, 12, true), (1, 12, true),
   (0, 12, true), (1, 12, true), (0, 12, true), (1, 12, true), (0, 12, true), (1, 12, true),
   (0, 12, true)]

/-- The words belong to the electron lines. -/
private theorem reads : FactorReads num [4, 5, 4, 4] hints places ws := by
  constructor <;> decide +kernel

/-- **The value of the factor.** -/
theorem value_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u gram) num x.2).sum =
      (([4, 5, 4, 4] : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  factor_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end Factor20

/-! ### Factor 21, with the letters of host 0 -/

namespace Factor21

/-- The momenta of the lines. -/
def lines : List (List (ℕ × ℤ)) := [[(0, 1)],
  [(0, 1), (3, 1)],
  [(0, 1), (3, 1), (4, 1)],
  [(0, 1), (4, 1)]]

/-- The scalar products of `p, k₁, …, k₄` as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (9, -1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (9, 1)],
   [(14, -1)]],
  [[(3, 1), (9, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (9, 1)],
   [(3, -2)],
   [(9, 1), (10, -1), (11, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(14, -1)],
   [(9, 1), (10, -1), (11, 1)],
   [(4, -2)]]]

/-- The places of the variables. -/
def lay : Lay where
  K := [(1, 0), (2, 0), (3, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0),
    (13, 0), (14, 0)]
  P := [(4, 0, 1)]
  a := 2
  n := 2
  W := 12
  N := 109

/-- The program. -/
def code : List LineTrace.Ins := code% codeOf lines "
v,0,0,7,0 l,0,-1 o,0,0,6,3 x,1 x,2 x,3 v,0,0,5,3 x,1 o,0,0,4,2 x,1 v,0,0,3,2 x,1 c,0,0,2,3 x,1
v,0,0,1,1 x,1 c,0,0,0,2 x,1"

/-- The words. -/
noncomputable def ws : List Term := words% code

/-- The program of the kernel. -/
noncomputable def prog : Prog := prog% (lay.tab 14 gram) lay.k0 code

/-- The generators. -/
noncomputable def basis : ℕ → V := basis% lay.tab 14 gram

/-- **The coefficients of the sum of the traces.** -/
noncomputable def target : Target := target% targetOf "
0:0,-8;1,-16,4;2,-8,4 256:0,-16,4;1,-32,20,-2 512:0,-8,4 268435456:0,4;1,8,-4 268435712:0,8,-4 4294967296:0,4;1,8,-4 4294967552:0,8,-4 4563402752:0,-8,4 68719476736:0,4;1,8,-4 68719476992:0,8,-4 68987912192:0,16,-12,2 73014444032:0,-8,4"

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 8),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0

/-- The electron lines with the weights of the places of the external vertex. -/
def places : List (ℤ × List Point) := [
  (1, [.ph 2, .ph 3, .ph 2, .ph 3])]

/-- The program describes the words `ws`. -/
private theorem words_code : words code = some ws := by decide +kernel

/-- The program of the kernel belongs to `code`. -/
private theorem compile_code : (lay.tab 14 gram).compile code [⟨[], lay.k0⟩] = some prog := by
  decide +kernel

/-- The generators have the scalar products `gram`. -/
private theorem basis_eq : ∀ i < 5,
    basis i = .mk (compOf [(i, 1)]) ((lay.tab 14 gram).dots [(i, 1)]) := by decide +kernel

/-- The sizes of the numbers fit into the places. -/
theorem side : Side lay 14 gram ws lines 5 target := by constructor <;> decide +kernel

/-- **The test of the kernel**: the run of the program gives `target`. -/
private theorem run_eq : lay.run basis prog 68 target = true := by decide +kernel

/-- For each word its partner among the terms of the lines, the first letter, and the direction. -/
def hints : List (ℕ × ℕ × Bool) := [(0, 0, false)]

/-- The words belong to the electron lines. -/
private theorem reads : FactorReads num [8, 9, 10] hints places ws := by
  constructor <;> decide +kernel

/-- **The value of the factor.** -/
theorem value_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u gram) num x.2).sum =
      (([8, 9, 10] : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  factor_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end Factor21

/-! ### Factor 22, with the letters of host 0 -/

namespace Factor22

/-- The momenta of the lines. -/
def lines : List (List (ℕ × ℤ)) := [[(0, 1)],
  [(0, 1), (1, 1)],
  [(0, 1), (1, 1), (2, 1)],
  [(0, 1), (2, 1)]]

/-- The scalar products of `p, k₁, …, k₄` as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (9, -1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (9, 1)],
   [(14, -1)]],
  [[(3, 1), (9, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (9, 1)],
   [(3, -2)],
   [(9, 1), (10, -1), (11, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(14, -1)],
   [(9, 1), (10, -1), (11, 1)],
   [(4, -2)]]]

/-- The places of the variables. -/
def lay : Lay where
  K := [(1, 0), (2, 0), (3, 0), (4, 0), (6, 1), (7, 1), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0),
    (13, 0), (14, 0)]
  P := [(5, 2, 1)]
  a := 5
  n := 4
  W := 35
  N := 1471

/-- The program. -/
def code : List LineTrace.Ins := code% codeOf lines "
v,0,0,12,0 o,1,0,12,4 o,1,0,12,4 l,1,8,-4 l,1,0,-8,4 a,1,0 v,0,0,10,0 l,4,8,-4 a,1,0 o,8,0,12,5
o,0,0,12,4 o,8,0,12,5 l,0,-1 a,2,0 v,0,0,12,0 o,6,0,9,0 o,1,0,11,0 x,2 x,3 x,4 x,5 x,6 x,7 x,8 x,9
x,10 x,11 x,12 x,13 x,14 x,15 x,16 x,17 v,0,0,10,1 c,0,0,9,5 q,0,4 a,4,0 v,0,0,8,1 q,0,4 q,5,4
v,0,0,9,1 c,0,0,8,5 q,0,4 a,4,0 v,0,0,7,1 x,1 x,2 x,3 x,5 x,6 x,8 x,9 x,10 x,12 x,13 c,0,0,6,4
c,5,0,8,4 x,2 x,6 x,9 x,13 v,0,0,7,1 c,0,0,6,5 l,0,-1 q,0,4 a,5,0 v,0,0,5,1 x,1 x,2 x,3 x,4 x,6 x,7
o,0,0,4,1 o,6,0,6,1 x,2 x,7 v,0,0,5,2 c,0,0,4,5 l,0,-1 q,0,5 a,5,0 v,0,0,3,2 x,1 x,2 x,3 x,4 x,6 x,7
c,0,0,2,0 c,6,0,4,0 x,2 x,7 v,0,0,3,3 c,0,0,2,5 l,0,-1 q,0,6 a,5,0 v,0,0,1,3 x,1 x,2 x,3 x,4 x,6 x,7
c,0,0,0,1 x,1 x,6"

/-- The words. -/
noncomputable def ws : List Term := words% code

/-- The program of the kernel. -/
noncomputable def prog : Prog := prog% (lay.tab 14 gram) lay.k0 code

/-- The generators. -/
noncomputable def basis : ℕ → V := basis% lay.tab 14 gram

/-- **The coefficients of the sum of the traces.** -/
noncomputable def target : Target := target% targetOf "
65536:3,-640,128;4,128 65537:3,512,-384,64 65552:2,-512,512,-128;3,128,-192,64 65553:1,1536;2,-4352,2816,-768,64;3,768,-384,64 65554:1,768;2,-768,384,-64 65568:2,-768,768,-192;3,256,-256,64 65569:1,768;2,-2048,1664,-448,32 65584:2,-256,256,-64 131072:2,1024,-128;3,-768,384,-64 131073:2,-512,384,-64 131088:2,1152,-320,64;3,-768,384,-64 131089:1,-768;2,768,-384,64 131104:2,256,-256,64 196608:1,-384;2,640,-384,64 1048576:3,-384,-128,64;4,384,-128 1048577:2,512,-256;3,1664,-1600,448,-32;4,-512,384,-64 1048578:2,-768,640,-128;3,1024,-768,128 1048579:2,-512,384,-64 1048592:2,-512,512,-128;3,640,-704,192;4,-256,256,-64 1048593:1,1536;2,-5376,3712,-960,64;3,3072,-2432,576,-32 1048594:1,768;2,-2816,2176,-512,32 1048608:2,-768,768,-192;3,512,-512,128 1048609:1,768;2,-2560,2048,-512,32 1048624:2,-256,256,-64 1114112:2,-1280,1536,-448;3,6400,-5888,1792,-128;4,-512,384,-128 1114113:1,-4608,3840,-768;2,-4736,4672,-1792,224;3,0,-384,384,-64 1114114:1,-3072,2304,-128,-128;2,512,512,-768,192 1114115:1,0,-512,512,-128 1114128:2,-512,1024,-512,64;3,-512,128,64 1114129:1,-18432,16640,-4864,384;2,4864,-2560,-384,352,-32 1114130:1,0,-2048,2304,-768,64 1114144:2,256,0,-192,64 1114145:1,0,-512,512,-128 1179648:1,896,-512,128;2,-9088,7808,-2112,128;3,1024,-384,-128,64 1179649:1,7168,-5760,1408,-64;2,-1024,-128,640,-192 1179650:1,0,512,-512,128 1179664:1,512,-512,128;2,-512,0,384,-128 1179665:1,0,512,-512,128 1245184:1,512,-512,128 2097152:2,-768,-128,64;3,2304,-1024,256,-32;4,-1536,1152,-320,32
2097153:2,-896,192,-128,32;3,512,-384,192,-32 2097154:2,1024,-768,128 2097168:2,128,-960,256;3,1024,-640,192,-32 2097169:1,-768;2,3072,-2432,576,-32 2097184:2,512,-512,128 2162688:1,-128,512,-128;2,7808,-8320,2496,-160;3,-256,-256,768,-352,32 2162689:1,6656,-5248,1280,-64;2,-2304,2816,-1856,608,-64 2162690:1,0,512,-512,128 2162704:1,-512,512,-128;2,256,-256,64 2162705:1,0,512,-512,128 2228224:1,-1536,1536,-384;2,256,256,-448,128 2228225:1,0,-512,512,-128 3145728:1,-384;2,1920,-896,256,-32;3,-1536,1152,-320,32 3145729:2,-512,384,-64 3145744:2,-256,256,-64 3211264:1,1024,-1024,256;2,-256,0,192,-64"

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 8),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0

/-- The electron lines with the weights of the places of the external vertex. -/
def places : List (ℤ × List Point) := [
  (1, [.ph 0, .unit, .probe, .ph 1, .ph 0, .ph 1])]

/-- The program describes the words `ws`. -/
private theorem words_code : words code = some ws := by decide +kernel

/-- The program of the kernel belongs to `code`. -/
private theorem compile_code : (lay.tab 14 gram).compile code [⟨[], lay.k0⟩] = some prog := by
  decide +kernel

/-- The generators have the scalar products `gram`. -/
private theorem basis_eq : ∀ i < 5,
    basis i = .mk (compOf [(i, 1)]) ((lay.tab 14 gram).dots [(i, 1)]) := by decide +kernel

/-- The sizes of the numbers fit into the places. -/
theorem side : Side lay 14 gram ws lines 5 target := by constructor <;> decide +kernel

/-- **The test of the kernel**: the run of the program gives `target`. -/
private theorem run_eq : lay.run basis prog 931 target = true := by decide +kernel

/-- For each word its partner among the terms of the lines, the first letter, and the direction. -/
def hints : List (ℕ × ℕ × Bool) :=
  [(1, 10, true), (1, 10, true), (0, 10, true), (1, 12, true), (0, 12, true), (1, 12, true),
   (0, 12, true), (1, 12, true), (0, 12, true), (1, 12, true), (0, 12, true), (1, 12, true),
   (0, 12, true)]

/-- The words belong to the electron lines. -/
private theorem reads : FactorReads num [6, 5, 4, 4] hints places ws := by
  constructor <;> decide +kernel

/-- **The value of the factor.** -/
theorem value_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u gram) num x.2).sum =
      (([6, 5, 4, 4] : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  factor_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end Factor22

/-! ### Factor 23, with the letters of host 0 -/

namespace Factor23

/-- The momenta of the lines. -/
def lines : List (List (ℕ × ℤ)) := [[(0, 1)],
  [(0, 1), (1, 1)]]

/-- The scalar products of `p, k₁, …, k₄` as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (9, -1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (9, 1)],
   [(14, -1)]],
  [[(3, 1), (9, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (9, 1)],
   [(3, -2)],
   [(9, 1), (10, -1), (11, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(14, -1)],
   [(9, 1), (10, -1), (11, 1)],
   [(4, -2)]]]

/-- The places of the variables. -/
def lay : Lay where
  K := [(1, 0), (2, 0), (3, 0), (4, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0),
    (13, 0), (14, 0)]
  P := [(5, 3, 1)]
  a := 4
  n := 3
  W := 25
  N := 877

/-- The program. -/
def code : List LineTrace.Ins := code% codeOf lines "
v,0,0,12,0 o,1,0,9,4 o,1,0,11,4 l,1,8,-4 l,1,0,-8,4 a,1,0 v,0,0,7,0 l,4,8,-4 a,1,0 o,8,0,11,5
o,0,0,10,4 o,8,0,10,5 l,0,-1 a,2,0 v,0,0,9,0 o,6,0,6,0 o,1,0,8,0 x,2 x,3 x,4 x,5 x,6 x,7 x,8 x,9
x,10 x,11 x,12 x,13 x,14 x,15 x,16 x,17 v,0,0,7,1 c,0,0,6,5 q,0,4 a,4,0 v,0,0,5,1 q,0,4 q,5,4
v,0,0,6,1 c,0,0,5,5 q,0,4 a,4,0 v,0,0,4,1 x,1 x,2 x,3 x,5 x,6 x,8 x,9 x,10 x,12 x,13 c,0,0,3,4
c,5,0,5,4 x,2 x,6 x,9 x,13 v,0,0,4,1 c,0,0,3,5 l,0,-1 q,0,4 a,5,0 v,0,0,2,1 q,0,4 q,6,4 v,0,0,3,1
c,0,0,2,5 l,0,-1 q,0,4 a,5,0 v,0,0,1,1 x,1 x,2 x,3 x,4 x,6 x,7 x,9 x,10 x,11 x,12 x,14 x,15
c,0,0,0,0 x,1 x,6 x,9 x,14"

/-- The words. -/
noncomputable def ws : List Term := words% code

/-- The program of the kernel. -/
noncomputable def prog : Prog := prog% (lay.tab 14 gram) lay.k0 code

/-- The generators. -/
noncomputable def basis : ℕ → V := basis% lay.tab 14 gram

/-- **The coefficients of the sum of the traces.** -/
noncomputable def target : Target := target% targetOf "
0:2,-256,384,-128;3,-512,256 1:1,-1792,1664,-384;2,1024,-384,-192,64 2:1,-512,128,192,-64"

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 8),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0

/-- The electron lines with the weights of the places of the external vertex. -/
def places : List (ℤ × List Point) := [
  (1, [.ph 0, .unit, .probe, .unit, .ph 0])]

/-- The program describes the words `ws`. -/
private theorem words_code : words code = some ws := by decide +kernel

/-- The program of the kernel belongs to `code`. -/
private theorem compile_code : (lay.tab 14 gram).compile code [⟨[], lay.k0⟩] = some prog := by
  decide +kernel

/-- The generators have the scalar products `gram`. -/
private theorem basis_eq : ∀ i < 5,
    basis i = .mk (compOf [(i, 1)]) ((lay.tab 14 gram).dots [(i, 1)]) := by decide +kernel

/-- The sizes of the numbers fit into the places. -/
theorem side : Side lay 14 gram ws lines 3 target := by constructor <;> decide +kernel

/-- **The test of the kernel**: the run of the program gives `target`. -/
private theorem run_eq : lay.run basis prog 555 target = true := by decide +kernel

/-- For each word its partner among the terms of the lines, the first letter, and the direction. -/
def hints : List (ℕ × ℕ × Bool) :=
  [(0, 0, false), (1, 0, false), (0, 0, false), (6, 0, false), (6, 0, false), (3, 0, false),
   (2, 0, false), (3, 0, false), (2, 0, false), (0, 0, false), (0, 0, false)]

/-- The words belong to the electron lines. -/
private theorem reads : FactorReads num [4, 4] hints places ws := by constructor <;> decide +kernel

/-- **The value of the factor.** -/
theorem value_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u gram) num x.2).sum =
      (([4, 4] : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  factor_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end Factor23

/-! ### Factor 24, with the letters of host 0 -/

namespace Factor24

/-- The momenta of the lines. -/
def lines : List (List (ℕ × ℤ)) := [[(0, 1)],
  [(0, 1), (2, 1)],
  [(0, 1), (2, 1), (3, 1)],
  [(0, 1), (3, 1)]]

/-- The scalar products of `p, k₁, …, k₄` as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (9, -1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (9, 1)],
   [(14, -1)]],
  [[(3, 1), (9, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (9, 1)],
   [(3, -2)],
   [(9, 1), (10, -1), (11, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(14, -1)],
   [(9, 1), (10, -1), (11, 1)],
   [(4, -2)]]]

/-- The places of the variables. -/
def lay : Lay where
  K := [(1, 0), (2, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0),
    (13, 0), (14, 0)]
  P := [(3, 0, 1)]
  a := 2
  n := 2
  W := 12
  N := 109

/-- The program. -/
def code : List LineTrace.Ins := code% codeOf lines "
v,0,0,7,0 l,0,-1 o,0,0,6,2 x,1 x,2 x,3 v,0,0,5,3 x,1 o,0,0,4,1 x,1 v,0,0,3,2 x,1 c,0,0,2,2 x,1
v,0,0,1,1 x,1 c,0,0,0,1 x,1"

/-- The words. -/
noncomputable def ws : List Term := words% code

/-- The program of the kernel. -/
noncomputable def prog : Prog := prog% (lay.tab 14 gram) lay.k0 code

/-- The generators. -/
noncomputable def basis : ℕ → V := basis% lay.tab 14 gram

/-- **The coefficients of the sum of the traces.** -/
noncomputable def target : Target := target% targetOf "
0:0,-8;1,-16,4;2,-8,4 16:0,-16,4;1,-32,20,-2 32:0,-8,4 1048576:0,4;1,8,-4 1048592:0,8,-4 16777216:0,4;1,8,-4 16777232:0,8,-4 17825792:0,-8,4 268435456:0,4;1,8,-4 268435472:0,8,-4 269484032:0,16,-12,2 285212672:0,-8,4"

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 8),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0

/-- The electron lines with the weights of the places of the external vertex. -/
def places : List (ℤ × List Point) := [
  (1, [.ph 1, .ph 2, .ph 1, .ph 2])]

/-- The program describes the words `ws`. -/
private theorem words_code : words code = some ws := by decide +kernel

/-- The program of the kernel belongs to `code`. -/
private theorem compile_code : (lay.tab 14 gram).compile code [⟨[], lay.k0⟩] = some prog := by
  decide +kernel

/-- The generators have the scalar products `gram`. -/
private theorem basis_eq : ∀ i < 5,
    basis i = .mk (compOf [(i, 1)]) ((lay.tab 14 gram).dots [(i, 1)]) := by decide +kernel

/-- The sizes of the numbers fit into the places. -/
theorem side : Side lay 14 gram ws lines 5 target := by constructor <;> decide +kernel

/-- **The test of the kernel**: the run of the program gives `target`. -/
private theorem run_eq : lay.run basis prog 68 target = true := by decide +kernel

/-- For each word its partner among the terms of the lines, the first letter, and the direction. -/
def hints : List (ℕ × ℕ × Bool) := [(0, 0, false)]

/-- The words belong to the electron lines. -/
private theorem reads : FactorReads num [6, 7, 8] hints places ws := by
  constructor <;> decide +kernel

/-- **The value of the factor.** -/
theorem value_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u gram) num x.2).sum =
      (([6, 7, 8] : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  factor_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end Factor24

/-! ### Factor 25, with the letters of host 0 -/

namespace Factor25

/-- The momenta of the lines. -/
def lines : List (List (ℕ × ℤ)) := [[(0, 1)],
  [(0, 1), (3, 1)],
  [(0, 1), (3, 1), (4, 1)]]

/-- The scalar products of `p, k₁, …, k₄` as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (9, -1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (9, 1)],
   [(14, -1)]],
  [[(3, 1), (9, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (9, 1)],
   [(3, -2)],
   [(9, 1), (10, -1), (11, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(14, -1)],
   [(9, 1), (10, -1), (11, 1)],
   [(4, -2)]]]

/-- The places of the variables. -/
def lay : Lay where
  K := [(1, 0), (2, 0), (3, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0),
    (13, 0), (14, 0)]
  P := [(4, 0, 1)]
  a := 2
  n := 2
  W := 12
  N := 109

/-- The program. -/
def code : List LineTrace.Ins := code% codeOf lines "
v,0,0,7,0 l,0,-1 o,0,0,6,2 x,1 x,2 x,3 v,0,0,5,1 x,1 o,0,0,4,3 x,1 v,0,0,3,2 x,1 c,0,0,2,3 x,1
v,0,0,1,1 x,1 c,0,0,0,2 x,1"

/-- The words. -/
noncomputable def ws : List Term := words% code

/-- The program of the kernel. -/
noncomputable def prog : Prog := prog% (lay.tab 14 gram) lay.k0 code

/-- The generators. -/
noncomputable def basis : ℕ → V := basis% lay.tab 14 gram

/-- **The coefficients of the sum of the traces.** -/
noncomputable def target : Target := target% targetOf "
0:0,-8;1,-8,4 256:0,-8,4;1,-8,8,-2 268435456:0,8 4294967296:0,8,-4 4294967552:0,8,-8,2 4563402752:0,-8,8,-2 68987912192:0,8,-8,2"

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 8),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0

/-- The electron lines with the weights of the places of the external vertex. -/
def places : List (ℤ × List Point) := [
  (1, [.ph 2, .ph 3, .ph 3, .ph 2])]

/-- The program describes the words `ws`. -/
private theorem words_code : words code = some ws := by decide +kernel

/-- The program of the kernel belongs to `code`. -/
private theorem compile_code : (lay.tab 14 gram).compile code [⟨[], lay.k0⟩] = some prog := by
  decide +kernel

/-- The generators have the scalar products `gram`. -/
private theorem basis_eq : ∀ i < 5,
    basis i = .mk (compOf [(i, 1)]) ((lay.tab 14 gram).dots [(i, 1)]) := by decide +kernel

/-- The sizes of the numbers fit into the places. -/
theorem side : Side lay 14 gram ws lines 5 target := by constructor <;> decide +kernel

/-- **The test of the kernel**: the run of the program gives `target`. -/
private theorem run_eq : lay.run basis prog 68 target = true := by decide +kernel

/-- For each word its partner among the terms of the lines, the first letter, and the direction. -/
def hints : List (ℕ × ℕ × Bool) := [(0, 0, false)]

/-- The words belong to the electron lines. -/
private theorem reads : FactorReads num [8, 9, 8] hints places ws := by
  constructor <;> decide +kernel

/-- **The value of the factor.** -/
theorem value_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u gram) num x.2).sum =
      (([8, 9, 8] : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  factor_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end Factor25

/-! ### Factor 26, with the letters of host 0 -/

namespace Factor26

/-- The momenta of the lines. -/
def lines : List (List (ℕ × ℤ)) := [[(0, 1)],
  [(0, 1), (2, 1)],
  [(0, 1), (2, 1), (3, 1)]]

/-- The scalar products of `p, k₁, …, k₄` as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (9, -1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (9, 1)],
   [(14, -1)]],
  [[(3, 1), (9, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (9, 1)],
   [(3, -2)],
   [(9, 1), (10, -1), (11, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(14, -1)],
   [(9, 1), (10, -1), (11, 1)],
   [(4, -2)]]]

/-- The places of the variables. -/
def lay : Lay where
  K := [(1, 0), (2, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0),
    (13, 0), (14, 0)]
  P := [(3, 0, 1)]
  a := 2
  n := 2
  W := 12
  N := 109

/-- The program. -/
def code : List LineTrace.Ins := code% codeOf lines "
v,0,0,7,0 l,0,-1 o,0,0,6,1 x,1 x,2 x,3 v,0,0,5,1 x,1 o,0,0,4,2 x,1 v,0,0,3,2 x,1 c,0,0,2,2 x,1
v,0,0,1,1 x,1 c,0,0,0,1 x,1"

/-- The words. -/
noncomputable def ws : List Term := words% code

/-- The program of the kernel. -/
noncomputable def prog : Prog := prog% (lay.tab 14 gram) lay.k0 code

/-- The generators. -/
noncomputable def basis : ℕ → V := basis% lay.tab 14 gram

/-- **The coefficients of the sum of the traces.** -/
noncomputable def target : Target := target% targetOf "
0:0,-8;1,-8,4 16:0,-8,4;1,-8,8,-2 1048576:0,8 16777216:0,8,-4 16777232:0,8,-8,2 17825792:0,-8,8,-2 269484032:0,8,-8,2"

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 8),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0

/-- The electron lines with the weights of the places of the external vertex. -/
def places : List (ℤ × List Point) := [
  (1, [.ph 1, .ph 2, .ph 2, .ph 1])]

/-- The program describes the words `ws`. -/
private theorem words_code : words code = some ws := by decide +kernel

/-- The program of the kernel belongs to `code`. -/
private theorem compile_code : (lay.tab 14 gram).compile code [⟨[], lay.k0⟩] = some prog := by
  decide +kernel

/-- The generators have the scalar products `gram`. -/
private theorem basis_eq : ∀ i < 5,
    basis i = .mk (compOf [(i, 1)]) ((lay.tab 14 gram).dots [(i, 1)]) := by decide +kernel

/-- The sizes of the numbers fit into the places. -/
theorem side : Side lay 14 gram ws lines 5 target := by constructor <;> decide +kernel

/-- **The test of the kernel**: the run of the program gives `target`. -/
private theorem run_eq : lay.run basis prog 68 target = true := by decide +kernel

/-- For each word its partner among the terms of the lines, the first letter, and the direction. -/
def hints : List (ℕ × ℕ × Bool) := [(0, 0, false)]

/-- The words belong to the electron lines. -/
private theorem reads : FactorReads num [6, 7, 6] hints places ws := by
  constructor <;> decide +kernel

/-- **The value of the factor.** -/
theorem value_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u gram) num x.2).sum =
      (([6, 7, 6] : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  factor_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end Factor26

/-! ### Factor 27, with the letters of host 0 -/

namespace Factor27

/-- The momenta of the lines. -/
def lines : List (List (ℕ × ℤ)) := [[(0, 1)],
  [(0, 1), (4, 1)]]

/-- The scalar products of `p, k₁, …, k₄` as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (9, -1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (9, 1)],
   [(14, -1)]],
  [[(3, 1), (9, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (9, 1)],
   [(3, -2)],
   [(9, 1), (10, -1), (11, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(14, -1)],
   [(9, 1), (10, -1), (11, 1)],
   [(4, -2)]]]

/-- The places of the variables. -/
def lay : Lay where
  K := [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (12, 0),
    (13, 0), (14, 0)]
  P := [(11, 1, 1)]
  a := 1
  n := 1
  W := 6
  N := 37

/-- The program. -/
def code : List LineTrace.Ins := code% codeOf lines "
v,0,0,4,0 l,0,-1 o,0,0,3,3 x,1 x,2 x,3 v,0,0,2,1 q,0,10 v,0,0,1,1 x,1 x,3 c,0,0,0,3 x,1 x,3"

/-- The words. -/
noncomputable def ws : List Term := words% code

/-- The program of the kernel. -/
noncomputable def prog : Prog := prog% (lay.tab 14 gram) lay.k0 code

/-- The generators. -/
noncomputable def basis : ℕ → V := basis% lay.tab 14 gram

/-- **The coefficients of the sum of the traces.** -/
noncomputable def target : Target := target% targetOf "
0:0,-4;1,4 4096:0,-4,2"

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 8),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0

/-- The electron lines with the weights of the places of the external vertex. -/
def places : List (ℤ × List Point) := [
  (1, [.ph 3, .unit, .ph 3])]

/-- The program describes the words `ws`. -/
private theorem words_code : words code = some ws := by decide +kernel

/-- The program of the kernel belongs to `code`. -/
private theorem compile_code : (lay.tab 14 gram).compile code [⟨[], lay.k0⟩] = some prog := by
  decide +kernel

/-- The generators have the scalar products `gram`. -/
private theorem basis_eq : ∀ i < 5,
    basis i = .mk (compOf [(i, 1)]) ((lay.tab 14 gram).dots [(i, 1)]) := by decide +kernel

/-- The sizes of the numbers fit into the places. -/
theorem side : Side lay 14 gram ws lines 3 target := by constructor <;> decide +kernel

/-- **The test of the kernel**: the run of the program gives `target`. -/
private theorem run_eq : lay.run basis prog 23 target = true := by decide +kernel

/-- For each word its partner among the terms of the lines, the first letter, and the direction. -/
def hints : List (ℕ × ℕ × Bool) := [(0, 0, false)]

/-- The words belong to the electron lines. -/
private theorem reads : FactorReads num [10] hints places ws := by constructor <;> decide +kernel

/-- **The value of the factor.** -/
theorem value_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u gram) num x.2).sum =
      (([10] : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  factor_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end Factor27

/-! ### Factor 28, with the letters of host 0 -/

namespace Factor28

/-- The momenta of the lines. -/
def lines : List (List (ℕ × ℤ)) := [[(0, 1)],
  [(0, 1), (2, 1)]]

/-- The scalar products of `p, k₁, …, k₄` as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (9, -1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (9, 1)],
   [(14, -1)]],
  [[(3, 1), (9, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (9, 1)],
   [(3, -2)],
   [(9, 1), (10, -1), (11, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(14, -1)],
   [(9, 1), (10, -1), (11, 1)],
   [(4, -2)]]]

/-- The places of the variables. -/
def lay : Lay where
  K := [(1, 0), (3, 0), (4, 0), (5, 0), (6, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0),
    (14, 0)]
  P := [(2, 0, 1), (7, 0, 2)]
  a := 1
  n := 1
  W := 5
  N := 31

/-- The program. -/
def code : List LineTrace.Ins := code% codeOf lines "
v,0,0,3,0 o,0,0,2,1 x,1 x,2 v,0,0,1,1 x,1 c,0,0,0,1 x,1"

/-- The words. -/
noncomputable def ws : List Term := words% code

/-- The program of the kernel. -/
noncomputable def prog : Prog := prog% (lay.tab 14 gram) lay.k0 code

/-- The generators. -/
noncomputable def basis : ℕ → V := basis% lay.tab 14 gram

/-- **The coefficients of the sum of the traces.** -/
noncomputable def target : Target := target% targetOf "
0:0,2;1,2,-1;16,-2,1"

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 8),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0

/-- The electron lines with the weights of the places of the external vertex. -/
def places : List (ℤ × List Point) := [
  (1, [.ph 1, .ph 1])]

/-- The program describes the words `ws`. -/
private theorem words_code : words code = some ws := by decide +kernel

/-- The program of the kernel belongs to `code`. -/
private theorem compile_code : (lay.tab 14 gram).compile code [⟨[], lay.k0⟩] = some prog := by
  decide +kernel

/-- The generators have the scalar products `gram`. -/
private theorem basis_eq : ∀ i < 5,
    basis i = .mk (compOf [(i, 1)]) ((lay.tab 14 gram).dots [(i, 1)]) := by decide +kernel

/-- The sizes of the numbers fit into the places. -/
theorem side : Side lay 14 gram ws lines 3 target := by constructor <;> decide +kernel

/-- **The test of the kernel**: the run of the program gives `target`. -/
private theorem run_eq : lay.run basis prog 19 target = true := by decide +kernel

/-- For each word its partner among the terms of the lines, the first letter, and the direction. -/
def hints : List (ℕ × ℕ × Bool) := [(0, 0, false)]

/-- The words belong to the electron lines. -/
private theorem reads : FactorReads num [6] hints places ws := by constructor <;> decide +kernel

/-- **The value of the factor.** -/
theorem value_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u gram) num x.2).sum =
      (([6] : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  factor_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end Factor28

/-! ### Factor 29, with the letters of host 0 -/

namespace Factor29

/-- The momenta of the lines. -/
def lines : List (List (ℕ × ℤ)) := [[(0, 1)],
  [(0, 1), (3, 1)]]

/-- The scalar products of `p, k₁, …, k₄` as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (9, -1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (9, 1)],
   [(14, -1)]],
  [[(3, 1), (9, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (9, 1)],
   [(3, -2)],
   [(9, 1), (10, -1), (11, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(14, -1)],
   [(9, 1), (10, -1), (11, 1)],
   [(4, -2)]]]

/-- The places of the variables. -/
def lay : Lay where
  K := [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (10, 0), (11, 0), (12, 0),
    (13, 0), (14, 0)]
  P := [(9, 1, 1)]
  a := 1
  n := 1
  W := 6
  N := 37

/-- The program. -/
def code : List LineTrace.Ins := code% codeOf lines "
v,0,0,4,0 l,0,-1 o,0,0,3,2 x,1 x,2 x,3 v,0,0,2,1 q,0,8 v,0,0,1,1 x,1 x,3 c,0,0,0,2 x,1 x,3"

/-- The words. -/
noncomputable def ws : List Term := words% code

/-- The program of the kernel. -/
noncomputable def prog : Prog := prog% (lay.tab 14 gram) lay.k0 code

/-- The generators. -/
noncomputable def basis : ℕ → V := basis% lay.tab 14 gram

/-- **The coefficients of the sum of the traces.** -/
noncomputable def target : Target := target% targetOf "
0:0,-4;1,4 256:0,-4,2"

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 8),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0

/-- The electron lines with the weights of the places of the external vertex. -/
def places : List (ℤ × List Point) := [
  (1, [.ph 2, .unit, .ph 2])]

/-- The program describes the words `ws`. -/
private theorem words_code : words code = some ws := by decide +kernel

/-- The program of the kernel belongs to `code`. -/
private theorem compile_code : (lay.tab 14 gram).compile code [⟨[], lay.k0⟩] = some prog := by
  decide +kernel

/-- The generators have the scalar products `gram`. -/
private theorem basis_eq : ∀ i < 5,
    basis i = .mk (compOf [(i, 1)]) ((lay.tab 14 gram).dots [(i, 1)]) := by decide +kernel

/-- The sizes of the numbers fit into the places. -/
theorem side : Side lay 14 gram ws lines 3 target := by constructor <;> decide +kernel

/-- **The test of the kernel**: the run of the program gives `target`. -/
private theorem run_eq : lay.run basis prog 23 target = true := by decide +kernel

/-- For each word its partner among the terms of the lines, the first letter, and the direction. -/
def hints : List (ℕ × ℕ × Bool) := [(0, 0, false)]

/-- The words belong to the electron lines. -/
private theorem reads : FactorReads num [8] hints places ws := by constructor <;> decide +kernel

/-- **The value of the factor.** -/
theorem value_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u gram) num x.2).sum =
      (([8] : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  factor_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end Factor29

/-! ### Factor 30, with the letters of host 0 -/

namespace Factor30

/-- The momenta of the lines. -/
def lines : List (List (ℕ × ℤ)) := [[(0, 1)],
  [(0, 1), (1, 1)],
  [(0, 1), (1, 1), (2, 1)]]

/-- The scalar products of `p, k₁, …, k₄` as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (9, -1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (9, 1)],
   [(14, -1)]],
  [[(3, 1), (9, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (9, 1)],
   [(3, -2)],
   [(9, 1), (10, -1), (11, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(14, -1)],
   [(9, 1), (10, -1), (11, 1)],
   [(4, -2)]]]

/-- The places of the variables. -/
def lay : Lay where
  K := [(1, 0), (2, 0), (3, 0), (4, 0), (6, 1), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0),
    (13, 0), (14, 0)]
  P := [(5, 3, 1)]
  a := 5
  n := 4
  W := 38
  N := 1825

/-- The program. -/
def code : List LineTrace.Ins := code% codeOf lines "
v,0,0,12,0 o,1,0,12,4 o,1,0,12,4 l,1,-8,4 l,1,0,8,-4 a,1,0 v,0,0,11,0 l,4,-8,4 a,1,0 o,8,0,12,5
o,0,0,12,4 o,8,0,12,5 l,0,-1 a,2,0 v,0,0,12,0 o,6,0,10,0 o,1,0,12,0 x,2 x,3 x,4 x,5 x,6 x,7 x,8 x,9
x,10 x,11 x,12 x,13 x,14 x,15 x,16 x,17 v,0,0,11,1 c,0,0,10,5 l,0,-1 q,0,4 a,5,0 v,0,0,9,1 q,0,4
q,6,4 v,0,0,10,1 c,0,0,9,5 l,0,-1 q,0,4 a,5,0 v,0,0,8,1 q,0,4 q,6,4 v,0,0,9,1 c,0,0,8,5 l,0,-1 q,0,4
a,5,0 v,0,0,7,1 x,1 x,2 x,3 x,4 x,6 x,7 x,9 x,10 x,11 x,12 x,14 x,15 x,17 x,18 x,19 x,20 x,22 x,23
c,0,0,6,4 c,6,0,8,4 x,2 x,7 x,10 x,15 x,18 x,23 v,0,0,7,1 c,0,0,6,5 q,0,4 a,4,0 v,0,0,5,1 x,1 x,2
x,3 x,5 x,6 o,0,0,4,1 o,5,0,6,1 x,2 x,6 v,0,0,5,2 c,0,0,4,5 q,0,5 a,4,0 v,0,0,3,2 x,1 x,2 x,3 x,5
x,6 c,0,0,2,1 c,5,0,4,1 x,2 x,6 v,0,0,3,1 c,0,0,2,5 q,0,4 a,4,0 v,0,0,1,1 x,1 x,2 x,3 x,5 x,6
c,0,0,0,0 x,1 x,5"

/-- The words. -/
noncomputable def ws : List Term := words% code

/-- The program of the kernel. -/
noncomputable def prog : Prog := prog% (lay.tab 14 gram) lay.k0 code

/-- The generators. -/
noncomputable def basis : ℕ → V := basis% lay.tab 14 gram

/-- **The coefficients of the sum of the traces.** -/
noncomputable def target : Target := target% targetOf "
0:3,-512,512,-128;4,256,-384,128;5,-256,512,-256,32 1:3,-512,1024,-512,64;4,-256,-128,192,-32 2:3,512,-384,64 16:2,1024,-1024,256;3,-1536,1536,-384;4,512,-768,320,-32 17:2,2560,-3072,1152,-128;3,-768,1152,-512,64 18:2,1024,-1280,512,-64 32:2,512,-512,128;3,-256,256,-64 33:2,1024,-1280,512,-64 65536:2,2560,-3072,896;3,-1536,3456,-1728,192;4,1536,-2560,1280,-192 65537:1,7168,-6656,1536;2,-2048,-1280,2048,-448;3,-512,1920,-1344,256 65538:1,2048,-512,-768,256;2,-512,-128,448,-128 65552:2,1024,-1536,768,-128;3,1792,-2432,1088,-160 65553:1,8192,-11264,5120,-768;2,-3840,4608,-1472,-64,64;3,0,512,-768,384,-64 65554:1,0,1024,-1536,768,-128;2,0,-512,768,-384,64 131072:1,-1024,1024,-256;2,3328,-4096,1600,-192;3,-1792,1920,-320,-224,64;4,0,512,-768,384,-64 131073:1,-6144,8704,-4096,640;2,2304,-1664,-832,928,-192;3,0,-1024,1536,-768,128 131074:1,0,-1024,1536,-768,128;2,0,512,-768,384,-64 1048576:2,-512,512,-128;3,-768,896,-384,64;4,1280,-1408,512,-64 1048577:2,1024,-1280,512,-64;3,-2048,2304,-832,96 1048592:2,-512,512,-128;3,-1280,1664,-704,96 1048593:2,-1024,1280,-512,64 1114112:1,1024,-1024,256;2,-3328,4352,-1856,256;3,0,512,-768,384,-64;4,0,-512,768,-384,64 1114113:1,-2048,2560,-1024,128;2,1536,-2944,2304,-864,128;3,0,512,-768,384,-64 2097152:2,-1024,1280,-512,64;3,1536,-1920,768,-96"

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 8),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0

/-- The electron lines with the weights of the places of the external vertex. -/
def places : List (ℤ × List Point) := [
  (1, [.ph 0, .unit, .unit, .probe, .ph 1, .ph 1, .ph 0])]

/-- The program describes the words `ws`. -/
private theorem words_code : words code = some ws := by decide +kernel

/-- The program of the kernel belongs to `code`. -/
private theorem compile_code : (lay.tab 14 gram).compile code [⟨[], lay.k0⟩] = some prog := by
  decide +kernel

/-- The generators have the scalar products `gram`. -/
private theorem basis_eq : ∀ i < 5,
    basis i = .mk (compOf [(i, 1)]) ((lay.tab 14 gram).dots [(i, 1)]) := by decide +kernel

/-- The sizes of the numbers fit into the places. -/
theorem side : Side lay 14 gram ws lines 5 target := by constructor <;> decide +kernel

/-- **The test of the kernel**: the run of the program gives `target`. -/
private theorem run_eq : lay.run basis prog 1155 target = true := by decide +kernel

/-- For each word its partner among the terms of the lines, the first letter, and the direction. -/
def hints : List (ℕ × ℕ × Bool) :=
  [(1, 11, true), (1, 11, true), (0, 11, true), (1, 13, true), (0, 13, true), (1, 13, true),
   (0, 13, true), (1, 13, true), (0, 13, true), (1, 13, true), (0, 13, true), (1, 13, true),
   (0, 13, true), (1, 13, true), (0, 13, true)]

/-- The words belong to the electron lines. -/
private theorem reads : FactorReads num [4, 5, 4, 4] hints places ws := by
  constructor <;> decide +kernel

/-- **The value of the factor.** -/
theorem value_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u gram) num x.2).sum =
      (([4, 5, 4, 4] : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  factor_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end Factor30

end QED.FourLoop.GroupV.SetThree.Traces

end
