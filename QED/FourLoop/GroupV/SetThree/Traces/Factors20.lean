/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Factor
public meta import QED.FourLoop.LineTrace.Text

/-!
# The factors of the counterterm products, part 20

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

/-! ### Factor 49, with the letters of host 0 -/

namespace Factor49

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
  (1, [.ph 0, .ph 1, .ph 1, .probe, .unit, .ph 0])]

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
  [(0, 0, false), (1, 0, false), (0, 0, false), (8, 0, false), (8, 0, false), (5, 0, false),
   (4, 0, false), (5, 0, false), (4, 0, false), (2, 0, false), (2, 0, false), (0, 0, false),
   (0, 0, false)]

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

end Factor49

/-! ### Factor 50, with the letters of host 0 -/

namespace Factor50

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
  K := [(1, 0), (2, 0), (3, 0), (4, 0), (5, 1), (6, 1), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0),
    (13, 0), (14, 0)]
  P := [(7, 2, 1)]
  a := 5
  n := 4
  W := 35
  N := 1471

/-- The program. -/
def code : List LineTrace.Ins := code% codeOf lines "
v,0,0,12,0 o,1,0,12,4 o,1,0,12,4 l,1,8,-4 l,1,0,-8,4 a,1,0 v,0,0,10,0 l,4,8,-4 a,1,0 o,8,0,12,5
o,0,0,12,4 o,8,0,12,5 l,0,-1 a,2,0 v,0,0,12,0 o,6,0,9,1 o,1,0,11,1 x,2 x,3 x,4 x,5 x,6 x,7 x,8 x,9
x,10 x,11 x,12 x,13 x,14 x,15 x,16 x,17 v,0,0,10,3 c,0,0,9,5 q,0,6 a,4,0 v,0,0,8,3 q,0,6 q,5,6
v,0,0,9,3 c,0,0,8,5 q,0,6 a,4,0 v,0,0,7,3 x,1 x,2 x,3 x,5 x,6 x,8 x,9 x,10 x,12 x,13 c,0,0,6,4
c,5,0,8,4 x,2 x,6 x,9 x,13 v,0,0,7,3 c,0,0,6,5 l,0,-1 q,0,6 a,5,0 v,0,0,5,3 x,1 x,2 x,3 x,4 x,6 x,7
o,0,0,4,0 o,6,0,6,0 x,2 x,7 v,0,0,5,2 c,0,0,4,5 l,0,-1 q,0,5 a,5,0 v,0,0,3,2 x,1 x,2 x,3 x,4 x,6 x,7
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
65536:3,-384,-128,64;4,384,-128 65537:2,-512,512,-128;3,640,-704,192;4,-256,256,-64 65538:2,-768,768,-192;3,512,-512,128 65539:2,-256,256,-64 65552:2,512,-256;3,1664,-1600,448,-32;4,-512,384,-64 65553:1,1536;2,-5376,3712,-960,64;3,3072,-2432,576,-32 65554:1,768;2,-2560,2048,-512,32 65568:2,-768,640,-128;3,1024,-768,128 65569:1,768;2,-2816,2176,-512,32 65584:2,-512,384,-64 131072:2,-768,-128,64;3,2304,-1024,256,-32;4,-1536,1152,-320,32 131073:2,128,-960,256;3,1024,-640,192,-32 131074:2,512,-512,128 131088:2,-896,192,-128,32;3,512,-384,192,-32 131089:1,-768;2,3072,-2432,576,-32 131104:2,1024,-768,128 196608:1,-384;2,1920,-896,256,-32;3,-1536,1152,-320,32 196609:2,-256,256,-64 196624:2,-512,384,-64 1048576:3,-640,128;4,128 1048577:2,-512,512,-128;3,128,-192,64 1048578:2,-768,768,-192;3,256,-256,64 1048579:2,-256,256,-64 1048592:3,512,-384,64 1048593:1,1536;2,-4352,2816,-768,64;3,768,-384,64 1048594:1,768;2,-2048,1664,-448,32 1048609:1,768;2,-768,384,-64 1114112:2,-1280,1536,-448;3,6400,-5888,1792,-128;4,-512,384,-128 1114113:2,-512,1024,-512,64;3,-512,128,64 1114114:2,256,0,-192,64 1114128:1,-4608,3840,-768;2,-4736,4672,-1792,224;3,0,-384,384,-64 1114129:1,-18432,16640,-4864,384;2,4864,-2560,-384,352,-32 1114130:1,0,-512,512,-128 1114144:1,-3072,2304,-128,-128;2,512,512,-768,192 1114145:1,0,-2048,2304,-768,64 1114160:1,0,-512,512,-128 1179648:1,-128,512,-128;2,7808,-8320,2496,-160;3,-256,-256,768,-352,32 1179649:1,-512,512,-128;2,256,-256,64
1179664:1,6656,-5248,1280,-64;2,-2304,2816,-1856,608,-64 1179665:1,0,512,-512,128 1179680:1,0,512,-512,128 1245184:1,1024,-1024,256;2,-256,0,192,-64 2097152:2,1024,-128;3,-768,384,-64 2097153:2,1152,-320,64;3,-768,384,-64 2097154:2,256,-256,64 2097168:2,-512,384,-64 2097169:1,-768;2,768,-384,64 2162688:1,896,-512,128;2,-9088,7808,-2112,128;3,1024,-384,-128,64 2162689:1,512,-512,128;2,-512,0,384,-128 2162704:1,7168,-5760,1408,-64;2,-1024,-128,640,-192 2162705:1,0,512,-512,128 2162720:1,0,512,-512,128 2228224:1,-1536,1536,-384;2,256,256,-448,128 2228240:1,0,-512,512,-128 3145728:1,-384;2,640,-384,64 3211264:1,512,-512,128"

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
  (1, [.ph 0, .ph 1, .ph 0, .probe, .unit, .ph 1])]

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
  [(0, 0, false), (1, 0, false), (0, 0, false), (8, 0, false), (8, 0, false), (5, 0, false),
   (4, 0, false), (5, 0, false), (4, 0, false), (2, 0, false), (2, 0, false), (0, 0, false),
   (0, 0, false)]

/-- The words belong to the electron lines. -/
private theorem reads : FactorReads num [4, 5, 6, 6] hints places ws := by
  constructor <;> decide +kernel

/-- **The value of the factor.** -/
theorem value_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u gram) num x.2).sum =
      (([4, 5, 6, 6] : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  factor_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end Factor50

/-! ### Factor 51, with the letters of host 0 -/

namespace Factor51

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
  (1, [.ph 0, .ph 1, .ph 1, .probe, .unit, .unit, .ph 0])]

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
  [(0, 0, false), (1, 0, false), (0, 0, false), (10, 0, false), (10, 0, false), (8, 0, false),
   (8, 0, false), (5, 0, false), (4, 0, false), (5, 0, false), (4, 0, false), (2, 0, false),
   (2, 0, false), (0, 0, false), (0, 0, false)]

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

end Factor51

/-! ### Factor 52, with the letters of host 0 -/

namespace Factor52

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
  K := [(1, 0), (2, 0), (3, 0), (4, 0), (5, 1), (6, 1), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0),
    (13, 0), (14, 0)]
  P := [(7, 3, 1)]
  a := 5
  n := 4
  W := 38
  N := 1825

/-- The program. -/
def code : List LineTrace.Ins := code% codeOf lines "
v,0,0,12,0 o,1,0,12,4 o,1,0,12,4 l,1,-8,4 l,1,0,8,-4 a,1,0 v,0,0,11,0 l,4,-8,4 a,1,0 o,8,0,12,5
o,0,0,12,4 o,8,0,12,5 l,0,-1 a,2,0 v,0,0,12,0 o,6,0,10,1 o,1,0,12,1 x,2 x,3 x,4 x,5 x,6 x,7 x,8 x,9
x,10 x,11 x,12 x,13 x,14 x,15 x,16 x,17 v,0,0,11,3 c,0,0,10,5 l,0,-1 q,0,6 a,5,0 v,0,0,9,3 q,0,6
q,6,6 v,0,0,10,3 c,0,0,9,5 l,0,-1 q,0,6 a,5,0 v,0,0,8,3 q,0,6 q,6,6 v,0,0,9,3 c,0,0,8,5 l,0,-1 q,0,6
a,5,0 v,0,0,7,3 x,1 x,2 x,3 x,4 x,6 x,7 x,9 x,10 x,11 x,12 x,14 x,15 x,17 x,18 x,19 x,20 x,22 x,23
c,0,0,6,4 c,6,0,8,4 x,2 x,7 x,10 x,15 x,18 x,23 v,0,0,7,3 c,0,0,6,5 q,0,6 a,4,0 v,0,0,5,3 x,1 x,2
x,3 x,5 x,6 o,0,0,4,0 o,5,0,6,0 x,2 x,6 v,0,0,5,2 c,0,0,4,5 q,0,5 a,4,0 v,0,0,3,2 x,1 x,2 x,3 x,5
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
65536:3,768,256,-128;4,-1920,640;5,-768,896,-320,32 65537:2,1024,-1024,256;3,-1280,1664,-512;4,1280,-1536,512,-32 65538:2,1536,-1536,384;3,-1024,1152,-320 65539:2,512,-512,128 65552:2,-1024,512;3,-1792,2176,-768,64;4,1024,-1152,384,-32 65553:1,-3072;2,12288,-7424,1920,-128;3,-6144,4480,-1152,64 65554:1,-1536;2,5888,-4096,1024,-64 65568:2,1536,-1280,256;3,-1280,1024,-192 65569:1,-1536;2,6400,-4352,1024,-64 65584:2,1024,-768,128 131072:2,1536,256,-128;3,-6144,2432,-512,64;4,4608,-2688,640,-64 131073:2,-256,1920,-512;3,-4352,2432,-640,96 131074:2,-1024,1024,-256 131088:2,1792,-384,256,-64;3,-4096,2560,-768,96 131089:1,1536;2,-6912,4864,-1152,64 131104:2,-2048,1536,-256 196608:1,768;2,-4224,1792,-512,64;3,5376,-3584,960,-96 196609:2,512,-512,128 196624:2,1024,-768,128 1048576:3,1280,-256;4,-1408,512,-64 1048577:2,1024,-1024,256;3,-256,640,-256;4,768,-896,320,-32 1048578:2,1536,-1536,384;3,-512,640,-192 1048579:2,512,-512,128 1048592:3,-1024,768,-128 1048593:1,-3072;2,10240,-5632,1536,-128;3,-4608,3072,-832,64 1048594:1,-1536;2,4864,-3328,896,-64 1048609:1,-1536;2,2304,-768,128 1114112:2,3072,-3584,1024;3,-12800,12160,-3776,256;4,11264,-10112,3072,-256 1114113:2,2048,-3072,1280,-128;3,512,-128,64,-64 1114114:2,0,-512,512,-128 1114128:1,10240,-8192,1536;2,7168,-7936,3584,-512;3,-5632,5888,-2688,416;4,0,-512,512,-128 1114129:1,34816,-31488,9344,-768;2,-23552,17664,-3072,-384,64;3,0,2048,-2304,768,-64 1114130:1,-1024,1792,-1152,256;2,0,-512,512,-128
1114144:1,4608,-3328,0,256;2,-2048,-256,1664,-512;3,0,1024,-1024,256 1114145:1,-4096,7680,-5504,1600,-128;2,0,-2048,2304,-768,64 1114160:1,-1024,1792,-1152,256;2,0,-512,512,-128 1179648:1,768,-1536,384;2,-16000,17536,-5248,320;3,7424,-6528,512,576,-64;4,0,-1536,1792,-640,64 1179649:1,1536,-1536,384;2,-1024,1280,-384;3,0,512,-512,128 1179664:1,-14080,11392,-2944,192;2,12800,-12416,5504,-1344,128;3,0,1024,-1280,512,-64 1179665:1,1024,-1792,1152,-256;2,0,512,-512,128 1179680:1,1024,-1792,1152,-256;2,0,512,-512,128 1245184:1,-1792,1920,-512;2,1024,-768,-128,128;3,0,-512,512,-128 2097152:2,-2048,256;3,3072,-1280,192 2097153:2,-2304,640,-128;3,3840,-2176,512,-32 2097154:2,-512,512,-128 2097168:2,1024,-768,128 2097169:1,1536;2,-2304,768,-128 2162688:1,-2304,1536,-384;2,18304,-15488,4224,-256;3,-11264,8960,-2048,32;4,0,512,-512,128 2162689:1,-1536,1536,-384;2,512,256,-768,256;3,0,-512,512,-128 2162704:1,-15616,12928,-3328,192;2,7168,-3968,-128,320;3,0,-1024,1024,-256 2162705:1,1024,-1792,1152,-256;2,0,512,-512,128 2162720:1,1024,-1792,1152,-256;2,0,512,-512,128 2228224:1,2048,-2304,640;2,-1024,256,640,-256;3,0,512,-512,128 2228240:1,-1024,1792,-1152,256;2,0,-512,512,-128 3145728:1,768;2,-1664,768,-128 3211264:1,-256,384,-128;2,512,-512,128"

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
  (1, [.ph 0, .ph 1, .ph 0, .probe, .unit, .unit, .ph 1])]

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
  [(0, 0, false), (1, 0, false), (0, 0, false), (10, 0, false), (10, 0, false), (8, 0, false),
   (8, 0, false), (5, 0, false), (4, 0, false), (5, 0, false), (4, 0, false), (2, 0, false),
   (2, 0, false), (0, 0, false), (0, 0, false)]

/-- The words belong to the electron lines. -/
private theorem reads : FactorReads num [4, 5, 6, 6] hints places ws := by
  constructor <;> decide +kernel

/-- **The value of the factor.** -/
theorem value_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u gram) num x.2).sum =
      (([4, 5, 6, 6] : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  factor_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end Factor52

/-! ### Factor 53, with the letters of host 0 -/

namespace Factor53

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
  P := [(5, 4, 1)]
  a := 4
  n := 4
  W := 28
  N := 1261

/-- The program. -/
def code : List LineTrace.Ins := code% codeOf lines "
v,0,0,12,0 o,1,0,10,4 o,1,0,12,4 l,1,-8,4 l,1,0,8,-4 a,1,0 v,0,0,8,0 l,4,-8,4 a,1,0 o,8,0,12,5
o,0,0,11,4 o,8,0,11,5 l,0,-1 a,2,0 v,0,0,10,0 o,6,0,7,0 o,1,0,9,0 x,2 x,3 x,4 x,5 x,6 x,7 x,8 x,9
x,10 x,11 x,12 x,13 x,14 x,15 x,16 x,17 v,0,0,8,1 c,0,0,7,5 l,0,-1 q,0,4 a,5,0 v,0,0,6,1 q,0,4 q,6,4
v,0,0,7,1 c,0,0,6,5 l,0,-1 q,0,4 a,5,0 v,0,0,5,1 q,0,4 q,6,4 v,0,0,6,1 c,0,0,5,5 l,0,-1 q,0,4 a,5,0
v,0,0,4,1 x,1 x,2 x,3 x,4 x,6 x,7 x,9 x,10 x,11 x,12 x,14 x,15 x,17 x,18 x,19 x,20 x,22 x,23
c,0,0,3,4 c,6,0,5,4 x,2 x,7 x,10 x,15 x,18 x,23 v,0,0,4,1 c,0,0,3,5 q,0,4 a,4,0 v,0,0,2,1 q,0,4
q,5,4 v,0,0,3,1 c,0,0,2,5 q,0,4 a,4,0 v,0,0,1,1 x,1 x,2 x,3 x,5 x,6 x,8 x,9 x,10 x,12 x,13 c,0,0,0,0
x,1 x,5 x,8 x,12"

/-- The words. -/
noncomputable def ws : List Term := words% code

/-- The program of the kernel. -/
noncomputable def prog : Prog := prog% (lay.tab 14 gram) lay.k0 code

/-- The generators. -/
noncomputable def basis : ℕ → V := basis% lay.tab 14 gram

/-- **The coefficients of the sum of the traces.** -/
noncomputable def target : Target := target% targetOf "
0:2,512,-768,256;3,1024,-512;4,-256,0,128,-32 1:1,3584,-3328,768;2,-3328,2048,64,-128;3,512,64,-352,96 2:1,1024,-256,-384,128;2,-256,-64,224,-64"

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
  (1, [.ph 0, .unit, .probe, .unit, .unit, .ph 0])]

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
private theorem run_eq : lay.run basis prog 798 target = true := by decide +kernel

/-- For each word its partner among the terms of the lines, the first letter, and the direction. -/
def hints : List (ℕ × ℕ × Bool) :=
  [(0, 0, false), (1, 0, false), (0, 0, false), (8, 0, false), (8, 0, false), (6, 0, false),
   (6, 0, false), (3, 0, false), (2, 0, false), (3, 0, false), (2, 0, false), (0, 0, false),
   (0, 0, false)]

/-- The words belong to the electron lines. -/
private theorem reads : FactorReads num [4, 4] hints places ws := by constructor <;> decide +kernel

/-- **The value of the factor.** -/
theorem value_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u gram) num x.2).sum =
      (([4, 4] : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  factor_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end Factor53

end QED.FourLoop.GroupV.SetThree.Traces

end
