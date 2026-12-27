/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 46 to 46 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-! ### The class 46: 6 lines -/

/-- The exponents of the class 46. -/
noncomputable def A46 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
  (nat_lit 65809), (nat_lit 65824), (nat_lit
  66049), (nat_lit 66064), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649),
  (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 70144), (nat_lit
  73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 1048833), (nat_lit 1048834), (nat_lit
  1048848), (nat_lit 1048849), (nat_lit 1048864), (nat_lit 1049089), (nat_lit 1049104), (nat_lit
  1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit 1052689), (nat_lit 1052704), (nat_lit
  1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit 1053184), (nat_lit 1056769), (nat_lit
  1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114114), (nat_lit 1114128), (nat_lit
  1114129), (nat_lit 1114144), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1118208), (nat_lit
  1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 2097409), (nat_lit
  2097424), (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit
  2162704), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 46 with the total power of the variables off the face, packed. -/
def tE46 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65809)
  (nat_lit 0) .leaf)) (nat_lit 65824) (nat_lit 0) (.node (.node .leaf (nat_lit 66049) (nat_lit 0)
  .leaf) (nat_lit 66064) (nat_lit 0) (.node .leaf (nat_lit 69633) (nat_lit 0) .leaf))) (nat_lit
  69634) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit
  69649) (nat_lit 0) .leaf) (nat_lit 69664) (nat_lit 0) (.node .leaf (nat_lit 69888) (nat_lit 0)
  .leaf)) (nat_lit 69889) (nat_lit 0) (.node (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf)
  (nat_lit 70144) (nat_lit 0) (.node .leaf (nat_lit 73729) (nat_lit 0) .leaf)))) (nat_lit 73744)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf) (nat_lit
  1048833) (nat_lit 0) .leaf) (nat_lit 1048834) (nat_lit 0) (.node .leaf (nat_lit 1048848)
  (nat_lit 0) .leaf)) (nat_lit 1048849) (nat_lit 0) (.node (.node .leaf (nat_lit 1048864) (nat_lit
  0) .leaf) (nat_lit 1049089) (nat_lit 0) (.node .leaf (nat_lit 1049104) (nat_lit 0) .leaf)))
  (nat_lit 1052673) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052674) (nat_lit 0) .leaf)
  (nat_lit 1052688) (nat_lit 0) (.node .leaf (nat_lit 1052689) (nat_lit 0) .leaf)) (nat_lit
  1052704) (nat_lit 0) (.node (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf) (nat_lit 1052929)
  (nat_lit 0) (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf))))) (nat_lit 1053184) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf) (nat_lit
  1056784) (nat_lit 0) .leaf) (nat_lit 1057024) (nat_lit 0) (.node .leaf (nat_lit 1114113)
  (nat_lit 0) .leaf)) (nat_lit 1114114) (nat_lit 0) (.node (.node .leaf (nat_lit 1114128) (nat_lit
  0) .leaf) (nat_lit 1114129) (nat_lit 0) (.node .leaf (nat_lit 1114144) (nat_lit 0) .leaf)))
  (nat_lit 1114369) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1114384) (nat_lit 0)
  .leaf) (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0) (.node .leaf (nat_lit
  1118224) (nat_lit 0) .leaf)) (nat_lit 1118464) (nat_lit 0) (.node (.node .leaf (nat_lit 1122304)
  (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) (.node .leaf (nat_lit 2097424) (nat_lit 0)
  .leaf)))) (nat_lit 2101249) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  2101264) (nat_lit 0) .leaf) (nat_lit 2101504) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0)
  (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf)) (nat_lit 2166784) (nat_lit 0) (.node (.node
  .leaf (nat_lit 16777473) (nat_lit 0) .leaf) (nat_lit 16777474) (nat_lit 0) (.node .leaf (nat_lit
  16777488) (nat_lit 0) .leaf))) (nat_lit 16777489) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 16777504) (nat_lit 0) .leaf) (nat_lit 16777729) (nat_lit 0) (.node .leaf (nat_lit
  16777744) (nat_lit 0) .leaf)) (nat_lit 16781313) (nat_lit 0) (.node (.node .leaf (nat_lit
  16781314) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) (.node .leaf (nat_lit 16781329)
  (nat_lit 0) .leaf)))))) (nat_lit 16781344) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 16781568) (nat_lit 0) .leaf) (nat_lit 16781569) (nat_lit 0) .leaf)
  (nat_lit 16781584) (nat_lit 0) (.node .leaf (nat_lit 16781824) (nat_lit 0) .leaf)) (nat_lit
  16785409) (nat_lit 0) (.node (.node .leaf (nat_lit 16785424) (nat_lit 0) .leaf) (nat_lit
  16785664) (nat_lit 0) (.node .leaf (nat_lit 16842753) (nat_lit 0) .leaf))) (nat_lit 16842754)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf) (nat_lit
  16842769) (nat_lit 0) .leaf) (nat_lit 16842784) (nat_lit 0) (.node .leaf (nat_lit 16843008)
  (nat_lit 0) .leaf)) (nat_lit 16843009) (nat_lit 0) (.node (.node .leaf (nat_lit 16843024)
  (nat_lit 0) .leaf) (nat_lit 16843264) (nat_lit 0) (.node .leaf (nat_lit 16846848) (nat_lit 0)
  .leaf)))) (nat_lit 16846849) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  16846864) (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit 0) .leaf) (nat_lit 16850944) (nat_lit
  0) (.node .leaf (nat_lit 17825793) (nat_lit 0) .leaf)) (nat_lit 17825794) (nat_lit 0) (.node
  (.node .leaf (nat_lit 17825808) (nat_lit 0) .leaf) (nat_lit 17825809) (nat_lit 0) (.node .leaf
  (nat_lit 17825824) (nat_lit 0) .leaf))) (nat_lit 17826048) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit 17826064) (nat_lit 0) (.node .leaf (nat_lit
  17826304) (nat_lit 0) .leaf)) (nat_lit 17829888) (nat_lit 0) (.node (.node .leaf (nat_lit
  17829889) (nat_lit 0) .leaf) (nat_lit 17829904) (nat_lit 0) (.node .leaf (nat_lit 17830144)
  (nat_lit 0) .leaf))))) (nat_lit 17833984) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0) .leaf) (nat_lit
  17891344) (nat_lit 0) (.node .leaf (nat_lit 17891584) (nat_lit 0) .leaf)) (nat_lit 17895424)
  (nat_lit 0) (.node (.node .leaf (nat_lit 18874369) (nat_lit 0) .leaf) (nat_lit 18874384)
  (nat_lit 0) (.node .leaf (nat_lit 18874624) (nat_lit 0) .leaf))) (nat_lit 18878464) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 18939904) (nat_lit 0) .leaf) (nat_lit 33554433)
  (nat_lit 0) .leaf) (nat_lit 33554434) (nat_lit 0) (.node .leaf (nat_lit 33554448) (nat_lit 0)
  .leaf)) (nat_lit 33554449) (nat_lit 0) (.node (.node .leaf (nat_lit 33554464) (nat_lit 0) .leaf)
  (nat_lit 33554688) (nat_lit 0) (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf)))) (nat_lit
  33554704) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 33554944) (nat_lit 0)
  .leaf) (nat_lit 33558528) (nat_lit 0) .leaf) (nat_lit 33558529) (nat_lit 0) (.node .leaf
  (nat_lit 33558544) (nat_lit 0) .leaf)) (nat_lit 33558784) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33562624) (nat_lit 0) .leaf) (nat_lit 33619968) (nat_lit 0) (.node .leaf (nat_lit
  33619969) (nat_lit 0) .leaf))) (nat_lit 34603008) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 34603009) (nat_lit 0) .leaf) (nat_lit 34603024) (nat_lit 0) (.node .leaf (nat_lit
  34603264) (nat_lit 0) .leaf)) (nat_lit 34607104) (nat_lit 0) (.node (.node .leaf (nat_lit
  35651584) (nat_lit 0) .leaf) (nat_lit 50331648) (nat_lit 0) (.node .leaf (nat_lit 50331649)
  (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E46 : List (List ℕ) := (keysK tE46).map (digsK 7)
/-- The rows of the class 46, with the losses. -/
def U46 : List (List ℤ) := [[0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 1, 1, 0,
  -1, 1], [0, 0, 1, 1, 1,
  1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1,
  1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1,
  0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0,
  0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 46. -/
def S46 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 1, 0, 1], [0,
  0, 0, 0, 1, 3, 1], [0, 0, 0, 3, 1, 0, 1],
  [0, 0, 3, 0, 1, 0, 1], [0, 3, 0, 0, 1, 0, 1], [3, 0, 0, 0, 1, 0, 1]]), ([0, 0, 0, 0, 1, 1, -1,
  1], [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 0, 3, 0, 0, 1, 1], [0, 3, 0, 0, 0, 1, 1],
  [3, 0, 0, 0, 0, 1, 1]]), ([0, 0, 1, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 1, 0, 3,
  1], [0, 0, 1, 0, 0, 1, 1], [0, 0, 1, 0, 0, 3, 1], [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 0, 0, 1, 1],
  [2, 0, 0, 1, 0, 1, 1], [2, 0, 1, 0, 0, 1, 1]]), ([0, 0, 1, 1, 1, 1, -2, 1], [[0, 0, 0, 0, 1, 1,
  1], [0, 0, 0, 1, 1, 0, 1], [0, 0, 1, 0, 1, 0, 1], [0, 2, 0, 0, 1, 1, 1], [0, 2, 0, 1, 1, 0, 1],
  [0, 2, 1, 0, 1, 0, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 0, 1, 1, 0, 1], [2, 0, 1, 0, 1, 0, 1]]),
  ([1, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 1, 2, 0, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2,
  1], [0, 1, 0, 2, 0, 1, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 0, 2, 0, 1,
  1]]), ([1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 2, 1, 0, 1], [0, 1, 0, 1, 1,
  0, 1], [0, 1, 0, 2, 1, 0, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 0, 2, 1, 0, 1]]), ([1, 1, 1, 1, 1,
  1, -3, 1], [[0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 0, 0, 2, 1], [0, 0, 1, 1, 0,
  1, 1], [0, 0, 1, 1, 1, 0, 1], [0, 0, 2, 0, 0, 1, 1], [0, 0, 2, 0, 1, 0, 1], [0, 1, 0, 0, 1, 1,
  1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 1, 0, 0, 1, 1],
  [1, 0, 1, 0, 1, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 1, 1, 2, 1], [0, 0, 1, 0, 1, 1,
  1], [0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 1, 0, 2, 1], [0, 0, 2, 0, 0, 2, 1], [0, 1, 0, 0, 1, 2, 1],
  [0, 1, 1, 0, 0, 2, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 1, 0, 0, 2, 1]]), ([1, 1, 0, 1, 0, 0, -1,
  1], [[0, 0, 2, 1, 0, 1, 1], [0, 0, 2, 1, 1, 0, 1], [0, 1, 2, 0, 0, 1, 1], [0, 1, 2, 0, 1, 0, 1],
  [1, 0, 2, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 1]])]
theorem ok46 : FacetFamily.Ok 6 (A46.map fun a => (a, 1)) U46 ![31, 31, 36, 40, 34, 47] 58 4 S46 :=
  by decide +kernel
/-- The facet family of the class 46. -/
noncomputable def F46 : FacetFamily 6 := FacetFamily.ofCheck (A46.map fun a => (a, 1)) U46 _ _ 4
  S46 ok46
/-- The packed raises of the exponents. -/
def As46 : List ℕ := [(nat_lit 72340168813576448), (nat_lit 144397767432798464), (nat_lit
  4786174403019008), (nat_lit
  76843773022241024), (nat_lit 9289778611683584), (nat_lit 72621648371520000), (nat_lit
  5067653960962560), (nat_lit 72076286005149952), (nat_lit 144133884624371968), (nat_lit
  4522291594592512), (nat_lit 76579890213814528), (nat_lit 9025895803257088), (nat_lit
  300166943871488), (nat_lit 72357765563093504), (nat_lit 4803771152536064), (nat_lit
  581646501815040), (nat_lit 72093882754667008), (nat_lit 4539888344109568), (nat_lit
  317763693388544), (nat_lit 1225260573639311361), (nat_lit 1297318172258533377), (nat_lit
  1157706579228753921), (nat_lit 1229764177847975937), (nat_lit 1162210183437418497), (nat_lit
  1225542053197254913), (nat_lit 1157988058786697473), (nat_lit 1224996690830884865), (nat_lit
  1297054289450106881), (nat_lit 1157442696420327425), (nat_lit 1229500295039549441), (nat_lit
  1161946300628992001), (nat_lit 1153220571769606401), (nat_lit 1225278170388828417), (nat_lit
  1157724175978270977), (nat_lit 1153502051327549953), (nat_lit 1225014287580401921), (nat_lit
  1157460293169844481), (nat_lit 1153238168519123457), (nat_lit 1224980198174228496), (nat_lit
  1297037796793450512), (nat_lit 1157426203763671056), (nat_lit 1229483802382893072), (nat_lit
  1161929807972335632), (nat_lit 1225261677732172048), (nat_lit 1157707683321614608), (nat_lit
  1152940196304523536), (nat_lit 1224997794923745552), (nat_lit 1157443800513188112), (nat_lit
  1153221675862467088), (nat_lit 1152957793054040592), (nat_lit 2378182082557906961), (nat_lit
  2310628088147349521), (nat_lit 2377918199749480465), (nat_lit 2310364205338923025), (nat_lit
  2306142080688202001), (nat_lit 2377901707092824096), (nat_lit 2310347712682266656), (nat_lit
  2305861705223119136)]
/-- The packed raises of all exponents. -/
def Es46 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 72340168813576448)), ((nat_lit 0), (nat_lit
  144397767432798464)),
  ((nat_lit 0), (nat_lit 4786174403019008)), ((nat_lit 0), (nat_lit 76843773022241024)), ((nat_lit
  0), (nat_lit 9289778611683584)), ((nat_lit 0), (nat_lit 72621648371520000)), ((nat_lit 0),
  (nat_lit 5067653960962560)), ((nat_lit 0), (nat_lit 72076286005149952)), ((nat_lit 0), (nat_lit
  144133884624371968)), ((nat_lit 0), (nat_lit 4522291594592512)), ((nat_lit 0), (nat_lit
  76579890213814528)), ((nat_lit 0), (nat_lit 9025895803257088)), ((nat_lit 0), (nat_lit
  300166943871488)), ((nat_lit 0), (nat_lit 72357765563093504)), ((nat_lit 0), (nat_lit
  4803771152536064)), ((nat_lit 0), (nat_lit 581646501815040)), ((nat_lit 0), (nat_lit
  72093882754667008)), ((nat_lit 0), (nat_lit 4539888344109568)), ((nat_lit 0), (nat_lit
  317763693388544)), ((nat_lit 0), (nat_lit 1225260573639311361)), ((nat_lit 0), (nat_lit
  1297318172258533377)), ((nat_lit 0), (nat_lit 1157706579228753921)), ((nat_lit 0), (nat_lit
  1229764177847975937)), ((nat_lit 0), (nat_lit 1162210183437418497)), ((nat_lit 0), (nat_lit
  1225542053197254913)), ((nat_lit 0), (nat_lit 1157988058786697473)), ((nat_lit 0), (nat_lit
  1224996690830884865)), ((nat_lit 0), (nat_lit 1297054289450106881)), ((nat_lit 0), (nat_lit
  1157442696420327425)), ((nat_lit 0), (nat_lit 1229500295039549441)), ((nat_lit 0), (nat_lit
  1161946300628992001)), ((nat_lit 0), (nat_lit 1153220571769606401)), ((nat_lit 0), (nat_lit
  1225278170388828417)), ((nat_lit 0), (nat_lit 1157724175978270977)), ((nat_lit 0), (nat_lit
  1153502051327549953)), ((nat_lit 0), (nat_lit 1225014287580401921)), ((nat_lit 0), (nat_lit
  1157460293169844481)), ((nat_lit 0), (nat_lit 1153238168519123457)), ((nat_lit 0), (nat_lit
  1224980198174228496)), ((nat_lit 0), (nat_lit 1297037796793450512)), ((nat_lit 0), (nat_lit
  1157426203763671056)), ((nat_lit 0), (nat_lit 1229483802382893072)), ((nat_lit 0), (nat_lit
  1161929807972335632)), ((nat_lit 0), (nat_lit 1225261677732172048)), ((nat_lit 0), (nat_lit
  1157707683321614608)), ((nat_lit 0), (nat_lit 1152940196304523536)), ((nat_lit 0), (nat_lit
  1224997794923745552)), ((nat_lit 0), (nat_lit 1157443800513188112)), ((nat_lit 0), (nat_lit
  1153221675862467088)), ((nat_lit 0), (nat_lit 1152957793054040592)), ((nat_lit 0), (nat_lit
  2378182082557906961)), ((nat_lit 0), (nat_lit 2310628088147349521)), ((nat_lit 0), (nat_lit
  2377918199749480465)), ((nat_lit 0), (nat_lit 2310364205338923025)), ((nat_lit 0), (nat_lit
  2306142080688202001)), ((nat_lit 0), (nat_lit 2377901707092824096)), ((nat_lit 0), (nat_lit
  2310347712682266656)), ((nat_lit 0), (nat_lit 2305861705223119136)), ((nat_lit 16777216),
  (nat_lit 72339069302014209)), ((nat_lit 16777216), (nat_lit 144396667921236225)), ((nat_lit
  16777216), (nat_lit 4785074891456769)), ((nat_lit 16777216), (nat_lit 76842673510678785)),
  ((nat_lit 16777216), (nat_lit 9288679100121345)), ((nat_lit 16777216), (nat_lit
  72620548859957761)), ((nat_lit 16777216), (nat_lit 5066554449400321)), ((nat_lit 16777216),
  (nat_lit 72075186493587713)), ((nat_lit 16777216), (nat_lit 144132785112809729)), ((nat_lit
  16777216), (nat_lit 4521192083030273)), ((nat_lit 16777216), (nat_lit 76578790702252289)),
  ((nat_lit 16777216), (nat_lit 9024796291694849)), ((nat_lit 16777216), (nat_lit
  299067432309249)), ((nat_lit 16777216), (nat_lit 72356666051531265)), ((nat_lit 16777216),
  (nat_lit 4802671640973825)), ((nat_lit 16777216), (nat_lit 580546990252801)), ((nat_lit
  16777216), (nat_lit 72092783243104769)), ((nat_lit 16777216), (nat_lit 4538788832547329)),
  ((nat_lit 16777216), (nat_lit 316664181826305)), ((nat_lit 16777216), (nat_lit
  72058693836931344)), ((nat_lit 16777216), (nat_lit 144116292456153360)), ((nat_lit 16777216),
  (nat_lit 4504699426373904)), ((nat_lit 16777216), (nat_lit 76562298045595920)), ((nat_lit
  16777216), (nat_lit 9008303635038480)), ((nat_lit 16777216), (nat_lit 282574775652880)),
  ((nat_lit 16777216), (nat_lit 72340173394874896)), ((nat_lit 16777216), (nat_lit
  4786178984317456)), ((nat_lit 16777216), (nat_lit 564054333596432)), ((nat_lit 16777216),
  (nat_lit 18691967226384)), ((nat_lit 16777216), (nat_lit 72076290586448400)), ((nat_lit
  16777216), (nat_lit 4522296175890960)), ((nat_lit 16777216), (nat_lit 300171525169936)),
  ((nat_lit 16777216), (nat_lit 36288716743440)), ((nat_lit 16777216), (nat_lit
  1224979098662666257)), ((nat_lit 16777216), (nat_lit 1297036697281888273)), ((nat_lit 16777216),
  (nat_lit 1157425104252108817)), ((nat_lit 16777216), (nat_lit 1229482702871330833)), ((nat_lit
  16777216), (nat_lit 1161928708460773393)), ((nat_lit 16777216), (nat_lit 1153202979601387793)),
  ((nat_lit 16777216), (nat_lit 1225260578220609809)), ((nat_lit 16777216), (nat_lit
  1157706583810052369)), ((nat_lit 16777216), (nat_lit 1153484459159331345)), ((nat_lit 16777216),
  (nat_lit 1152939096792961297)), ((nat_lit 16777216), (nat_lit 1224996695412183313)), ((nat_lit
  16777216), (nat_lit 1157442701001625873)), ((nat_lit 16777216), (nat_lit 1153220576350904849)),
  ((nat_lit 16777216), (nat_lit 1152956693542478353)), ((nat_lit 16777216), (nat_lit
  1152922604136304928)), ((nat_lit 16777216), (nat_lit 1224980202755526944)), ((nat_lit 16777216),
  (nat_lit 1157426208344969504)), ((nat_lit 16777216), (nat_lit 1153204083694248480)), ((nat_lit
  16777216), (nat_lit 1152940200885821984)), ((nat_lit 16777216), (nat_lit 2377900607581261857)),
  ((nat_lit 16777216), (nat_lit 2310346613170704417)), ((nat_lit 16777216), (nat_lit
  2306124488519983393)), ((nat_lit 16777216), (nat_lit 2305860605711556897)), ((nat_lit 16777216),
  (nat_lit 2305844113054900528)), ((nat_lit 33554432), (nat_lit 72057594325369105)), ((nat_lit
  33554432), (nat_lit 144115192944591121)), ((nat_lit 33554432), (nat_lit 4503599914811665)),
  ((nat_lit 33554432), (nat_lit 76561198534033681)), ((nat_lit 33554432), (nat_lit
  9007204123476241)), ((nat_lit 33554432), (nat_lit 281475264090641)), ((nat_lit 33554432),
  (nat_lit 72339073883312657)), ((nat_lit 33554432), (nat_lit 4785079472755217)), ((nat_lit
  33554432), (nat_lit 562954822034193)), ((nat_lit 33554432), (nat_lit 17592455664145)), ((nat_lit
  33554432), (nat_lit 72075191074886161)), ((nat_lit 33554432), (nat_lit 4521196664328721)),
  ((nat_lit 33554432), (nat_lit 299072013607697)), ((nat_lit 33554432), (nat_lit 35189205181201)),
  ((nat_lit 33554432), (nat_lit 1099799007776)), ((nat_lit 33554432), (nat_lit
  72058698418229792)), ((nat_lit 33554432), (nat_lit 1152921504624742689)), ((nat_lit 33554432),
  (nat_lit 1224979103243964705)), ((nat_lit 33554432), (nat_lit 1157425108833407265)), ((nat_lit
  33554432), (nat_lit 1153202984182686241)), ((nat_lit 33554432), (nat_lit 1152939101374259745)),
  ((nat_lit 33554432), (nat_lit 2305843013543338289)), ((nat_lit 50331648), (nat_lit 287445537)),
  ((nat_lit 50331648), (nat_lit 72057598906667553))]
/-- The packed raises of the exponents of numerators. -/
def Et46 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 72339069302014209)), ((nat_lit
  16777216), (nat_lit
  144396667921236225)), ((nat_lit 16777216), (nat_lit 4785074891456769)), ((nat_lit 16777216),
  (nat_lit 76842673510678785)), ((nat_lit 16777216), (nat_lit 9288679100121345)), ((nat_lit
  16777216), (nat_lit 72620548859957761)), ((nat_lit 16777216), (nat_lit 5066554449400321)),
  ((nat_lit 16777216), (nat_lit 72075186493587713)), ((nat_lit 16777216), (nat_lit
  144132785112809729)), ((nat_lit 16777216), (nat_lit 4521192083030273)), ((nat_lit 16777216),
  (nat_lit 76578790702252289)), ((nat_lit 16777216), (nat_lit 9024796291694849)), ((nat_lit
  16777216), (nat_lit 299067432309249)), ((nat_lit 16777216), (nat_lit 72356666051531265)),
  ((nat_lit 16777216), (nat_lit 4802671640973825)), ((nat_lit 16777216), (nat_lit
  580546990252801)), ((nat_lit 16777216), (nat_lit 72092783243104769)), ((nat_lit 16777216),
  (nat_lit 4538788832547329)), ((nat_lit 16777216), (nat_lit 316664181826305)), ((nat_lit
  16777216), (nat_lit 72058693836931344)), ((nat_lit 16777216), (nat_lit 144116292456153360)),
  ((nat_lit 16777216), (nat_lit 4504699426373904)), ((nat_lit 16777216), (nat_lit
  76562298045595920)), ((nat_lit 16777216), (nat_lit 9008303635038480)), ((nat_lit 16777216),
  (nat_lit 282574775652880)), ((nat_lit 16777216), (nat_lit 72340173394874896)), ((nat_lit
  16777216), (nat_lit 4786178984317456)), ((nat_lit 16777216), (nat_lit 564054333596432)),
  ((nat_lit 16777216), (nat_lit 18691967226384)), ((nat_lit 16777216), (nat_lit
  72076290586448400)), ((nat_lit 16777216), (nat_lit 4522296175890960)), ((nat_lit 16777216),
  (nat_lit 300171525169936)), ((nat_lit 16777216), (nat_lit 36288716743440)), ((nat_lit 16777216),
  (nat_lit 1224979098662666257)), ((nat_lit 16777216), (nat_lit 1297036697281888273)), ((nat_lit
  16777216), (nat_lit 1157425104252108817)), ((nat_lit 16777216), (nat_lit 1229482702871330833)),
  ((nat_lit 16777216), (nat_lit 1161928708460773393)), ((nat_lit 16777216), (nat_lit
  1153202979601387793)), ((nat_lit 16777216), (nat_lit 1225260578220609809)), ((nat_lit 16777216),
  (nat_lit 1157706583810052369)), ((nat_lit 16777216), (nat_lit 1153484459159331345)), ((nat_lit
  16777216), (nat_lit 1152939096792961297)), ((nat_lit 16777216), (nat_lit 1224996695412183313)),
  ((nat_lit 16777216), (nat_lit 1157442701001625873)), ((nat_lit 16777216), (nat_lit
  1153220576350904849)), ((nat_lit 16777216), (nat_lit 1152956693542478353)), ((nat_lit 16777216),
  (nat_lit 1152922604136304928)), ((nat_lit 16777216), (nat_lit 1224980202755526944)), ((nat_lit
  16777216), (nat_lit 1157426208344969504)), ((nat_lit 16777216), (nat_lit 1153204083694248480)),
  ((nat_lit 16777216), (nat_lit 1152940200885821984)), ((nat_lit 16777216), (nat_lit
  2377900607581261857)), ((nat_lit 16777216), (nat_lit 2310346613170704417)), ((nat_lit 16777216),
  (nat_lit 2306124488519983393)), ((nat_lit 16777216), (nat_lit 2305860605711556897)), ((nat_lit
  16777216), (nat_lit 2305844113054900528)), ((nat_lit 33554432), (nat_lit 72057594325369105)),
  ((nat_lit 33554432), (nat_lit 144115192944591121)), ((nat_lit 33554432), (nat_lit
  4503599914811665)), ((nat_lit 33554432), (nat_lit 76561198534033681)), ((nat_lit 33554432),
  (nat_lit 9007204123476241)), ((nat_lit 33554432), (nat_lit 281475264090641)), ((nat_lit
  33554432), (nat_lit 72339073883312657)), ((nat_lit 33554432), (nat_lit 4785079472755217)),
  ((nat_lit 33554432), (nat_lit 562954822034193)), ((nat_lit 33554432), (nat_lit 17592455664145)),
  ((nat_lit 33554432), (nat_lit 72075191074886161)), ((nat_lit 33554432), (nat_lit
  4521196664328721)), ((nat_lit 33554432), (nat_lit 299072013607697)), ((nat_lit 33554432),
  (nat_lit 35189205181201)), ((nat_lit 33554432), (nat_lit 1099799007776)), ((nat_lit 33554432),
  (nat_lit 72058698418229792)), ((nat_lit 33554432), (nat_lit 1152921504624742689)), ((nat_lit
  33554432), (nat_lit 1224979103243964705)), ((nat_lit 33554432), (nat_lit 1157425108833407265)),
  ((nat_lit 33554432), (nat_lit 1153202984182686241)), ((nat_lit 33554432), (nat_lit
  1152939101374259745)), ((nat_lit 33554432), (nat_lit 2305843013543338289)), ((nat_lit 50331648),
  (nat_lit 287445537)), ((nat_lit 50331648), (nat_lit 72057598906667553))]
/-- The rows as pairs of natural numbers. -/
def V46 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C46 : Cols := ⟨[(nat_lit 1393796574908162709616050671944098306326528), (nat_lit
  1361129467682517123921778333302785048576), (nat_lit 1329227994548185941183709537555709952),
  (nat_lit 1298072977903774032988796355608576), (nat_lit 1266413870296509303973978571775),
  (nat_lit 1427247692705959879821554857136650996338918400), (nat_lit
  4948131016192465766469073921), (nat_lit 1210107565283851686118400)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  72057598619222016), (nat_lit 4503604208664576), (nat_lit 281479557943552), (nat_lit
  17596749517056), (nat_lit 1104092860687), (nat_lit 1152921508918595600), (nat_lit 0), (nat_lit
  4581298448)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 13456449807), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
