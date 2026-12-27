/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 53 to 54 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 53: 6 lines -/

/-- The exponents of the class 53. -/
noncomputable def A53 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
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
/-- The exponents of the class 53 with the total power of the variables off the face, packed. -/
def tE53 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65809)
  (nat_lit 0) .leaf)) (nat_lit 65824) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 66049)
  (nat_lit 0) .leaf) (nat_lit 66064) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0) (.node .leaf
  (nat_lit 69634) (nat_lit 0) .leaf))) (nat_lit 69648) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 69649) (nat_lit 0) .leaf) (nat_lit 69664) (nat_lit 0) .leaf) (nat_lit 69888)
  (nat_lit 0) (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf)) (nat_lit 69904) (nat_lit 0) (.node
  (.node .leaf (nat_lit 70144) (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit 0) (.node .leaf
  (nat_lit 73744) (nat_lit 0) .leaf)))) (nat_lit 73984) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit 1048834) (nat_lit 0) .leaf) (nat_lit
  1048848) (nat_lit 0) (.node .leaf (nat_lit 1048849) (nat_lit 0) .leaf)) (nat_lit 1048864)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1049089) (nat_lit 0) .leaf) (nat_lit 1049104)
  (nat_lit 0) .leaf) (nat_lit 1052673) (nat_lit 0) (.node .leaf (nat_lit 1052674) (nat_lit 0)
  .leaf))) (nat_lit 1052688) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1052689)
  (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) .leaf) (nat_lit 1052928) (nat_lit 0) (.node
  .leaf (nat_lit 1052929) (nat_lit 0) .leaf)) (nat_lit 1052944) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1053184) (nat_lit 0) .leaf) (nat_lit 1056769) (nat_lit 0) (.node .leaf (nat_lit
  1056784) (nat_lit 0) .leaf))))) (nat_lit 1057024) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114114) (nat_lit 0) .leaf) (nat_lit
  1114128) (nat_lit 0) (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf)) (nat_lit 1114144)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit 1114384)
  (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) (.node .leaf (nat_lit 1118209) (nat_lit 0)
  .leaf))) (nat_lit 1118224) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1118464)
  (nat_lit 0) .leaf) (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) (.node
  .leaf (nat_lit 2097424) (nat_lit 0) .leaf)) (nat_lit 2101249) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2101264) (nat_lit 0) .leaf) (nat_lit 2101504) (nat_lit 0) (.node .leaf (nat_lit
  2162689) (nat_lit 0) .leaf)))) (nat_lit 2162704) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) .leaf) (nat_lit
  16777474) (nat_lit 0) (.node .leaf (nat_lit 16777488) (nat_lit 0) .leaf)) (nat_lit 16777489)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16777504) (nat_lit 0) .leaf) (nat_lit 16777729)
  (nat_lit 0) (.node .leaf (nat_lit 16777744) (nat_lit 0) .leaf))) (nat_lit 16781313) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 16781314) (nat_lit 0) .leaf) (nat_lit 16781328)
  (nat_lit 0) .leaf) (nat_lit 16781329) (nat_lit 0) (.node .leaf (nat_lit 16781344) (nat_lit 0)
  .leaf)) (nat_lit 16781568) (nat_lit 0) (.node (.node .leaf (nat_lit 16781569) (nat_lit 0) .leaf)
  (nat_lit 16781584) (nat_lit 0) (.node .leaf (nat_lit 16781824) (nat_lit 0) .leaf)))))) (nat_lit
  16785409) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16785424)
  (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) .leaf) (nat_lit 16842753) (nat_lit 0) (.node
  .leaf (nat_lit 16842754) (nat_lit 0) .leaf)) (nat_lit 16842768) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 16842769) (nat_lit 0) .leaf) (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit
  16843008) (nat_lit 0) (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf))) (nat_lit 16843024)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16843264) (nat_lit 0) .leaf) (nat_lit
  16846848) (nat_lit 0) .leaf) (nat_lit 16846849) (nat_lit 0) (.node .leaf (nat_lit 16846864)
  (nat_lit 0) .leaf)) (nat_lit 16847104) (nat_lit 0) (.node (.node .leaf (nat_lit 16850944)
  (nat_lit 0) .leaf) (nat_lit 17825793) (nat_lit 0) (.node .leaf (nat_lit 17825794) (nat_lit 0)
  .leaf)))) (nat_lit 17825808) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  17825809) (nat_lit 0) .leaf) (nat_lit 17825824) (nat_lit 0) .leaf) (nat_lit 17826048) (nat_lit
  0) (.node .leaf (nat_lit 17826049) (nat_lit 0) .leaf)) (nat_lit 17826064) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 17826304) (nat_lit 0) .leaf) (nat_lit 17829888) (nat_lit 0) .leaf)
  (nat_lit 17829889) (nat_lit 0) (.node .leaf (nat_lit 17829904) (nat_lit 0) .leaf))) (nat_lit
  17830144) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 17833984) (nat_lit 0) .leaf)
  (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0) (.node .leaf (nat_lit
  17891344) (nat_lit 0) .leaf)) (nat_lit 17891584) (nat_lit 0) (.node (.node .leaf (nat_lit
  17895424) (nat_lit 0) .leaf) (nat_lit 18874369) (nat_lit 0) (.node .leaf (nat_lit 18874384)
  (nat_lit 0) .leaf))))) (nat_lit 18874624) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit 0) .leaf) (nat_lit
  33554433) (nat_lit 0) (.node .leaf (nat_lit 33554434) (nat_lit 0) .leaf)) (nat_lit 33554448)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33554449) (nat_lit 0) .leaf) (nat_lit 33554464)
  (nat_lit 0) .leaf) (nat_lit 33554688) (nat_lit 0) (.node .leaf (nat_lit 33554689) (nat_lit 0)
  .leaf))) (nat_lit 33554704) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 33554944)
  (nat_lit 0) .leaf) (nat_lit 33558528) (nat_lit 0) .leaf) (nat_lit 33558529) (nat_lit 0) (.node
  .leaf (nat_lit 33558544) (nat_lit 0) .leaf)) (nat_lit 33558784) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33562624) (nat_lit 0) .leaf) (nat_lit 33619968) (nat_lit 0) (.node .leaf (nat_lit
  33619969) (nat_lit 0) .leaf)))) (nat_lit 33619984) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 33620224) (nat_lit 0) .leaf) (nat_lit 33624064) (nat_lit 0) .leaf)
  (nat_lit 34603008) (nat_lit 0) (.node .leaf (nat_lit 34603009) (nat_lit 0) .leaf)) (nat_lit
  34603024) (nat_lit 0) (.node (.node .leaf (nat_lit 34603264) (nat_lit 0) .leaf) (nat_lit
  34607104) (nat_lit 0) (.node .leaf (nat_lit 34668544) (nat_lit 0) .leaf))) (nat_lit 35651584)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 50331648) (nat_lit 0) .leaf) (nat_lit
  50331649) (nat_lit 0) .leaf) (nat_lit 50331664) (nat_lit 0) (.node .leaf (nat_lit 50331904)
  (nat_lit 0) .leaf)) (nat_lit 50335744) (nat_lit 0) (.node (.node .leaf (nat_lit 50397184)
  (nat_lit 0) .leaf) (nat_lit 51380224) (nat_lit 0) (.node .leaf (nat_lit 67108864) (nat_lit 0)
  .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E53 : List (List ℕ) := (keysK tE53).map (digsK 7)
/-- The rows of the class 53, with the losses. -/
def U53 : List (List ℤ) := [[0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 1, 1, 0,
  -1, 1], [0, 0, 1, 1, 1,
  1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1,
  1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1,
  0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0,
  0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 53. -/
def S53 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 1, 0, 1], [0,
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
theorem ok53 : FacetFamily.Ok 6 (A53.map fun a => (a, 1)) U53 ![31, 31, 36, 40, 34, 47] 58 4 S53 :=
  by decide +kernel
/-- The facet family of the class 53. -/
noncomputable def F53 : FacetFamily 6 := FacetFamily.ofCheck (A53.map fun a => (a, 1)) U53 _ _ 4
  S53 ok53
/-- The packed raises of the exponents. -/
def As53 : List ℕ := [(nat_lit 72340168813576448), (nat_lit 144397767432798464), (nat_lit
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
def Es53 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 72340168813576448)), ((nat_lit 0), (nat_lit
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
  72058698418229792)), ((nat_lit 33554432), (nat_lit 4504704007672352)), ((nat_lit 33554432),
  (nat_lit 282579356951328)), ((nat_lit 33554432), (nat_lit 18696548524832)), ((nat_lit 33554432),
  (nat_lit 1152921504624742689)), ((nat_lit 33554432), (nat_lit 1224979103243964705)), ((nat_lit
  33554432), (nat_lit 1157425108833407265)), ((nat_lit 33554432), (nat_lit 1153202984182686241)),
  ((nat_lit 33554432), (nat_lit 1152939101374259745)), ((nat_lit 33554432), (nat_lit
  1152922608717603376)), ((nat_lit 33554432), (nat_lit 2305843013543338289)), ((nat_lit 50331648),
  (nat_lit 287445537)), ((nat_lit 50331648), (nat_lit 72057598906667553)), ((nat_lit 50331648),
  (nat_lit 4503604496110113)), ((nat_lit 50331648), (nat_lit 281479845389089)), ((nat_lit
  50331648), (nat_lit 17597036962593)), ((nat_lit 50331648), (nat_lit 1104380306224)), ((nat_lit
  50331648), (nat_lit 1152921509206041137)), ((nat_lit 67108864), (nat_lit 4868743985))]
/-- The packed raises of the exponents of numerators. -/
def Et53 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 72339069302014209)), ((nat_lit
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
  (nat_lit 72058698418229792)), ((nat_lit 33554432), (nat_lit 4504704007672352)), ((nat_lit
  33554432), (nat_lit 282579356951328)), ((nat_lit 33554432), (nat_lit 18696548524832)), ((nat_lit
  33554432), (nat_lit 1152921504624742689)), ((nat_lit 33554432), (nat_lit 1224979103243964705)),
  ((nat_lit 33554432), (nat_lit 1157425108833407265)), ((nat_lit 33554432), (nat_lit
  1153202984182686241)), ((nat_lit 33554432), (nat_lit 1152939101374259745)), ((nat_lit 33554432),
  (nat_lit 1152922608717603376)), ((nat_lit 33554432), (nat_lit 2305843013543338289)), ((nat_lit
  50331648), (nat_lit 287445537)), ((nat_lit 50331648), (nat_lit 72057598906667553)), ((nat_lit
  50331648), (nat_lit 4503604496110113)), ((nat_lit 50331648), (nat_lit 281479845389089)),
  ((nat_lit 50331648), (nat_lit 17597036962593)), ((nat_lit 50331648), (nat_lit 1104380306224)),
  ((nat_lit 50331648), (nat_lit 1152921509206041137)), ((nat_lit 67108864), (nat_lit 4868743985))]
/-- The rows as pairs of natural numbers. -/
def V53 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
def C53 : Cols := ⟨[(nat_lit 1393796574908162709616050671944098306326528), (nat_lit
  1361129467682517123921778333302785048576), (nat_lit 1329227994548185941183709537555709952),
  (nat_lit 1298072977903774032988796355608576), (nat_lit 1266413870296509303973978571775),
  (nat_lit 1427247692705959879821554857136650996338918400), (nat_lit
  4948131016192465766469073921), (nat_lit 1210107565283851686118400)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  72057598619222016), (nat_lit 4503604208664576), (nat_lit 281479557943552), (nat_lit
  17596749517056), (nat_lit 1104092860687), (nat_lit 1152921508918595600), (nat_lit 0), (nat_lit
  4581298448)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 13456449807), (nat_lit 0)]⟩
/-! ### The class 54: 6 lines -/

/-- The exponents of the class 54. -/
noncomputable def A54 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
  (nat_lit 65809), (nat_lit 65824), (nat_lit
  66049), (nat_lit 66064), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649),
  (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 70144), (nat_lit
  131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424), (nat_lit
  1048833), (nat_lit 1048834), (nat_lit 1048848), (nat_lit 1048849), (nat_lit 1048864), (nat_lit
  1049089), (nat_lit 1049104), (nat_lit 1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit
  1052689), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit
  1053184), (nat_lit 1114113), (nat_lit 1114114), (nat_lit 1114128), (nat_lit 1114129), (nat_lit
  1114144), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit
  1118224), (nat_lit 1118464), (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1183744), (nat_lit
  2097409), (nat_lit 2097424), (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2101504), (nat_lit
  2162689), (nat_lit 2162704), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 54 with the total power of the variables off the face, packed. -/
def tE54 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65809)
  (nat_lit 0) .leaf)) (nat_lit 65824) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 66049)
  (nat_lit 0) .leaf) (nat_lit 66064) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0) (.node .leaf
  (nat_lit 69634) (nat_lit 0) .leaf))) (nat_lit 69648) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 69649) (nat_lit 0) .leaf) (nat_lit 69664) (nat_lit 0) .leaf) (nat_lit 69888)
  (nat_lit 0) (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf)) (nat_lit 69904) (nat_lit 0) (.node
  (.node .leaf (nat_lit 70144) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) (.node .leaf
  (nat_lit 131344) (nat_lit 0) .leaf)))) (nat_lit 135169) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit
  1048833) (nat_lit 0) (.node .leaf (nat_lit 1048834) (nat_lit 0) .leaf)) (nat_lit 1048848)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1048849) (nat_lit 0) .leaf) (nat_lit 1048864)
  (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) (.node .leaf (nat_lit 1049104) (nat_lit 0)
  .leaf))) (nat_lit 1052673) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1052674)
  (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0) (.node
  .leaf (nat_lit 1052704) (nat_lit 0) .leaf)) (nat_lit 1052928) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit 1052944) (nat_lit 0) (.node .leaf (nat_lit
  1053184) (nat_lit 0) .leaf))))) (nat_lit 1114113) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1114114) (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit
  1114129) (nat_lit 0) (.node .leaf (nat_lit 1114144) (nat_lit 0) .leaf)) (nat_lit 1114369)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit 1118208)
  (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0) (.node .leaf (nat_lit 1118224) (nat_lit 0)
  .leaf))) (nat_lit 1118464) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1179649)
  (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1183744) (nat_lit 0) (.node
  .leaf (nat_lit 2097409) (nat_lit 0) .leaf)) (nat_lit 2097424) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0) (.node .leaf (nat_lit
  2101504) (nat_lit 0) .leaf)))) (nat_lit 2162689) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit
  16777473) (nat_lit 0) (.node .leaf (nat_lit 16777474) (nat_lit 0) .leaf)) (nat_lit 16777488)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16777489) (nat_lit 0) .leaf) (nat_lit 16777504)
  (nat_lit 0) .leaf) (nat_lit 16777729) (nat_lit 0) (.node .leaf (nat_lit 16777744) (nat_lit 0)
  .leaf))) (nat_lit 16781313) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16781314)
  (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) .leaf) (nat_lit 16781329) (nat_lit 0) (.node
  .leaf (nat_lit 16781344) (nat_lit 0) .leaf)) (nat_lit 16781568) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16781569) (nat_lit 0) .leaf) (nat_lit 16781584) (nat_lit 0) (.node .leaf (nat_lit
  16781824) (nat_lit 0) .leaf)))))) (nat_lit 16842753) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16842754) (nat_lit 0) .leaf) (nat_lit 16842768) (nat_lit 0)
  .leaf) (nat_lit 16842769) (nat_lit 0) (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf))
  (nat_lit 16843008) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf)
  (nat_lit 16843024) (nat_lit 0) .leaf) (nat_lit 16843264) (nat_lit 0) (.node .leaf (nat_lit
  16846848) (nat_lit 0) .leaf))) (nat_lit 16846849) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 16846864) (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit 0) .leaf) (nat_lit 16908289)
  (nat_lit 0) (.node .leaf (nat_lit 16908304) (nat_lit 0) .leaf)) (nat_lit 16908544) (nat_lit 0)
  (.node (.node .leaf (nat_lit 16912384) (nat_lit 0) .leaf) (nat_lit 17825793) (nat_lit 0) (.node
  .leaf (nat_lit 17825794) (nat_lit 0) .leaf)))) (nat_lit 17825808) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 17825809) (nat_lit 0) .leaf) (nat_lit 17825824) (nat_lit 0)
  .leaf) (nat_lit 17826048) (nat_lit 0) (.node .leaf (nat_lit 17826049) (nat_lit 0) .leaf))
  (nat_lit 17826064) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17826304) (nat_lit 0) .leaf)
  (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829889) (nat_lit 0) (.node .leaf (nat_lit
  17829904) (nat_lit 0) .leaf))) (nat_lit 17830144) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0) .leaf) (nat_lit 17891344)
  (nat_lit 0) (.node .leaf (nat_lit 17891584) (nat_lit 0) .leaf)) (nat_lit 17895424) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17956864) (nat_lit 0) .leaf) (nat_lit 18874369) (nat_lit 0) (.node
  .leaf (nat_lit 18874384) (nat_lit 0) .leaf))))) (nat_lit 18874624) (nat_lit 0) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904)
  (nat_lit 0) .leaf) (nat_lit 33554433) (nat_lit 0) (.node .leaf (nat_lit 33554434) (nat_lit 0)
  .leaf)) (nat_lit 33554448) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33554449) (nat_lit 0)
  .leaf) (nat_lit 33554464) (nat_lit 0) .leaf) (nat_lit 33554688) (nat_lit 0) (.node .leaf
  (nat_lit 33554689) (nat_lit 0) .leaf))) (nat_lit 33554704) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 33554944) (nat_lit 0) .leaf) (nat_lit 33558528) (nat_lit 0) .leaf)
  (nat_lit 33558529) (nat_lit 0) (.node .leaf (nat_lit 33558544) (nat_lit 0) .leaf)) (nat_lit
  33558784) (nat_lit 0) (.node (.node .leaf (nat_lit 33619968) (nat_lit 0) .leaf) (nat_lit
  33619969) (nat_lit 0) (.node .leaf (nat_lit 33619984) (nat_lit 0) .leaf)))) (nat_lit 33620224)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 33624064) (nat_lit 0) .leaf)
  (nat_lit 33685504) (nat_lit 0) .leaf) (nat_lit 34603008) (nat_lit 0) (.node .leaf (nat_lit
  34603009) (nat_lit 0) .leaf)) (nat_lit 34603024) (nat_lit 0) (.node (.node .leaf (nat_lit
  34603264) (nat_lit 0) .leaf) (nat_lit 34607104) (nat_lit 0) (.node .leaf (nat_lit 34668544)
  (nat_lit 0) .leaf))) (nat_lit 35651584) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  50331648) (nat_lit 0) .leaf) (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit 50331664) (nat_lit
  0) (.node .leaf (nat_lit 50331904) (nat_lit 0) .leaf)) (nat_lit 50335744) (nat_lit 0) (.node
  (.node .leaf (nat_lit 50397184) (nat_lit 0) .leaf) (nat_lit 51380224) (nat_lit 0) (.node .leaf
  (nat_lit 67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E54 : List (List ℕ) := (keysK tE54).map (digsK 7)
/-- The rows of the class 54, with the losses. -/
def U54 : List (List ℤ) := [[0, 0, 0, -1, 0, 0, 1], [0, 0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 1, 0, 1,
  -1, 1], [0, 0, 1, 1, 1,
  0, -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1,
  1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0,
  1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0,
  0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 54. -/
def S54 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, -1, 0, 0, 1], [[0, 0, 0, 1, 0, 0, 1], [0,
  0, 0, 1, 0, 3, 1], [0, 0, 0, 1, 3, 0, 1],
  [0, 0, 3, 1, 0, 0, 1], [0, 3, 0, 1, 0, 0, 1], [3, 0, 0, 1, 0, 0, 1]]), ([0, 0, 1, 1, 0, 1, -1,
  1], [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 3, 1, 1], [0, 0, 1, 0, 0, 0, 1], [0, 0, 1, 0, 3, 0, 1],
  [0, 3, 0, 0, 0, 1, 1], [0, 3, 1, 0, 0, 0, 1], [3, 0, 0, 0, 0, 1, 1], [3, 0, 1, 0, 0, 0, 1]]),
  ([0, 0, 1, 1, 1, 0, -1, 1], [[0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 3, 1], [0, 0, 1, 0, 0, 3,
  1], [0, 2, 0, 0, 1, 1, 1], [2, 0, 0, 0, 1, 1, 1]]), ([1, 1, 0, 1, 0, 0, -1, 1], [[0, 1, 0, 0, 1,
  1, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 0, 2, 1, 1], [0, 1, 1, 0, 0, 0, 1], [0, 1, 1, 0, 0, 2,
  1], [0, 1, 1, 0, 2, 0, 1], [0, 1, 3, 0, 0, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 1, 2, 1],
  [1, 0, 0, 0, 2, 1, 1], [1, 0, 1, 0, 0, 0, 1], [1, 0, 1, 0, 0, 2, 1], [1, 0, 1, 0, 2, 0, 1], [1,
  0, 3, 0, 0, 0, 1]]), ([1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 1, 2, 1, 1],
  [0, 0, 1, 1, 0, 0, 1], [0, 0, 1, 1, 2, 0, 1], [0, 1, 0, 1, 0, 0, 1], [0, 1, 0, 1, 2, 0, 1], [1,
  0, 0, 1, 0, 0, 1], [1, 0, 0, 1, 2, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 1, 1, 1, 1],
  [0, 0, 0, 1, 1, 2, 1], [0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 1, 0, 2, 1], [1, 0, 0, 1, 0, 2, 1]]),
  ([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 1, 1, 0, 1, 1], [0, 0, 1, 1, 1, 0, 1], [0, 0, 2, 1, 0, 0,
  1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 1],
  [0, 1, 2, 0, 0, 0, 1], [0, 2, 0, 1, 0, 0, 1], [0, 2, 1, 0, 0, 0, 1], [1, 0, 0, 1, 0, 1, 1], [1,
  0, 0, 1, 1, 0, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 0, 1], [1, 0, 2, 0, 0, 0, 1], [2, 0,
  0, 1, 0, 0, 1], [2, 0, 1, 0, 0, 0, 1]]), ([0, 0, 1, 1, 1, 1, -2, 1], [[0, 1, 1, 1, 0, 0, 1], [0,
  2, 0, 1, 0, 1, 1], [0, 2, 0, 1, 1, 0, 1], [0, 2, 1, 0, 0, 1, 1], [0, 2, 1, 0, 1, 0, 1], [0, 2,
  1, 1, 0, 0, 1], [0, 2, 2, 0, 0, 0, 1], [1, 0, 1, 1, 0, 0, 1], [2, 0, 0, 1, 0, 1, 1], [2, 0, 0,
  1, 1, 0, 1], [2, 0, 1, 0, 0, 1, 1], [2, 0, 1, 0, 1, 0, 1], [2, 0, 1, 1, 0, 0, 1], [2, 0, 2, 0,
  0, 0, 1]]), ([0, 0, 0, 0, 1, 1, -1, 1], [[0, 0, 2, 1, 0, 1, 1], [0, 0, 2, 1, 1, 0, 1], [0, 1, 2,
  0, 0, 1, 1], [0, 1, 2, 0, 1, 0, 1], [1, 0, 2, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 1]])]
theorem ok54 : FacetFamily.Ok 6 (A54.map fun a => (a, 1)) U54 ![32, 32, 37, 30, 46, 46] 59 4 S54 :=
  by decide +kernel
/-- The facet family of the class 54. -/
noncomputable def F54 : FacetFamily 6 := FacetFamily.ofCheck (A54.map fun a => (a, 1)) U54 _ _ 4
  S54 ok54
/-- The packed raises of the exponents. -/
def As54 : List ℕ := [(nat_lit 1157442696688701441), (nat_lit 2310364205876776961), (nat_lit
  76578786119782401),
  (nat_lit 1229500295307857921), (nat_lit 148636384738938881), (nat_lit 1161946300896321793),
  (nat_lit 81082390327402753), (nat_lit 1153220572039090176), (nat_lit 2306142081227165696),
  (nat_lit 72356661470171136), (nat_lit 1225278170658246656), (nat_lit 144414260089327616),
  (nat_lit 4802667058635008), (nat_lit 1157724176246710528), (nat_lit 76860265677791488), (nat_lit
  9306271266255360), (nat_lit 1157460293438218257), (nat_lit 76596382869299217), (nat_lit
  1153238168788606992), (nat_lit 72374258219687952), (nat_lit 4820263808151824), (nat_lit
  1157426203762622721), (nat_lit 2310347712950698241), (nat_lit 76562293193703681), (nat_lit
  1229483802381779201), (nat_lit 148619891812860161), (nat_lit 1161929807970243073), (nat_lit
  81065897401324033), (nat_lit 1153204079113011456), (nat_lit 2306125588301086976), (nat_lit
  72340168544092416), (nat_lit 1225261677732167936), (nat_lit 144397767163248896), (nat_lit
  4786174132556288), (nat_lit 1157707683320631808), (nat_lit 76843772751712768), (nat_lit
  9289778340176640), (nat_lit 1152940196304519185), (nat_lit 2305861705492594705), (nat_lit
  72076285735600145), (nat_lit 1224997794923675665), (nat_lit 144133884354756625), (nat_lit
  1157443800512139537), (nat_lit 76579889943220497), (nat_lit 300166674452752), (nat_lit
  1153221675862528272), (nat_lit 72357765293609232), (nat_lit 4803770882073104), (nat_lit
  1152957793054036001), (nat_lit 72093882485116961), (nat_lit 317763423969568), (nat_lit
  1157427307586060817), (nat_lit 76563397017141777), (nat_lit 1153205182936449552), (nat_lit
  72341272367530512), (nat_lit 4787277955994384), (nat_lit 1152941300127957281), (nat_lit
  72077389559038241), (nat_lit 301270497890848)]
/-- The packed raises of all exponents. -/
def Es54 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1157442696688701441)), ((nat_lit 0), (nat_lit
  2310364205876776961)),
  ((nat_lit 0), (nat_lit 76578786119782401)), ((nat_lit 0), (nat_lit 1229500295307857921)),
  ((nat_lit 0), (nat_lit 148636384738938881)), ((nat_lit 0), (nat_lit 1161946300896321793)),
  ((nat_lit 0), (nat_lit 81082390327402753)), ((nat_lit 0), (nat_lit 1153220572039090176)),
  ((nat_lit 0), (nat_lit 2306142081227165696)), ((nat_lit 0), (nat_lit 72356661470171136)),
  ((nat_lit 0), (nat_lit 1225278170658246656)), ((nat_lit 0), (nat_lit 144414260089327616)),
  ((nat_lit 0), (nat_lit 4802667058635008)), ((nat_lit 0), (nat_lit 1157724176246710528)),
  ((nat_lit 0), (nat_lit 76860265677791488)), ((nat_lit 0), (nat_lit 9306271266255360)), ((nat_lit
  0), (nat_lit 1157460293438218257)), ((nat_lit 0), (nat_lit 76596382869299217)), ((nat_lit 0),
  (nat_lit 1153238168788606992)), ((nat_lit 0), (nat_lit 72374258219687952)), ((nat_lit 0),
  (nat_lit 4820263808151824)), ((nat_lit 0), (nat_lit 1157426203762622721)), ((nat_lit 0),
  (nat_lit 2310347712950698241)), ((nat_lit 0), (nat_lit 76562293193703681)), ((nat_lit 0),
  (nat_lit 1229483802381779201)), ((nat_lit 0), (nat_lit 148619891812860161)), ((nat_lit 0),
  (nat_lit 1161929807970243073)), ((nat_lit 0), (nat_lit 81065897401324033)), ((nat_lit 0),
  (nat_lit 1153204079113011456)), ((nat_lit 0), (nat_lit 2306125588301086976)), ((nat_lit 0),
  (nat_lit 72340168544092416)), ((nat_lit 0), (nat_lit 1225261677732167936)), ((nat_lit 0),
  (nat_lit 144397767163248896)), ((nat_lit 0), (nat_lit 4786174132556288)), ((nat_lit 0), (nat_lit
  1157707683320631808)), ((nat_lit 0), (nat_lit 76843772751712768)), ((nat_lit 0), (nat_lit
  9289778340176640)), ((nat_lit 0), (nat_lit 1152940196304519185)), ((nat_lit 0), (nat_lit
  2305861705492594705)), ((nat_lit 0), (nat_lit 72076285735600145)), ((nat_lit 0), (nat_lit
  1224997794923675665)), ((nat_lit 0), (nat_lit 144133884354756625)), ((nat_lit 0), (nat_lit
  1157443800512139537)), ((nat_lit 0), (nat_lit 76579889943220497)), ((nat_lit 0), (nat_lit
  300166674452752)), ((nat_lit 0), (nat_lit 1153221675862528272)), ((nat_lit 0), (nat_lit
  72357765293609232)), ((nat_lit 0), (nat_lit 4803770882073104)), ((nat_lit 0), (nat_lit
  1152957793054036001)), ((nat_lit 0), (nat_lit 72093882485116961)), ((nat_lit 0), (nat_lit
  317763423969568)), ((nat_lit 0), (nat_lit 1157427307586060817)), ((nat_lit 0), (nat_lit
  76563397017141777)), ((nat_lit 0), (nat_lit 1153205182936449552)), ((nat_lit 0), (nat_lit
  72341272367530512)), ((nat_lit 0), (nat_lit 4787277955994384)), ((nat_lit 0), (nat_lit
  1152941300127957281)), ((nat_lit 0), (nat_lit 72077389559038241)), ((nat_lit 0), (nat_lit
  301270497890848)), ((nat_lit 16777216), (nat_lit 1157425104520483073)), ((nat_lit 16777216),
  (nat_lit 2310346613708558593)), ((nat_lit 16777216), (nat_lit 76561193951564033)), ((nat_lit
  16777216), (nat_lit 1229482703139639553)), ((nat_lit 16777216), (nat_lit 148618792570720513)),
  ((nat_lit 16777216), (nat_lit 1161928708728103425)), ((nat_lit 16777216), (nat_lit
  81064798159184385)), ((nat_lit 16777216), (nat_lit 1153202979870871808)), ((nat_lit 16777216),
  (nat_lit 2306124489058947328)), ((nat_lit 16777216), (nat_lit 72339069301952768)), ((nat_lit
  16777216), (nat_lit 1225260578490028288)), ((nat_lit 16777216), (nat_lit 144396667921109248)),
  ((nat_lit 16777216), (nat_lit 4785074890416640)), ((nat_lit 16777216), (nat_lit
  1157706584078492160)), ((nat_lit 16777216), (nat_lit 76842673509573120)), ((nat_lit 16777216),
  (nat_lit 9288679098036992)), ((nat_lit 16777216), (nat_lit 1152939097062379537)), ((nat_lit
  16777216), (nat_lit 2305860606250455057)), ((nat_lit 16777216), (nat_lit 72075186493460497)),
  ((nat_lit 16777216), (nat_lit 1224996695681536017)), ((nat_lit 16777216), (nat_lit
  144132785112616977)), ((nat_lit 16777216), (nat_lit 4521192081924369)), ((nat_lit 16777216),
  (nat_lit 1157442701269999889)), ((nat_lit 16777216), (nat_lit 76578790701080849)), ((nat_lit
  16777216), (nat_lit 9024796289544721)), ((nat_lit 16777216), (nat_lit 299067432313104)),
  ((nat_lit 16777216), (nat_lit 1153220576620388624)), ((nat_lit 16777216), (nat_lit
  72356666051469584)), ((nat_lit 16777216), (nat_lit 4802671639933456)), ((nat_lit 16777216),
  (nat_lit 1152956693811896353)), ((nat_lit 16777216), (nat_lit 72092783242977313)), ((nat_lit
  16777216), (nat_lit 4538788831441185)), ((nat_lit 16777216), (nat_lit 316664181829920)),
  ((nat_lit 16777216), (nat_lit 1152922604136300817)), ((nat_lit 16777216), (nat_lit
  2305844113324376337)), ((nat_lit 16777216), (nat_lit 72058693567381777)), ((nat_lit 16777216),
  (nat_lit 1224980202755457297)), ((nat_lit 16777216), (nat_lit 144116292186538257)), ((nat_lit
  16777216), (nat_lit 4504699155845649)), ((nat_lit 16777216), (nat_lit 1157426208343921169)),
  ((nat_lit 16777216), (nat_lit 76562297775002129)), ((nat_lit 16777216), (nat_lit
  9008303363466001)), ((nat_lit 16777216), (nat_lit 282574506234384)), ((nat_lit 16777216),
  (nat_lit 1153204083694309904)), ((nat_lit 16777216), (nat_lit 72340173125390864)), ((nat_lit
  16777216), (nat_lit 4786178713854736)), ((nat_lit 16777216), (nat_lit 18691697742113)),
  ((nat_lit 16777216), (nat_lit 1152940200885817633)), ((nat_lit 16777216), (nat_lit
  72076290316898593)), ((nat_lit 16777216), (nat_lit 4522295905362465)), ((nat_lit 16777216),
  (nat_lit 300171255751200)), ((nat_lit 16777216), (nat_lit 36288447258929)), ((nat_lit 16777216),
  (nat_lit 1152923707959738913)), ((nat_lit 16777216), (nat_lit 72059797390819873)), ((nat_lit
  16777216), (nat_lit 4505802979283745)), ((nat_lit 16777216), (nat_lit 283678329672480)),
  ((nat_lit 16777216), (nat_lit 19795521180209)), ((nat_lit 33554432), (nat_lit
  1152921504894161169)), ((nat_lit 33554432), (nat_lit 2305843014082236689)), ((nat_lit 33554432),
  (nat_lit 72057594325242129)), ((nat_lit 33554432), (nat_lit 1224979103513317649)), ((nat_lit
  33554432), (nat_lit 144115192944398609)), ((nat_lit 33554432), (nat_lit 4503599913706001)),
  ((nat_lit 33554432), (nat_lit 1157425109101781521)), ((nat_lit 33554432), (nat_lit
  76561198532862481)), ((nat_lit 33554432), (nat_lit 9007204121326353)), ((nat_lit 33554432),
  (nat_lit 281475264094736)), ((nat_lit 33554432), (nat_lit 1153202984452170256)), ((nat_lit
  33554432), (nat_lit 72339073883251216)), ((nat_lit 33554432), (nat_lit 4785079471715088)),
  ((nat_lit 33554432), (nat_lit 17592455602465)), ((nat_lit 33554432), (nat_lit
  1152939101643677985)), ((nat_lit 33554432), (nat_lit 72075191074758945)), ((nat_lit 33554432),
  (nat_lit 4521196663222817)), ((nat_lit 33554432), (nat_lit 299072013611552)), ((nat_lit
  33554432), (nat_lit 35189205119281)), ((nat_lit 33554432), (nat_lit 1099529523745)), ((nat_lit
  33554432), (nat_lit 1152922608717599265)), ((nat_lit 33554432), (nat_lit 72058698148680225)),
  ((nat_lit 33554432), (nat_lit 4504703737144097)), ((nat_lit 33554432), (nat_lit
  282579087532832)), ((nat_lit 33554432), (nat_lit 18696279040561)), ((nat_lit 33554432), (nat_lit
  2203352961841)), ((nat_lit 50331648), (nat_lit 287384097)), ((nat_lit 50331648), (nat_lit
  1152921509475459617)), ((nat_lit 50331648), (nat_lit 72057598906540577)), ((nat_lit 50331648),
  (nat_lit 4503604495004449)), ((nat_lit 50331648), (nat_lit 281479845393184)), ((nat_lit
  50331648), (nat_lit 17597036900913)), ((nat_lit 50331648), (nat_lit 1104110822193)), ((nat_lit
  67108864), (nat_lit 4868682545))]
/-- The packed raises of the exponents of numerators. -/
def Et54 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 1157425104520483073)), ((nat_lit
  16777216), (nat_lit
  2310346613708558593)), ((nat_lit 16777216), (nat_lit 76561193951564033)), ((nat_lit 16777216),
  (nat_lit 1229482703139639553)), ((nat_lit 16777216), (nat_lit 148618792570720513)), ((nat_lit
  16777216), (nat_lit 1161928708728103425)), ((nat_lit 16777216), (nat_lit 81064798159184385)),
  ((nat_lit 16777216), (nat_lit 1153202979870871808)), ((nat_lit 16777216), (nat_lit
  2306124489058947328)), ((nat_lit 16777216), (nat_lit 72339069301952768)), ((nat_lit 16777216),
  (nat_lit 1225260578490028288)), ((nat_lit 16777216), (nat_lit 144396667921109248)), ((nat_lit
  16777216), (nat_lit 4785074890416640)), ((nat_lit 16777216), (nat_lit 1157706584078492160)),
  ((nat_lit 16777216), (nat_lit 76842673509573120)), ((nat_lit 16777216), (nat_lit
  9288679098036992)), ((nat_lit 16777216), (nat_lit 1152939097062379537)), ((nat_lit 16777216),
  (nat_lit 2305860606250455057)), ((nat_lit 16777216), (nat_lit 72075186493460497)), ((nat_lit
  16777216), (nat_lit 1224996695681536017)), ((nat_lit 16777216), (nat_lit 144132785112616977)),
  ((nat_lit 16777216), (nat_lit 4521192081924369)), ((nat_lit 16777216), (nat_lit
  1157442701269999889)), ((nat_lit 16777216), (nat_lit 76578790701080849)), ((nat_lit 16777216),
  (nat_lit 9024796289544721)), ((nat_lit 16777216), (nat_lit 299067432313104)), ((nat_lit
  16777216), (nat_lit 1153220576620388624)), ((nat_lit 16777216), (nat_lit 72356666051469584)),
  ((nat_lit 16777216), (nat_lit 4802671639933456)), ((nat_lit 16777216), (nat_lit
  1152956693811896353)), ((nat_lit 16777216), (nat_lit 72092783242977313)), ((nat_lit 16777216),
  (nat_lit 4538788831441185)), ((nat_lit 16777216), (nat_lit 316664181829920)), ((nat_lit
  16777216), (nat_lit 1152922604136300817)), ((nat_lit 16777216), (nat_lit 2305844113324376337)),
  ((nat_lit 16777216), (nat_lit 72058693567381777)), ((nat_lit 16777216), (nat_lit
  1224980202755457297)), ((nat_lit 16777216), (nat_lit 144116292186538257)), ((nat_lit 16777216),
  (nat_lit 4504699155845649)), ((nat_lit 16777216), (nat_lit 1157426208343921169)), ((nat_lit
  16777216), (nat_lit 76562297775002129)), ((nat_lit 16777216), (nat_lit 9008303363466001)),
  ((nat_lit 16777216), (nat_lit 282574506234384)), ((nat_lit 16777216), (nat_lit
  1153204083694309904)), ((nat_lit 16777216), (nat_lit 72340173125390864)), ((nat_lit 16777216),
  (nat_lit 4786178713854736)), ((nat_lit 16777216), (nat_lit 18691697742113)), ((nat_lit
  16777216), (nat_lit 1152940200885817633)), ((nat_lit 16777216), (nat_lit 72076290316898593)),
  ((nat_lit 16777216), (nat_lit 4522295905362465)), ((nat_lit 16777216), (nat_lit
  300171255751200)), ((nat_lit 16777216), (nat_lit 36288447258929)), ((nat_lit 16777216), (nat_lit
  1152923707959738913)), ((nat_lit 16777216), (nat_lit 72059797390819873)), ((nat_lit 16777216),
  (nat_lit 4505802979283745)), ((nat_lit 16777216), (nat_lit 283678329672480)), ((nat_lit
  16777216), (nat_lit 19795521180209)), ((nat_lit 33554432), (nat_lit 1152921504894161169)),
  ((nat_lit 33554432), (nat_lit 2305843014082236689)), ((nat_lit 33554432), (nat_lit
  72057594325242129)), ((nat_lit 33554432), (nat_lit 1224979103513317649)), ((nat_lit 33554432),
  (nat_lit 144115192944398609)), ((nat_lit 33554432), (nat_lit 4503599913706001)), ((nat_lit
  33554432), (nat_lit 1157425109101781521)), ((nat_lit 33554432), (nat_lit 76561198532862481)),
  ((nat_lit 33554432), (nat_lit 9007204121326353)), ((nat_lit 33554432), (nat_lit
  281475264094736)), ((nat_lit 33554432), (nat_lit 1153202984452170256)), ((nat_lit 33554432),
  (nat_lit 72339073883251216)), ((nat_lit 33554432), (nat_lit 4785079471715088)), ((nat_lit
  33554432), (nat_lit 17592455602465)), ((nat_lit 33554432), (nat_lit 1152939101643677985)),
  ((nat_lit 33554432), (nat_lit 72075191074758945)), ((nat_lit 33554432), (nat_lit
  4521196663222817)), ((nat_lit 33554432), (nat_lit 299072013611552)), ((nat_lit 33554432),
  (nat_lit 35189205119281)), ((nat_lit 33554432), (nat_lit 1099529523745)), ((nat_lit 33554432),
  (nat_lit 1152922608717599265)), ((nat_lit 33554432), (nat_lit 72058698148680225)), ((nat_lit
  33554432), (nat_lit 4504703737144097)), ((nat_lit 33554432), (nat_lit 282579087532832)),
  ((nat_lit 33554432), (nat_lit 18696279040561)), ((nat_lit 33554432), (nat_lit 2203352961841)),
  ((nat_lit 50331648), (nat_lit 287384097)), ((nat_lit 50331648), (nat_lit 1152921509475459617)),
  ((nat_lit 50331648), (nat_lit 72057598906540577)), ((nat_lit 50331648), (nat_lit
  4503604495004449)), ((nat_lit 50331648), (nat_lit 281479845393184)), ((nat_lit 50331648),
  (nat_lit 17597036900913)), ((nat_lit 50331648), (nat_lit 1104110822193)), ((nat_lit 67108864),
  (nat_lit 4868682545))]
/-- The rows as pairs of natural numbers. -/
def V54 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C54 : Cols := ⟨[(nat_lit 1427247692705959879821556037729397612583321600), (nat_lit
  1393796574908162709616050671942998794698752), (nat_lit
  1361129467682517123921777207403952996352), (nat_lit 1329227994548185941183710637067337727),
  (nat_lit 1298072977903774032988796354561024), (nat_lit 1266413869115916558455098311680),
  (nat_lit 4948131016192464668031187969), (nat_lit 1210107565283851686118400)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 1152921509188075520), (nat_lit 72057598619156480), (nat_lit 4503604207620352),
  (nat_lit 281479558009087), (nat_lit 17596749516816), (nat_lit 1103823438096), (nat_lit 0),
  (nat_lit 4581298448)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 13456511247), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
