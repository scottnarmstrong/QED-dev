/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 23 to 24 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleKey

/-! ### The class 23: 6 lines -/

/-- The exponents of the class 23. -/
noncomputable def A23 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65808), (nat_lit 65824),
  (nat_lit 66049), (nat_lit 66064), (nat_lit
  69633), (nat_lit 69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904),
  (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 131329), (nat_lit
  131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424), (nat_lit 1048833), (nat_lit
  1048848), (nat_lit 1048864), (nat_lit 1049089), (nat_lit 1049104), (nat_lit 1052673), (nat_lit
  1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit
  1053184), (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit
  1114128), (nat_lit 1114144), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1118208), (nat_lit
  1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649), (nat_lit
  1179664), (nat_lit 1183744), (nat_lit 2097409), (nat_lit 2097424), (nat_lit 2101249), (nat_lit
  2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2166784)].map (digsK
  6)
/-- The exponents of the class 23 with the total power of the variables off the face, packed. -/
def tE23 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) (.node .leaf (nat_lit 66049)
  (nat_lit 0) .leaf)) (nat_lit 66064) (nat_lit 0) (.node (.node .leaf (nat_lit 69633) (nat_lit 0)
  .leaf) (nat_lit 69648) (nat_lit 0) (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf))) (nat_lit
  69888) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit
  69904) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0) (.node .leaf (nat_lit 73729) (nat_lit 0)
  .leaf)) (nat_lit 73744) (nat_lit 0) (.node (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf)
  (nat_lit 131329) (nat_lit 0) (.node .leaf (nat_lit 131344) (nat_lit 0) .leaf)))) (nat_lit
  135169) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf)
  (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) (.node .leaf (nat_lit 1048848)
  (nat_lit 0) .leaf)) (nat_lit 1048864) (nat_lit 0) (.node (.node .leaf (nat_lit 1049089) (nat_lit
  0) .leaf) (nat_lit 1049104) (nat_lit 0) (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf)))
  (nat_lit 1052688) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1052704) (nat_lit 0)
  .leaf) (nat_lit 1052928) (nat_lit 0) .leaf) (nat_lit 1052929) (nat_lit 0) (.node .leaf (nat_lit
  1052944) (nat_lit 0) .leaf)) (nat_lit 1053184) (nat_lit 0) (.node (.node .leaf (nat_lit 1056769)
  (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) (.node .leaf (nat_lit 1057024) (nat_lit 0)
  .leaf))))) (nat_lit 1114113) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1114369)
  (nat_lit 0) (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf)) (nat_lit 1118208) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node
  .leaf (nat_lit 1118464) (nat_lit 0) .leaf))) (nat_lit 1122304) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit
  1183744) (nat_lit 0) (.node .leaf (nat_lit 2097409) (nat_lit 0) .leaf)) (nat_lit 2097424)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit
  0) (.node .leaf (nat_lit 2101504) (nat_lit 0) .leaf)))) (nat_lit 2162689) (nat_lit 0) (.node
  (.node (.node (.node (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit 2166784)
  (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) (.node .leaf (nat_lit 16777488) (nat_lit 0)
  .leaf)) (nat_lit 16777504) (nat_lit 0) (.node (.node .leaf (nat_lit 16777729) (nat_lit 0) .leaf)
  (nat_lit 16777744) (nat_lit 0) (.node .leaf (nat_lit 16781313) (nat_lit 0) .leaf))) (nat_lit
  16781328) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16781344) (nat_lit 0) .leaf)
  (nat_lit 16781568) (nat_lit 0) .leaf) (nat_lit 16781569) (nat_lit 0) (.node .leaf (nat_lit
  16781584) (nat_lit 0) .leaf)) (nat_lit 16781824) (nat_lit 0) (.node (.node .leaf (nat_lit
  16785409) (nat_lit 0) .leaf) (nat_lit 16785424) (nat_lit 0) (.node .leaf (nat_lit 16785664)
  (nat_lit 0) .leaf)))))) (nat_lit 16842753) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf) (nat_lit 16842784) (nat_lit 0) .leaf)
  (nat_lit 16843008) (nat_lit 0) (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf)) (nat_lit
  16843024) (nat_lit 0) (.node (.node .leaf (nat_lit 16843264) (nat_lit 0) .leaf) (nat_lit
  16846848) (nat_lit 0) (.node .leaf (nat_lit 16846849) (nat_lit 0) .leaf))) (nat_lit 16846864)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16847104) (nat_lit 0) .leaf) (nat_lit
  16850944) (nat_lit 0) .leaf) (nat_lit 16908289) (nat_lit 0) (.node .leaf (nat_lit 16908304)
  (nat_lit 0) .leaf)) (nat_lit 16908544) (nat_lit 0) (.node (.node .leaf (nat_lit 16912384)
  (nat_lit 0) .leaf) (nat_lit 17825793) (nat_lit 0) (.node .leaf (nat_lit 17825808) (nat_lit 0)
  .leaf)))) (nat_lit 17825824) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  17826048) (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit 17826064) (nat_lit
  0) (.node .leaf (nat_lit 17826304) (nat_lit 0) .leaf)) (nat_lit 17829888) (nat_lit 0) (.node
  (.node .leaf (nat_lit 17829889) (nat_lit 0) .leaf) (nat_lit 17829904) (nat_lit 0) (.node .leaf
  (nat_lit 17830144) (nat_lit 0) .leaf))) (nat_lit 17833984) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0) .leaf)
  (nat_lit 17891344) (nat_lit 0) (.node .leaf (nat_lit 17891584) (nat_lit 0) .leaf)) (nat_lit
  17895424) (nat_lit 0) (.node (.node .leaf (nat_lit 17956864) (nat_lit 0) .leaf) (nat_lit
  18874369) (nat_lit 0) (.node .leaf (nat_lit 18874384) (nat_lit 0) .leaf))))) (nat_lit 18874624)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 18878464) (nat_lit 0)
  .leaf) (nat_lit 18939904) (nat_lit 0) .leaf) (nat_lit 33554433) (nat_lit 0) (.node .leaf
  (nat_lit 33554448) (nat_lit 0) .leaf)) (nat_lit 33554464) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33554688) (nat_lit 0) .leaf) (nat_lit 33554689) (nat_lit 0) (.node .leaf (nat_lit
  33554704) (nat_lit 0) .leaf))) (nat_lit 33554944) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 33558528) (nat_lit 0) .leaf) (nat_lit 33558529) (nat_lit 0) .leaf) (nat_lit 33558544)
  (nat_lit 0) (.node .leaf (nat_lit 33558784) (nat_lit 0) .leaf)) (nat_lit 33562624) (nat_lit 0)
  (.node (.node .leaf (nat_lit 33619968) (nat_lit 0) .leaf) (nat_lit 33619969) (nat_lit 0) (.node
  .leaf (nat_lit 33619984) (nat_lit 0) .leaf)))) (nat_lit 33620224) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 33624064) (nat_lit 0) .leaf) (nat_lit 33685504) (nat_lit 0)
  .leaf) (nat_lit 34603008) (nat_lit 0) (.node .leaf (nat_lit 34603009) (nat_lit 0) .leaf))
  (nat_lit 34603024) (nat_lit 0) (.node (.node .leaf (nat_lit 34603264) (nat_lit 0) .leaf)
  (nat_lit 34607104) (nat_lit 0) (.node .leaf (nat_lit 34668544) (nat_lit 0) .leaf))) (nat_lit
  35651584) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 50331648) (nat_lit 0) .leaf)
  (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit 50331664) (nat_lit 0) (.node .leaf (nat_lit
  50331904) (nat_lit 0) .leaf)) (nat_lit 50335744) (nat_lit 0) (.node (.node .leaf (nat_lit
  50397184) (nat_lit 0) .leaf) (nat_lit 51380224) (nat_lit 0) (.node .leaf (nat_lit 67108864)
  (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E23 : List (List ℕ) := (keysK tE23).map (digsK 7)
/-- The rows of the class 23, with the losses. -/
def U23 : List (List ℤ) := [[-2, -1, 0, 0, 0, 0, 2], [0, 0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 1, 0, 1,
  -1, 1], [0, 0, 1, 1, 1,
  0, -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1, 1, 0, 0, 1, -1, 1], [1,
  1, 1, 0, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0,
  -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0,
  0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0,
  0, 0, 0]]
/-- The completeness of the rows of the class 23. -/
def S23 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 3, 1],
  [0, 0, 0, 0, 3, 0, 1], [0, 0, 0, 3, 0, 0,
  1], [0, 0, 3, 0, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1], [3, 0, 0, 0, 0, 0, 1]]), ([1, 1, 1, 0, 1, 1,
  -2, 1], [[0, 0, 0, 1, 0, 2, 1], [0, 0, 0, 1, 2, 0, 1], [0, 0, 0, 2, 0, 2, 1], [0, 0, 0, 2, 2, 0,
  1], [0, 0, 2, 1, 0, 0, 1], [0, 0, 2, 2, 0, 0, 1], [0, 2, 0, 1, 0, 0, 1], [0, 2, 0, 2, 0, 0, 1],
  [2, 0, 0, 1, 0, 0, 1], [2, 0, 0, 2, 0, 0, 1]]), ([1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 0, 1, 2,
  1], [0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 1, 0, 1], [0, 0, 2, 0, 1, 0, 1],
  [0, 0, 2, 0, 2, 0, 1], [0, 1, 0, 1, 1, 0, 1], [0, 2, 0, 0, 1, 0, 1], [0, 2, 0, 0, 2, 0, 1], [1,
  0, 0, 1, 1, 0, 1], [2, 0, 0, 0, 1, 0, 1], [2, 0, 0, 0, 2, 0, 1]]), ([1, 1, 1, 0, 0, 1, -1, 1],
  [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 1, 2, 0, 1], [0, 0, 1, 2, 1, 0, 1], [0,
  1, 0, 1, 2, 0, 1], [0, 1, 0, 2, 1, 0, 1], [1, 0, 0, 1, 2, 0, 1], [1, 0, 0, 2, 1, 0, 1]]), ([1,
  1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 0, 1, 3, 1], [0, 0, 1, 0, 0, 2, 1], [0, 0, 1, 0, 0, 3, 1], [0,
  0, 1, 1, 0, 1, 1], [0, 0, 1, 2, 0, 1, 1], [0, 1, 0, 0, 0, 2, 1], [0, 1, 0, 0, 0, 3, 1], [0, 1,
  0, 1, 0, 1, 1], [0, 1, 0, 2, 0, 1, 1], [1, 0, 0, 0, 0, 2, 1], [1, 0, 0, 0, 0, 3, 1], [1, 0, 0,
  1, 0, 1, 1], [1, 0, 0, 2, 0, 1, 1]]), ([-2, -1, 0, 0, 0, 0, 2], [[0, 2, 0, 0, 0, 1, 1], [0, 2,
  0, 0, 0, 2, 1], [0, 2, 1, 0, 0, 0, 1], [0, 2, 2, 0, 0, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0,
  0, 2, 1, 1], [1, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 2, 0, 1], [1, 0, 1, 1, 0, 0, 1], [1, 0, 1, 2,
  0, 0, 1], [1, 0, 2, 0, 0, 0, 1], [1, 0, 3, 0, 0, 0, 1]]), ([0, 0, 1, 1, 0, 1, -1, 1], [[0, 1, 0,
  0, 1, 1, 1], [0, 1, 0, 0, 2, 1, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 2, 0, 1], [0, 2, 0, 0,
  1, 1, 1], [0, 2, 0, 1, 1, 0, 1], [0, 2, 1, 0, 1, 0, 1]]), ([0, 0, 1, 1, 1, 1, -2, 1], [[0, 1, 1,
  1, 0, 0, 1], [0, 1, 2, 0, 0, 0, 1]]), ([0, 0, 1, 1, 1, 0, -1, 1], [[0, 1, 0, 1, 0, 2, 1], [0, 1,
  1, 0, 0, 1, 1], [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 0, 0, 1, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 0,
  1, 0, 2, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 2, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0,
  0, 1, 1, 2, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 1, 0, 2, 1], [0, 0, 2, 0, 0, 1, 1], [0, 0, 2,
  0, 0, 2, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 1, 0, 0, 2, 1]]), ([1, 1, 0, 1, 0, 0, -1, 1], [[0, 0,
  3, 1, 0, 0, 1], [0, 1, 3, 0, 0, 0, 1]]), ([0, 0, 0, 0, 1, 1, -1, 1], [[0, 0, 2, 1, 0, 1, 1], [0,
  0, 2, 1, 1, 0, 1], [0, 1, 2, 0, 0, 1, 1], [0, 1, 2, 0, 1, 0, 1], [1, 0, 2, 0, 0, 1, 1], [1, 0,
  2, 0, 1, 0, 1]])]
theorem ok23 : FacetFamily.Ok 6 (A23.map fun a => (a, 1)) U23 ![19, 29, 35, 40, 44, 44] 56 4 S23 :=
  by decide +kernel
/-- The facet family of the class 23. -/
noncomputable def F23 : FacetFamily 6 := FacetFamily.ofCheck (A23.map fun a => (a, 1)) U23 _ _ 4
  S23 ok23
/-- The packed raises of the exponents. -/
def As23 : List ℕ := [(nat_lit 4740885285641752940544), (nat_lit 313666707951460552705), (nat_lit
  608814631895811756032), (nat_lit 4759332048480459890944), (nat_lit 332113470790167503105),
  (nat_lit 4723591463068071104512), (nat_lit 296372885377778716673), (nat_lit
  591520809322129920000), (nat_lit 19671724272134463746), (nat_lit 4742038225906778054912),
  (nat_lit 314819648216485667073), (nat_lit 38118487110841414146), (nat_lit
  4724744403333096218880), (nat_lit 297525825642803831041), (nat_lit 20824664537159578114),
  (nat_lit 4740957361932052013072), (nat_lit 313738784241759625233), (nat_lit
  4723663539358370177040), (nat_lit 296444961668077789201), (nat_lit 19743800562433536274),
  (nat_lit 4740817730616298569984), (nat_lit 313599152926006182145), (nat_lit
  608747076870357385472), (nat_lit 4759264493455005520384), (nat_lit 332045915764713132545),
  (nat_lit 4723523908042616733952), (nat_lit 296305330352324346113), (nat_lit
  591453254296675549440), (nat_lit 19604169246680093186), (nat_lit 4741970670881323684352),
  (nat_lit 314752093191031296513), (nat_lit 38050932085387043586), (nat_lit
  4724676848307641848320), (nat_lit 297458270617349460481), (nat_lit 20757109511705207554),
  (nat_lit 4722443044067890692112), (nat_lit 295224466377598304273), (nat_lit
  590372390321949507600), (nat_lit 4740889806906597642512), (nat_lit 313671229216305254673),
  (nat_lit 1229482698272215314), (nat_lit 4723595984332915806480), (nat_lit
  296377406642623418641), (nat_lit 19676245536979165714), (nat_lit 2382422963297329682), (nat_lit
  4722515120358189764640), (nat_lit 295296542667897376801), (nat_lit 1301558988571287842),
  (nat_lit 4740822251881143271952), (nat_lit 313603674190850884113), (nat_lit
  4723528429307461435920), (nat_lit 296309851617169048081), (nat_lit 19608690511524795154),
  (nat_lit 4722447565332735394080), (nat_lit 295228987642443006241), (nat_lit
  1234003963116917282)]
/-- The packed raises of all exponents. -/
def Es23 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 4740885285641752940544)), ((nat_lit 0), (nat_lit
  313666707951460552705)), ((nat_lit 0), (nat_lit 608814631895811756032)), ((nat_lit 0), (nat_lit
  4759332048480459890944)), ((nat_lit 0), (nat_lit 332113470790167503105)), ((nat_lit 0), (nat_lit
  4723591463068071104512)), ((nat_lit 0), (nat_lit 296372885377778716673)), ((nat_lit 0), (nat_lit
  591520809322129920000)), ((nat_lit 0), (nat_lit 19671724272134463746)), ((nat_lit 0), (nat_lit
  4742038225906778054912)), ((nat_lit 0), (nat_lit 314819648216485667073)), ((nat_lit 0), (nat_lit
  38118487110841414146)), ((nat_lit 0), (nat_lit 4724744403333096218880)), ((nat_lit 0), (nat_lit
  297525825642803831041)), ((nat_lit 0), (nat_lit 20824664537159578114)), ((nat_lit 0), (nat_lit
  4740957361932052013072)), ((nat_lit 0), (nat_lit 313738784241759625233)), ((nat_lit 0), (nat_lit
  4723663539358370177040)), ((nat_lit 0), (nat_lit 296444961668077789201)), ((nat_lit 0), (nat_lit
  19743800562433536274)), ((nat_lit 0), (nat_lit 4740817730616298569984)), ((nat_lit 0), (nat_lit
  313599152926006182145)), ((nat_lit 0), (nat_lit 608747076870357385472)), ((nat_lit 0), (nat_lit
  4759264493455005520384)), ((nat_lit 0), (nat_lit 332045915764713132545)), ((nat_lit 0), (nat_lit
  4723523908042616733952)), ((nat_lit 0), (nat_lit 296305330352324346113)), ((nat_lit 0), (nat_lit
  591453254296675549440)), ((nat_lit 0), (nat_lit 19604169246680093186)), ((nat_lit 0), (nat_lit
  4741970670881323684352)), ((nat_lit 0), (nat_lit 314752093191031296513)), ((nat_lit 0), (nat_lit
  38050932085387043586)), ((nat_lit 0), (nat_lit 4724676848307641848320)), ((nat_lit 0), (nat_lit
  297458270617349460481)), ((nat_lit 0), (nat_lit 20757109511705207554)), ((nat_lit 0), (nat_lit
  4722443044067890692112)), ((nat_lit 0), (nat_lit 295224466377598304273)), ((nat_lit 0), (nat_lit
  590372390321949507600)), ((nat_lit 0), (nat_lit 4740889806906597642512)), ((nat_lit 0), (nat_lit
  313671229216305254673)), ((nat_lit 0), (nat_lit 1229482698272215314)), ((nat_lit 0), (nat_lit
  4723595984332915806480)), ((nat_lit 0), (nat_lit 296377406642623418641)), ((nat_lit 0), (nat_lit
  19676245536979165714)), ((nat_lit 0), (nat_lit 2382422963297329682)), ((nat_lit 0), (nat_lit
  4722515120358189764640)), ((nat_lit 0), (nat_lit 295296542667897376801)), ((nat_lit 0), (nat_lit
  1301558988571287842)), ((nat_lit 0), (nat_lit 4740822251881143271952)), ((nat_lit 0), (nat_lit
  313603674190850884113)), ((nat_lit 0), (nat_lit 4723528429307461435920)), ((nat_lit 0), (nat_lit
  296309851617169048081)), ((nat_lit 0), (nat_lit 19608690511524795154)), ((nat_lit 0), (nat_lit
  4722447565332735394080)), ((nat_lit 0), (nat_lit 295228987642443006241)), ((nat_lit 0), (nat_lit
  1234003963116917282)), ((nat_lit 16777216), (nat_lit 4740813228116452315392)), ((nat_lit
  16777216), (nat_lit 313594650426159927553)), ((nat_lit 16777216), (nat_lit
  608742574370511130880)), ((nat_lit 16777216), (nat_lit 4759259990955159265792)), ((nat_lit
  16777216), (nat_lit 332041413264866877953)), ((nat_lit 16777216), (nat_lit
  4723519405542770479360)), ((nat_lit 16777216), (nat_lit 296300827852478091521)), ((nat_lit
  16777216), (nat_lit 591448751796829294848)), ((nat_lit 16777216), (nat_lit
  19599666746833838594)), ((nat_lit 16777216), (nat_lit 4741966168381477429760)), ((nat_lit
  16777216), (nat_lit 314747590691185041921)), ((nat_lit 16777216), (nat_lit
  38046429585540788994)), ((nat_lit 16777216), (nat_lit 4724672345807795593728)), ((nat_lit
  16777216), (nat_lit 297453768117503205889)), ((nat_lit 16777216), (nat_lit
  20752607011858952962)), ((nat_lit 16777216), (nat_lit 4722438541568044437520)), ((nat_lit
  16777216), (nat_lit 295219963877752049681)), ((nat_lit 16777216), (nat_lit
  590367887822103253008)), ((nat_lit 16777216), (nat_lit 18518802772107796754)), ((nat_lit
  16777216), (nat_lit 4740885304406751387920)), ((nat_lit 16777216), (nat_lit
  313666726716459000081)), ((nat_lit 16777216), (nat_lit 36965565610814747154)), ((nat_lit
  16777216), (nat_lit 1224980198425960722)), ((nat_lit 16777216), (nat_lit
  4723591481833069551888)), ((nat_lit 16777216), (nat_lit 296372904142777164049)), ((nat_lit
  16777216), (nat_lit 19671743037132911122)), ((nat_lit 16777216), (nat_lit 2377920463451075090)),
  ((nat_lit 16777216), (nat_lit 4722510617858343510048)), ((nat_lit 16777216), (nat_lit
  295292040168051122209)), ((nat_lit 16777216), (nat_lit 18590879062406869282)), ((nat_lit
  16777216), (nat_lit 1297056488725033250)), ((nat_lit 16777216), (nat_lit
  4722370986542590066960)), ((nat_lit 16777216), (nat_lit 295152408852297679121)), ((nat_lit
  16777216), (nat_lit 590300332796648882448)), ((nat_lit 16777216), (nat_lit
  18451247746653426194)), ((nat_lit 16777216), (nat_lit 4740817749381297017360)), ((nat_lit
  16777216), (nat_lit 313599171691004629521)), ((nat_lit 16777216), (nat_lit
  36898010585360376594)), ((nat_lit 16777216), (nat_lit 1157425172971590162)), ((nat_lit
  16777216), (nat_lit 4723523926807615181328)), ((nat_lit 16777216), (nat_lit
  296305349117322793489)), ((nat_lit 16777216), (nat_lit 19604188011678540562)), ((nat_lit
  16777216), (nat_lit 2310365437996704530)), ((nat_lit 16777216), (nat_lit 76561198245548322)),
  ((nat_lit 16777216), (nat_lit 4722443062832889139488)), ((nat_lit 16777216), (nat_lit
  295224485142596751649)), ((nat_lit 16777216), (nat_lit 18523324036952498722)), ((nat_lit
  16777216), (nat_lit 1229501463270662690)), ((nat_lit 16777216), (nat_lit 148637488544620850)),
  ((nat_lit 16777216), (nat_lit 4722375507807434768928)), ((nat_lit 16777216), (nat_lit
  295156930117142381089)), ((nat_lit 16777216), (nat_lit 18455769011498128162)), ((nat_lit
  16777216), (nat_lit 1161946437816292130)), ((nat_lit 16777216), (nat_lit 81082463090250290)),
  ((nat_lit 33554432), (nat_lit 4722366484042743812368)), ((nat_lit 33554432), (nat_lit
  295147906352451424529)), ((nat_lit 33554432), (nat_lit 590295830296802627856)), ((nat_lit
  33554432), (nat_lit 18446745246807171602)), ((nat_lit 33554432), (nat_lit
  4740813246881450762768)), ((nat_lit 33554432), (nat_lit 313594669191158374929)), ((nat_lit
  33554432), (nat_lit 36893508085514122002)), ((nat_lit 33554432), (nat_lit 1152922673125335570)),
  ((nat_lit 33554432), (nat_lit 4723519424307768926736)), ((nat_lit 33554432), (nat_lit
  296300846617476538897)), ((nat_lit 33554432), (nat_lit 19599685511832285970)), ((nat_lit
  33554432), (nat_lit 2305862938150449938)), ((nat_lit 33554432), (nat_lit 72058698399293730)),
  ((nat_lit 33554432), (nat_lit 4722438560333042884896)), ((nat_lit 33554432), (nat_lit
  295219982642750497057)), ((nat_lit 33554432), (nat_lit 18518821537106244130)), ((nat_lit
  33554432), (nat_lit 1224998963424408098)), ((nat_lit 33554432), (nat_lit 144134988698366258)),
  ((nat_lit 33554432), (nat_lit 4503672944923170)), ((nat_lit 33554432), (nat_lit
  4722371005307588514336)), ((nat_lit 33554432), (nat_lit 295152427617296126497)), ((nat_lit
  33554432), (nat_lit 18451266511651873570)), ((nat_lit 33554432), (nat_lit 1157443937970037538)),
  ((nat_lit 33554432), (nat_lit 76579963243995698)), ((nat_lit 33554432), (nat_lit
  9024937789625138)), ((nat_lit 50331648), (nat_lit 1173098668578)), ((nat_lit 50331648), (nat_lit
  4722366502807742259744)), ((nat_lit 50331648), (nat_lit 295147925117449871905)), ((nat_lit
  50331648), (nat_lit 18446764011805618978)), ((nat_lit 50331648), (nat_lit 1152941438123782946)),
  ((nat_lit 50331648), (nat_lit 72077463397741106)), ((nat_lit 50331648), (nat_lit
  4522437943370546)), ((nat_lit 67108864), (nat_lit 19938097115954))]
/-- The packed raises of the exponents of numerators. -/
def Et23 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 4740813228116452315392)), ((nat_lit
  16777216), (nat_lit
  313594650426159927553)), ((nat_lit 16777216), (nat_lit 608742574370511130880)), ((nat_lit
  16777216), (nat_lit 4759259990955159265792)), ((nat_lit 16777216), (nat_lit
  332041413264866877953)), ((nat_lit 16777216), (nat_lit 4723519405542770479360)), ((nat_lit
  16777216), (nat_lit 296300827852478091521)), ((nat_lit 16777216), (nat_lit
  591448751796829294848)), ((nat_lit 16777216), (nat_lit 19599666746833838594)), ((nat_lit
  16777216), (nat_lit 4741966168381477429760)), ((nat_lit 16777216), (nat_lit
  314747590691185041921)), ((nat_lit 16777216), (nat_lit 38046429585540788994)), ((nat_lit
  16777216), (nat_lit 4724672345807795593728)), ((nat_lit 16777216), (nat_lit
  297453768117503205889)), ((nat_lit 16777216), (nat_lit 20752607011858952962)), ((nat_lit
  16777216), (nat_lit 4722438541568044437520)), ((nat_lit 16777216), (nat_lit
  295219963877752049681)), ((nat_lit 16777216), (nat_lit 590367887822103253008)), ((nat_lit
  16777216), (nat_lit 18518802772107796754)), ((nat_lit 16777216), (nat_lit
  4740885304406751387920)), ((nat_lit 16777216), (nat_lit 313666726716459000081)), ((nat_lit
  16777216), (nat_lit 36965565610814747154)), ((nat_lit 16777216), (nat_lit 1224980198425960722)),
  ((nat_lit 16777216), (nat_lit 4723591481833069551888)), ((nat_lit 16777216), (nat_lit
  296372904142777164049)), ((nat_lit 16777216), (nat_lit 19671743037132911122)), ((nat_lit
  16777216), (nat_lit 2377920463451075090)), ((nat_lit 16777216), (nat_lit
  4722510617858343510048)), ((nat_lit 16777216), (nat_lit 295292040168051122209)), ((nat_lit
  16777216), (nat_lit 18590879062406869282)), ((nat_lit 16777216), (nat_lit 1297056488725033250)),
  ((nat_lit 16777216), (nat_lit 4722370986542590066960)), ((nat_lit 16777216), (nat_lit
  295152408852297679121)), ((nat_lit 16777216), (nat_lit 590300332796648882448)), ((nat_lit
  16777216), (nat_lit 18451247746653426194)), ((nat_lit 16777216), (nat_lit
  4740817749381297017360)), ((nat_lit 16777216), (nat_lit 313599171691004629521)), ((nat_lit
  16777216), (nat_lit 36898010585360376594)), ((nat_lit 16777216), (nat_lit 1157425172971590162)),
  ((nat_lit 16777216), (nat_lit 4723523926807615181328)), ((nat_lit 16777216), (nat_lit
  296305349117322793489)), ((nat_lit 16777216), (nat_lit 19604188011678540562)), ((nat_lit
  16777216), (nat_lit 2310365437996704530)), ((nat_lit 16777216), (nat_lit 76561198245548322)),
  ((nat_lit 16777216), (nat_lit 4722443062832889139488)), ((nat_lit 16777216), (nat_lit
  295224485142596751649)), ((nat_lit 16777216), (nat_lit 18523324036952498722)), ((nat_lit
  16777216), (nat_lit 1229501463270662690)), ((nat_lit 16777216), (nat_lit 148637488544620850)),
  ((nat_lit 16777216), (nat_lit 4722375507807434768928)), ((nat_lit 16777216), (nat_lit
  295156930117142381089)), ((nat_lit 16777216), (nat_lit 18455769011498128162)), ((nat_lit
  16777216), (nat_lit 1161946437816292130)), ((nat_lit 16777216), (nat_lit 81082463090250290)),
  ((nat_lit 33554432), (nat_lit 4722366484042743812368)), ((nat_lit 33554432), (nat_lit
  295147906352451424529)), ((nat_lit 33554432), (nat_lit 590295830296802627856)), ((nat_lit
  33554432), (nat_lit 18446745246807171602)), ((nat_lit 33554432), (nat_lit
  4740813246881450762768)), ((nat_lit 33554432), (nat_lit 313594669191158374929)), ((nat_lit
  33554432), (nat_lit 36893508085514122002)), ((nat_lit 33554432), (nat_lit 1152922673125335570)),
  ((nat_lit 33554432), (nat_lit 4723519424307768926736)), ((nat_lit 33554432), (nat_lit
  296300846617476538897)), ((nat_lit 33554432), (nat_lit 19599685511832285970)), ((nat_lit
  33554432), (nat_lit 2305862938150449938)), ((nat_lit 33554432), (nat_lit 72058698399293730)),
  ((nat_lit 33554432), (nat_lit 4722438560333042884896)), ((nat_lit 33554432), (nat_lit
  295219982642750497057)), ((nat_lit 33554432), (nat_lit 18518821537106244130)), ((nat_lit
  33554432), (nat_lit 1224998963424408098)), ((nat_lit 33554432), (nat_lit 144134988698366258)),
  ((nat_lit 33554432), (nat_lit 4503672944923170)), ((nat_lit 33554432), (nat_lit
  4722371005307588514336)), ((nat_lit 33554432), (nat_lit 295152427617296126497)), ((nat_lit
  33554432), (nat_lit 18451266511651873570)), ((nat_lit 33554432), (nat_lit 1157443937970037538)),
  ((nat_lit 33554432), (nat_lit 76579963243995698)), ((nat_lit 33554432), (nat_lit
  9024937789625138)), ((nat_lit 50331648), (nat_lit 1173098668578)), ((nat_lit 50331648), (nat_lit
  4722366502807742259744)), ((nat_lit 50331648), (nat_lit 295147925117449871905)), ((nat_lit
  50331648), (nat_lit 18446764011805618978)), ((nat_lit 50331648), (nat_lit 1152941438123782946)),
  ((nat_lit 50331648), (nat_lit 72077463397741106)), ((nat_lit 50331648), (nat_lit
  4522437943370546)), ((nat_lit 67108864), (nat_lit 19938097115954))]
/-- The rows as pairs of natural numbers. -/
def V23 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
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
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C23 : Cols := ⟨[(nat_lit 1532495540865888857030418374469777392702129208687591422), (nat_lit
  1496577676626843260311920588169682895517761427996671), (nat_lit
  1461501637329574989551004300925365284943116107776), (nat_lit
  1427247691378031228376544070968729472280297472), (nat_lit
  1393795246979510027874151036004030270669824), (nat_lit
  1359801537763422720653759672799068161024), (nat_lit 5313015222716262802479367245297351682),
  (nat_lit 1299343104384081987198247370753024)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 4722366501634643591166),
  (nat_lit 295147923944351203327), (nat_lit 18446762838706950400), (nat_lit 1152940265025114368),
  (nat_lit 72076290299072528), (nat_lit 4521264844701968), (nat_lit 0), (nat_lit 18764998447376)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  55121896673550), (nat_lit 0)]⟩
/-! ### The class 24: 6 lines -/

/-- The exponents of the class 24. -/
noncomputable def A24 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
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
/-- The exponents of the class 24 with the total power of the variables off the face, packed. -/
def tE24 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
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
noncomputable def E24 : List (List ℕ) := (keysK tE24).map (digsK 7)
/-- The rows of the class 24, with the losses. -/
def U24 : List (List ℤ) := [[0, 0, 0, -1, 0, 0, 1], [0, 0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 1, 0, 1,
  -1, 1], [0, 0, 1, 1, 1,
  0, -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1,
  1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0,
  1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0,
  0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 24. -/
def S24 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, -1, 0, 0, 1], [[0, 0, 0, 1, 0, 0, 1], [0,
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
theorem ok24 : FacetFamily.Ok 6 (A24.map fun a => (a, 1)) U24 ![32, 32, 37, 30, 46, 46] 59 4 S24 :=
  by decide +kernel
/-- The facet family of the class 24. -/
noncomputable def F24 : FacetFamily 6 := FacetFamily.ofCheck (A24.map fun a => (a, 1)) U24 _ _ 4
  S24 ok24
/-- The packed raises of the exponents. -/
def As24 : List ℕ := [(nat_lit 1157442696688701441), (nat_lit 2310364205876776961), (nat_lit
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
def Es24 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1157442696688701441)), ((nat_lit 0), (nat_lit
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
def Et24 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 1157425104520483073)), ((nat_lit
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
def V24 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
def C24 : Cols := ⟨[(nat_lit 1427247692705959879821556037729397612583321600), (nat_lit
  1393796574908162709616050671942998794698752), (nat_lit
  1361129467682517123921777207403952996352), (nat_lit 1329227994548185941183710637067337727),
  (nat_lit 1298072977903774032988796354561024), (nat_lit 1266413869115916558455098311680),
  (nat_lit 4948131016192464668031187969), (nat_lit 1210107565283851686118400)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 1152921509188075520), (nat_lit 72057598619156480), (nat_lit 4503604207620352),
  (nat_lit 281479558009087), (nat_lit 17596749516816), (nat_lit 1103823438096), (nat_lit 0),
  (nat_lit 4581298448)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 13456511247), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleKey
