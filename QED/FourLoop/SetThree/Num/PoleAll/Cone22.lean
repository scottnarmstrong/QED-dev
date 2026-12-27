/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 55 to 55 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 55: 6 lines -/

/-- The exponents of the class 55. -/
noncomputable def A55 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
  (nat_lit 65809), (nat_lit 65824), (nat_lit
  69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 69888),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit
  131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424), (nat_lit
  1048833), (nat_lit 1048834), (nat_lit 1048848), (nat_lit 1048849), (nat_lit 1048864), (nat_lit
  1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit 1052689), (nat_lit 1052704), (nat_lit
  1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit 1056769), (nat_lit 1056784), (nat_lit
  1057024), (nat_lit 1114113), (nat_lit 1114114), (nat_lit 1114128), (nat_lit 1114129), (nat_lit
  1114144), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit
  1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664), (nat_lit
  1183744), (nat_lit 2097409), (nat_lit 2097424), (nat_lit 2101249), (nat_lit 2101264), (nat_lit
  2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 55 with the total power of the variables off the face, packed. -/
def tE55 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65809)
  (nat_lit 0) .leaf)) (nat_lit 65824) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69633)
  (nat_lit 0) .leaf) (nat_lit 69634) (nat_lit 0) .leaf) (nat_lit 69648) (nat_lit 0) (.node .leaf
  (nat_lit 69649) (nat_lit 0) .leaf))) (nat_lit 69664) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904)
  (nat_lit 0) (.node .leaf (nat_lit 73729) (nat_lit 0) .leaf)) (nat_lit 73744) (nat_lit 0) (.node
  (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) (.node .leaf
  (nat_lit 131344) (nat_lit 0) .leaf)))) (nat_lit 135169) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit
  1048833) (nat_lit 0) (.node .leaf (nat_lit 1048834) (nat_lit 0) .leaf)) (nat_lit 1048848)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1048849) (nat_lit 0) .leaf) (nat_lit 1048864)
  (nat_lit 0) .leaf) (nat_lit 1052673) (nat_lit 0) (.node .leaf (nat_lit 1052674) (nat_lit 0)
  .leaf))) (nat_lit 1052688) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1052689)
  (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) .leaf) (nat_lit 1052928) (nat_lit 0) (.node
  .leaf (nat_lit 1052929) (nat_lit 0) .leaf)) (nat_lit 1052944) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1056769) (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) (.node .leaf (nat_lit
  1057024) (nat_lit 0) .leaf))))) (nat_lit 1114113) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1114114) (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit
  1114129) (nat_lit 0) (.node .leaf (nat_lit 1114144) (nat_lit 0) .leaf)) (nat_lit 1114369)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit 1118208)
  (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0) (.node .leaf (nat_lit 1118224) (nat_lit 0)
  .leaf))) (nat_lit 1118464) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1122304)
  (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) (.node
  .leaf (nat_lit 1183744) (nat_lit 0) .leaf)) (nat_lit 2097409) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2097424) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0) (.node .leaf (nat_lit
  2101264) (nat_lit 0) .leaf)))) (nat_lit 2101504) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit
  2166784) (nat_lit 0) (.node .leaf (nat_lit 16777473) (nat_lit 0) .leaf)) (nat_lit 16777474)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16777488) (nat_lit 0) .leaf) (nat_lit 16777489)
  (nat_lit 0) .leaf) (nat_lit 16777504) (nat_lit 0) (.node .leaf (nat_lit 16781313) (nat_lit 0)
  .leaf))) (nat_lit 16781314) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16781328)
  (nat_lit 0) .leaf) (nat_lit 16781329) (nat_lit 0) .leaf) (nat_lit 16781344) (nat_lit 0) (.node
  .leaf (nat_lit 16781568) (nat_lit 0) .leaf)) (nat_lit 16781569) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16781584) (nat_lit 0) .leaf) (nat_lit 16785409) (nat_lit 0) (.node .leaf (nat_lit
  16785424) (nat_lit 0) .leaf)))))) (nat_lit 16785664) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16842753) (nat_lit 0) .leaf) (nat_lit 16842754) (nat_lit 0)
  .leaf) (nat_lit 16842768) (nat_lit 0) (.node .leaf (nat_lit 16842769) (nat_lit 0) .leaf))
  (nat_lit 16842784) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16843008) (nat_lit 0) .leaf)
  (nat_lit 16843009) (nat_lit 0) .leaf) (nat_lit 16843024) (nat_lit 0) (.node .leaf (nat_lit
  16846848) (nat_lit 0) .leaf))) (nat_lit 16846849) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 16846864) (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit 0) .leaf) (nat_lit 16850944)
  (nat_lit 0) (.node .leaf (nat_lit 16908289) (nat_lit 0) .leaf)) (nat_lit 16908304) (nat_lit 0)
  (.node (.node .leaf (nat_lit 16908544) (nat_lit 0) .leaf) (nat_lit 16912384) (nat_lit 0) (.node
  .leaf (nat_lit 17825793) (nat_lit 0) .leaf)))) (nat_lit 17825794) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 17825808) (nat_lit 0) .leaf) (nat_lit 17825809) (nat_lit 0)
  .leaf) (nat_lit 17825824) (nat_lit 0) (.node .leaf (nat_lit 17826048) (nat_lit 0) .leaf))
  (nat_lit 17826049) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17826064) (nat_lit 0) .leaf)
  (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829889) (nat_lit 0) (.node .leaf (nat_lit
  17829904) (nat_lit 0) .leaf))) (nat_lit 17830144) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 17833984) (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit 17891329)
  (nat_lit 0) (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf)) (nat_lit 17891584) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit 17956864) (nat_lit 0) (.node
  .leaf (nat_lit 18874369) (nat_lit 0) .leaf))))) (nat_lit 18874384) (nat_lit 0) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 18874624) (nat_lit 0) .leaf) (nat_lit 18878464)
  (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit 0) (.node .leaf (nat_lit 33554433) (nat_lit 0)
  .leaf)) (nat_lit 33554434) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33554448) (nat_lit 0)
  .leaf) (nat_lit 33554449) (nat_lit 0) .leaf) (nat_lit 33554464) (nat_lit 0) (.node .leaf
  (nat_lit 33554688) (nat_lit 0) .leaf))) (nat_lit 33554689) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 33554704) (nat_lit 0) .leaf) (nat_lit 33558528) (nat_lit 0) .leaf)
  (nat_lit 33558529) (nat_lit 0) (.node .leaf (nat_lit 33558544) (nat_lit 0) .leaf)) (nat_lit
  33558784) (nat_lit 0) (.node (.node .leaf (nat_lit 33562624) (nat_lit 0) .leaf) (nat_lit
  33619968) (nat_lit 0) (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf)))) (nat_lit 33619984)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 33620224) (nat_lit 0) .leaf)
  (nat_lit 33624064) (nat_lit 0) .leaf) (nat_lit 33685504) (nat_lit 0) (.node .leaf (nat_lit
  34603008) (nat_lit 0) .leaf)) (nat_lit 34603009) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  34603024) (nat_lit 0) .leaf) (nat_lit 34603264) (nat_lit 0) .leaf) (nat_lit 34607104) (nat_lit
  0) (.node .leaf (nat_lit 34668544) (nat_lit 0) .leaf))) (nat_lit 35651584) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 50331648) (nat_lit 0) .leaf) (nat_lit 50331649) (nat_lit 0)
  .leaf) (nat_lit 50331664) (nat_lit 0) (.node .leaf (nat_lit 50331904) (nat_lit 0) .leaf))
  (nat_lit 50335744) (nat_lit 0) (.node (.node .leaf (nat_lit 50397184) (nat_lit 0) .leaf)
  (nat_lit 51380224) (nat_lit 0) (.node .leaf (nat_lit 67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E55 : List (List ℕ) := (keysK tE55).map (digsK 7)
/-- The rows of the class 55, with the losses. -/
def U55 : List (List ℤ) := [[0, 0, -1, 0, 0, 0, 1], [0, 0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 1, 0, 1,
  -1, 1], [0, 0, 1, 1, 1,
  0, -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1, 1, 0, 0, 1, -1, 1], [1,
  1, 1, 0, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0,
  -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0,
  0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0,
  0, 0, 0]]
/-- The completeness of the rows of the class 55. -/
def S55 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 0, 1], [[0, 0, 1, 0, 0, 0, 1], [0,
  0, 1, 0, 0, 3, 1], [0, 0, 1, 0, 3, 0, 1],
  [0, 0, 1, 3, 0, 0, 1], [0, 3, 1, 0, 0, 0, 1], [3, 0, 1, 0, 0, 0, 1]]), ([0, 0, 1, 1, 0, 1, -1,
  1], [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 3, 1, 1], [0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 3, 0, 1],
  [0, 3, 0, 0, 0, 1, 1], [0, 3, 0, 1, 0, 0, 1], [3, 0, 0, 0, 0, 1, 1], [3, 0, 0, 1, 0, 0, 1]]),
  ([0, 0, 1, 1, 1, 0, -1, 1], [[0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 1, 0, 3,
  1], [0, 2, 0, 0, 1, 1, 1], [2, 0, 0, 0, 1, 1, 1]]), ([1, 1, 1, 0, 0, 1, -1, 1], [[0, 0, 0, 1, 0,
  1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 1, 0, 1, 0, 0, 1], [0, 1, 0, 1, 2, 0, 1], [0, 1, 0, 3, 0, 0,
  1], [1, 0, 0, 1, 0, 0, 1], [1, 0, 0, 1, 2, 0, 1], [1, 0, 0, 3, 0, 0, 1]]), ([1, 1, 1, 0, 1, 0,
  -1, 1], [[0, 0, 0, 2, 1, 1, 1], [0, 1, 0, 1, 0, 2, 1], [1, 0, 0, 1, 0, 2, 1]]), ([1, 1, 1, 1, 0,
  1, -2, 1], [[0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 2,
  1, 1], [0, 0, 1, 0, 0, 1, 1], [0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 1, 0, 0, 1], [0, 0, 1, 1, 2, 0,
  1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 2, 1, 1], [0, 1, 1, 0, 0, 0, 1], [0, 1, 1, 0, 2, 0, 1],
  [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 2, 1, 1], [1, 0, 1, 0, 0, 0, 1], [1, 0, 1, 0, 2, 0, 1]]),
  ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 1, 1, 2, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 2,
  1], [0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 1, 0, 0, 2, 1], [1, 0, 0, 0, 1, 2, 1],
  [1, 0, 1, 0, 0, 2, 1]]), ([1, 1, 0, 1, 0, 0, -1, 1], []), ([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 1,
  1, 0, 1, 1], [0, 0, 1, 1, 1, 0, 1], [0, 0, 1, 2, 0, 0, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1,
  1, 0, 1], [0, 1, 0, 2, 0, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 1], [0, 2, 0, 1, 0,
  0, 1], [0, 2, 1, 0, 0, 0, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 0, 2, 0, 0,
  1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 0, 1], [2, 0, 0, 1, 0, 0, 1], [2, 0, 1, 0, 0, 0,
  1]]), ([1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 2, 1, 0, 1], [0, 1, 0, 2, 0,
  1, 1], [0, 1, 0, 2, 1, 0, 1], [0, 1, 1, 1, 0, 0, 1], [0, 1, 1, 2, 0, 0, 1], [0, 2, 0, 2, 0, 0,
  1], [1, 0, 0, 2, 0, 1, 1], [1, 0, 0, 2, 1, 0, 1], [1, 0, 1, 1, 0, 0, 1], [1, 0, 1, 2, 0, 0, 1],
  [2, 0, 0, 2, 0, 0, 1]]), ([0, 0, 1, 1, 1, 1, -2, 1], [[0, 2, 0, 1, 0, 1, 1], [0, 2, 0, 1, 1, 0,
  1], [0, 2, 1, 0, 0, 1, 1], [0, 2, 1, 0, 1, 0, 1], [0, 2, 1, 1, 0, 0, 1], [2, 0, 0, 1, 0, 1, 1],
  [2, 0, 0, 1, 1, 0, 1], [2, 0, 1, 0, 0, 1, 1], [2, 0, 1, 0, 1, 0, 1], [2, 0, 1, 1, 0, 0, 1]]),
  ([0, 0, 0, 0, 1, 1, -1, 1], [])]
theorem ok55 : FacetFamily.Ok 6 (A55.map fun a => (a, 1)) U55 ![32, 32, 27, 42, 47, 47] 60 4 S55 :=
  by decide +kernel
/-- The facet family of the class 55. -/
noncomputable def F55 : FacetFamily 6 := FacetFamily.ofCheck (A55.map fun a => (a, 1)) U55 _ _ 4
  S55 ok55
/-- The packed raises of the exponents. -/
def As55 : List ℕ := [(nat_lit 4740885285641752940544), (nat_lit 9463251787276396531712), (nat_lit
  313666707951460552704), (nat_lit 5036033209586104143872), (nat_lit 608814631895811756032),
  (nat_lit 4723591463068071104513), (nat_lit 9445957964702714695681), (nat_lit
  296372885377778716673), (nat_lit 5018739387012422307841), (nat_lit 591520809322129920001),
  (nat_lit 19671724272134463744), (nat_lit 4742038225906778054912), (nat_lit
  314819648216485667072), (nat_lit 4724744403333096218881), (nat_lit 297525825642803831041),
  (nat_lit 20824664537159578112), (nat_lit 4740957361932052013072), (nat_lit
  313738784241759625232), (nat_lit 4723663539358370177041), (nat_lit 296444961668077789201),
  (nat_lit 19743800562433536272), (nat_lit 4740817730616298569984), (nat_lit
  9463184232250942161152), (nat_lit 313599152926006182144), (nat_lit 5035965654560649773312),
  (nat_lit 608747076870357385472), (nat_lit 4723523908042616733953), (nat_lit
  9445890409677260325121), (nat_lit 296305330352324346113), (nat_lit 5018671831986967937281),
  (nat_lit 591453254296675549441), (nat_lit 19604169246680093184), (nat_lit
  4741970670881323684352), (nat_lit 314752093191031296512), (nat_lit 4724676848307641848321),
  (nat_lit 297458270617349460481), (nat_lit 20757109511705207552), (nat_lit
  4722443044067890692113), (nat_lit 9444809545702534283281), (nat_lit 295224466377598304273),
  (nat_lit 5017590968012241895441), (nat_lit 590372390321949507601), (nat_lit
  4740889806906597642512), (nat_lit 313671229216305254672), (nat_lit 1229482698272215313),
  (nat_lit 4723595984332915806481), (nat_lit 296377406642623418641), (nat_lit
  19676245536979165712), (nat_lit 2382422963297329681), (nat_lit 4722515120358189764641), (nat_lit
  295296542667897376801), (nat_lit 1301558988571287841), (nat_lit 4740822251881143271952),
  (nat_lit 313603674190850884112), (nat_lit 4723528429307461435921), (nat_lit
  296309851617169048081), (nat_lit 19608690511524795152), (nat_lit 4722447565332735394081),
  (nat_lit 295228987642443006241), (nat_lit 1234003963116917281)]
/-- The packed raises of all exponents. -/
def Es55 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 4740885285641752940544)), ((nat_lit 0), (nat_lit
  9463251787276396531712)), ((nat_lit 0), (nat_lit 313666707951460552704)), ((nat_lit 0), (nat_lit
  5036033209586104143872)), ((nat_lit 0), (nat_lit 608814631895811756032)), ((nat_lit 0), (nat_lit
  4723591463068071104513)), ((nat_lit 0), (nat_lit 9445957964702714695681)), ((nat_lit 0),
  (nat_lit 296372885377778716673)), ((nat_lit 0), (nat_lit 5018739387012422307841)), ((nat_lit 0),
  (nat_lit 591520809322129920001)), ((nat_lit 0), (nat_lit 19671724272134463744)), ((nat_lit 0),
  (nat_lit 4742038225906778054912)), ((nat_lit 0), (nat_lit 314819648216485667072)), ((nat_lit 0),
  (nat_lit 4724744403333096218881)), ((nat_lit 0), (nat_lit 297525825642803831041)), ((nat_lit 0),
  (nat_lit 20824664537159578112)), ((nat_lit 0), (nat_lit 4740957361932052013072)), ((nat_lit 0),
  (nat_lit 313738784241759625232)), ((nat_lit 0), (nat_lit 4723663539358370177041)), ((nat_lit 0),
  (nat_lit 296444961668077789201)), ((nat_lit 0), (nat_lit 19743800562433536272)), ((nat_lit 0),
  (nat_lit 4740817730616298569984)), ((nat_lit 0), (nat_lit 9463184232250942161152)), ((nat_lit
  0), (nat_lit 313599152926006182144)), ((nat_lit 0), (nat_lit 5035965654560649773312)), ((nat_lit
  0), (nat_lit 608747076870357385472)), ((nat_lit 0), (nat_lit 4723523908042616733953)), ((nat_lit
  0), (nat_lit 9445890409677260325121)), ((nat_lit 0), (nat_lit 296305330352324346113)), ((nat_lit
  0), (nat_lit 5018671831986967937281)), ((nat_lit 0), (nat_lit 591453254296675549441)), ((nat_lit
  0), (nat_lit 19604169246680093184)), ((nat_lit 0), (nat_lit 4741970670881323684352)), ((nat_lit
  0), (nat_lit 314752093191031296512)), ((nat_lit 0), (nat_lit 4724676848307641848321)), ((nat_lit
  0), (nat_lit 297458270617349460481)), ((nat_lit 0), (nat_lit 20757109511705207552)), ((nat_lit
  0), (nat_lit 4722443044067890692113)), ((nat_lit 0), (nat_lit 9444809545702534283281)),
  ((nat_lit 0), (nat_lit 295224466377598304273)), ((nat_lit 0), (nat_lit 5017590968012241895441)),
  ((nat_lit 0), (nat_lit 590372390321949507601)), ((nat_lit 0), (nat_lit 4740889806906597642512)),
  ((nat_lit 0), (nat_lit 313671229216305254672)), ((nat_lit 0), (nat_lit 1229482698272215313)),
  ((nat_lit 0), (nat_lit 4723595984332915806481)), ((nat_lit 0), (nat_lit 296377406642623418641)),
  ((nat_lit 0), (nat_lit 19676245536979165712)), ((nat_lit 0), (nat_lit 2382422963297329681)),
  ((nat_lit 0), (nat_lit 4722515120358189764641)), ((nat_lit 0), (nat_lit 295296542667897376801)),
  ((nat_lit 0), (nat_lit 1301558988571287841)), ((nat_lit 0), (nat_lit 4740822251881143271952)),
  ((nat_lit 0), (nat_lit 313603674190850884112)), ((nat_lit 0), (nat_lit 4723528429307461435921)),
  ((nat_lit 0), (nat_lit 296309851617169048081)), ((nat_lit 0), (nat_lit 19608690511524795152)),
  ((nat_lit 0), (nat_lit 4722447565332735394081)), ((nat_lit 0), (nat_lit 295228987642443006241)),
  ((nat_lit 0), (nat_lit 1234003963116917281)), ((nat_lit 16777216), (nat_lit
  4740813228116452315392)), ((nat_lit 16777216), (nat_lit 9463179729751095906560)), ((nat_lit
  16777216), (nat_lit 313594650426159927552)), ((nat_lit 16777216), (nat_lit
  5035961152060803518720)), ((nat_lit 16777216), (nat_lit 608742574370511130880)), ((nat_lit
  16777216), (nat_lit 4723519405542770479361)), ((nat_lit 16777216), (nat_lit
  9445885907177414070529)), ((nat_lit 16777216), (nat_lit 296300827852478091521)), ((nat_lit
  16777216), (nat_lit 5018667329487121682689)), ((nat_lit 16777216), (nat_lit
  591448751796829294849)), ((nat_lit 16777216), (nat_lit 19599666746833838592)), ((nat_lit
  16777216), (nat_lit 4741966168381477429760)), ((nat_lit 16777216), (nat_lit
  314747590691185041920)), ((nat_lit 16777216), (nat_lit 4724672345807795593729)), ((nat_lit
  16777216), (nat_lit 297453768117503205889)), ((nat_lit 16777216), (nat_lit
  20752607011858952960)), ((nat_lit 16777216), (nat_lit 4722438541568044437521)), ((nat_lit
  16777216), (nat_lit 9444805043202688028689)), ((nat_lit 16777216), (nat_lit
  295219963877752049681)), ((nat_lit 16777216), (nat_lit 5017586465512395640849)), ((nat_lit
  16777216), (nat_lit 590367887822103253009)), ((nat_lit 16777216), (nat_lit
  18518802772107796752)), ((nat_lit 16777216), (nat_lit 4740885304406751387920)), ((nat_lit
  16777216), (nat_lit 313666726716459000080)), ((nat_lit 16777216), (nat_lit
  1224980198425960721)), ((nat_lit 16777216), (nat_lit 4723591481833069551889)), ((nat_lit
  16777216), (nat_lit 296372904142777164049)), ((nat_lit 16777216), (nat_lit
  19671743037132911120)), ((nat_lit 16777216), (nat_lit 2377920463451075089)), ((nat_lit
  16777216), (nat_lit 4722510617858343510049)), ((nat_lit 16777216), (nat_lit
  295292040168051122209)), ((nat_lit 16777216), (nat_lit 18590879062406869280)), ((nat_lit
  16777216), (nat_lit 1297056488725033249)), ((nat_lit 16777216), (nat_lit
  4722370986542590066961)), ((nat_lit 16777216), (nat_lit 9444737488177233658129)), ((nat_lit
  16777216), (nat_lit 295152408852297679121)), ((nat_lit 16777216), (nat_lit
  5017518910486941270289)), ((nat_lit 16777216), (nat_lit 590300332796648882449)), ((nat_lit
  16777216), (nat_lit 18451247746653426192)), ((nat_lit 16777216), (nat_lit
  4740817749381297017360)), ((nat_lit 16777216), (nat_lit 313599171691004629520)), ((nat_lit
  16777216), (nat_lit 1157425172971590161)), ((nat_lit 16777216), (nat_lit
  4723523926807615181329)), ((nat_lit 16777216), (nat_lit 296305349117322793489)), ((nat_lit
  16777216), (nat_lit 19604188011678540560)), ((nat_lit 16777216), (nat_lit 2310365437996704529)),
  ((nat_lit 16777216), (nat_lit 76561198245548321)), ((nat_lit 16777216), (nat_lit
  4722443062832889139489)), ((nat_lit 16777216), (nat_lit 295224485142596751649)), ((nat_lit
  16777216), (nat_lit 18523324036952498720)), ((nat_lit 16777216), (nat_lit 1229501463270662689)),
  ((nat_lit 16777216), (nat_lit 148637488544620849)), ((nat_lit 16777216), (nat_lit
  4722375507807434768929)), ((nat_lit 16777216), (nat_lit 295156930117142381089)), ((nat_lit
  16777216), (nat_lit 18455769011498128160)), ((nat_lit 16777216), (nat_lit 1161946437816292129)),
  ((nat_lit 16777216), (nat_lit 81082463090250289)), ((nat_lit 33554432), (nat_lit
  4722366484042743812369)), ((nat_lit 33554432), (nat_lit 9444732985677387403537)), ((nat_lit
  33554432), (nat_lit 295147906352451424529)), ((nat_lit 33554432), (nat_lit
  5017514407987095015697)), ((nat_lit 33554432), (nat_lit 590295830296802627857)), ((nat_lit
  33554432), (nat_lit 18446745246807171600)), ((nat_lit 33554432), (nat_lit
  4740813246881450762768)), ((nat_lit 33554432), (nat_lit 313594669191158374928)), ((nat_lit
  33554432), (nat_lit 1152922673125335569)), ((nat_lit 33554432), (nat_lit
  4723519424307768926737)), ((nat_lit 33554432), (nat_lit 296300846617476538897)), ((nat_lit
  33554432), (nat_lit 19599685511832285968)), ((nat_lit 33554432), (nat_lit 2305862938150449937)),
  ((nat_lit 33554432), (nat_lit 72058698399293729)), ((nat_lit 33554432), (nat_lit
  4722438560333042884897)), ((nat_lit 33554432), (nat_lit 295219982642750497057)), ((nat_lit
  33554432), (nat_lit 18518821537106244128)), ((nat_lit 33554432), (nat_lit 1224998963424408097)),
  ((nat_lit 33554432), (nat_lit 144134988698366257)), ((nat_lit 33554432), (nat_lit
  4503672944923169)), ((nat_lit 33554432), (nat_lit 4722371005307588514337)), ((nat_lit 33554432),
  (nat_lit 295152427617296126497)), ((nat_lit 33554432), (nat_lit 18451266511651873568)),
  ((nat_lit 33554432), (nat_lit 1157443937970037537)), ((nat_lit 33554432), (nat_lit
  76579963243995697)), ((nat_lit 33554432), (nat_lit 9024937789625137)), ((nat_lit 50331648),
  (nat_lit 1173098668577)), ((nat_lit 50331648), (nat_lit 4722366502807742259745)), ((nat_lit
  50331648), (nat_lit 295147925117449871905)), ((nat_lit 50331648), (nat_lit
  18446764011805618976)), ((nat_lit 50331648), (nat_lit 1152941438123782945)), ((nat_lit
  50331648), (nat_lit 72077463397741105)), ((nat_lit 50331648), (nat_lit 4522437943370545)),
  ((nat_lit 67108864), (nat_lit 19938097115953))]
/-- The packed raises of the exponents of numerators. -/
def Et55 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 4740813228116452315392)), ((nat_lit
  16777216), (nat_lit
  9463179729751095906560)), ((nat_lit 16777216), (nat_lit 313594650426159927552)), ((nat_lit
  16777216), (nat_lit 5035961152060803518720)), ((nat_lit 16777216), (nat_lit
  608742574370511130880)), ((nat_lit 16777216), (nat_lit 4723519405542770479361)), ((nat_lit
  16777216), (nat_lit 9445885907177414070529)), ((nat_lit 16777216), (nat_lit
  296300827852478091521)), ((nat_lit 16777216), (nat_lit 5018667329487121682689)), ((nat_lit
  16777216), (nat_lit 591448751796829294849)), ((nat_lit 16777216), (nat_lit
  19599666746833838592)), ((nat_lit 16777216), (nat_lit 4741966168381477429760)), ((nat_lit
  16777216), (nat_lit 314747590691185041920)), ((nat_lit 16777216), (nat_lit
  4724672345807795593729)), ((nat_lit 16777216), (nat_lit 297453768117503205889)), ((nat_lit
  16777216), (nat_lit 20752607011858952960)), ((nat_lit 16777216), (nat_lit
  4722438541568044437521)), ((nat_lit 16777216), (nat_lit 9444805043202688028689)), ((nat_lit
  16777216), (nat_lit 295219963877752049681)), ((nat_lit 16777216), (nat_lit
  5017586465512395640849)), ((nat_lit 16777216), (nat_lit 590367887822103253009)), ((nat_lit
  16777216), (nat_lit 18518802772107796752)), ((nat_lit 16777216), (nat_lit
  4740885304406751387920)), ((nat_lit 16777216), (nat_lit 313666726716459000080)), ((nat_lit
  16777216), (nat_lit 1224980198425960721)), ((nat_lit 16777216), (nat_lit
  4723591481833069551889)), ((nat_lit 16777216), (nat_lit 296372904142777164049)), ((nat_lit
  16777216), (nat_lit 19671743037132911120)), ((nat_lit 16777216), (nat_lit 2377920463451075089)),
  ((nat_lit 16777216), (nat_lit 4722510617858343510049)), ((nat_lit 16777216), (nat_lit
  295292040168051122209)), ((nat_lit 16777216), (nat_lit 18590879062406869280)), ((nat_lit
  16777216), (nat_lit 1297056488725033249)), ((nat_lit 16777216), (nat_lit
  4722370986542590066961)), ((nat_lit 16777216), (nat_lit 9444737488177233658129)), ((nat_lit
  16777216), (nat_lit 295152408852297679121)), ((nat_lit 16777216), (nat_lit
  5017518910486941270289)), ((nat_lit 16777216), (nat_lit 590300332796648882449)), ((nat_lit
  16777216), (nat_lit 18451247746653426192)), ((nat_lit 16777216), (nat_lit
  4740817749381297017360)), ((nat_lit 16777216), (nat_lit 313599171691004629520)), ((nat_lit
  16777216), (nat_lit 1157425172971590161)), ((nat_lit 16777216), (nat_lit
  4723523926807615181329)), ((nat_lit 16777216), (nat_lit 296305349117322793489)), ((nat_lit
  16777216), (nat_lit 19604188011678540560)), ((nat_lit 16777216), (nat_lit 2310365437996704529)),
  ((nat_lit 16777216), (nat_lit 76561198245548321)), ((nat_lit 16777216), (nat_lit
  4722443062832889139489)), ((nat_lit 16777216), (nat_lit 295224485142596751649)), ((nat_lit
  16777216), (nat_lit 18523324036952498720)), ((nat_lit 16777216), (nat_lit 1229501463270662689)),
  ((nat_lit 16777216), (nat_lit 148637488544620849)), ((nat_lit 16777216), (nat_lit
  4722375507807434768929)), ((nat_lit 16777216), (nat_lit 295156930117142381089)), ((nat_lit
  16777216), (nat_lit 18455769011498128160)), ((nat_lit 16777216), (nat_lit 1161946437816292129)),
  ((nat_lit 16777216), (nat_lit 81082463090250289)), ((nat_lit 33554432), (nat_lit
  4722366484042743812369)), ((nat_lit 33554432), (nat_lit 9444732985677387403537)), ((nat_lit
  33554432), (nat_lit 295147906352451424529)), ((nat_lit 33554432), (nat_lit
  5017514407987095015697)), ((nat_lit 33554432), (nat_lit 590295830296802627857)), ((nat_lit
  33554432), (nat_lit 18446745246807171600)), ((nat_lit 33554432), (nat_lit
  4740813246881450762768)), ((nat_lit 33554432), (nat_lit 313594669191158374928)), ((nat_lit
  33554432), (nat_lit 1152922673125335569)), ((nat_lit 33554432), (nat_lit
  4723519424307768926737)), ((nat_lit 33554432), (nat_lit 296300846617476538897)), ((nat_lit
  33554432), (nat_lit 19599685511832285968)), ((nat_lit 33554432), (nat_lit 2305862938150449937)),
  ((nat_lit 33554432), (nat_lit 72058698399293729)), ((nat_lit 33554432), (nat_lit
  4722438560333042884897)), ((nat_lit 33554432), (nat_lit 295219982642750497057)), ((nat_lit
  33554432), (nat_lit 18518821537106244128)), ((nat_lit 33554432), (nat_lit 1224998963424408097)),
  ((nat_lit 33554432), (nat_lit 144134988698366257)), ((nat_lit 33554432), (nat_lit
  4503672944923169)), ((nat_lit 33554432), (nat_lit 4722371005307588514337)), ((nat_lit 33554432),
  (nat_lit 295152427617296126497)), ((nat_lit 33554432), (nat_lit 18451266511651873568)),
  ((nat_lit 33554432), (nat_lit 1157443937970037537)), ((nat_lit 33554432), (nat_lit
  76579963243995697)), ((nat_lit 33554432), (nat_lit 9024937789625137)), ((nat_lit 50331648),
  (nat_lit 1173098668577)), ((nat_lit 50331648), (nat_lit 4722366502807742259745)), ((nat_lit
  50331648), (nat_lit 295147925117449871905)), ((nat_lit 50331648), (nat_lit
  18446764011805618976)), ((nat_lit 50331648), (nat_lit 1152941438123782945)), ((nat_lit
  50331648), (nat_lit 72077463397741105)), ((nat_lit 50331648), (nat_lit 4522437943370545)),
  ((nat_lit 67108864), (nat_lit 19938097115953))]
/-- The rows as pairs of natural numbers. -/
def V55 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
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
def C55 : Cols := ⟨[(nat_lit 1532495540865888857030418374469777392702129208687591424), (nat_lit
  1496577676626843260311920588169682895517761427996672), (nat_lit
  1461501637329574989551004300925365284943116107775), (nat_lit
  1427247691378031228376544070968729472280297472), (nat_lit
  1393795246979510027874151036004030270669824), (nat_lit
  1359801537763422720653759672799068161024), (nat_lit 5313015222716262802479367245297351681),
  (nat_lit 1299343104384081987198247370753024)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 4722366501634643591168),
  (nat_lit 295147923944351203328), (nat_lit 18446762838706950399), (nat_lit 1152940265025114368),
  (nat_lit 72076290299072528), (nat_lit 4521264844701968), (nat_lit 0), (nat_lit 18764998447376)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  55121896673551), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
