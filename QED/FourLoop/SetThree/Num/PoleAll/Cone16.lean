/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 43 to 44 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 43: 6 lines -/

/-- The exponents of the class 43. -/
noncomputable def A43 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
  (nat_lit 65809), (nat_lit 65824), (nat_lit
  66049), (nat_lit 66064), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649),
  (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 70144), (nat_lit
  73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 1048833), (nat_lit 1048834), (nat_lit
  1048848), (nat_lit 1048849), (nat_lit 1048864), (nat_lit 1049089), (nat_lit 1049104), (nat_lit
  1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit 1052689), (nat_lit 1052704), (nat_lit
  1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit 1053184), (nat_lit 1056769), (nat_lit
  1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114114), (nat_lit 1114128), (nat_lit
  1114129), (nat_lit 1114144), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit
  1122304)].map (digsK 6)
/-- The exponents of the class 43 with the total power of the variables off the face, packed. -/
def tE43 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65809)
  (nat_lit 0) .leaf)) (nat_lit 65824) (nat_lit 0) (.node (.node .leaf (nat_lit 66049) (nat_lit 0)
  .leaf) (nat_lit 66064) (nat_lit 0) (.node .leaf (nat_lit 69633) (nat_lit 0) .leaf))) (nat_lit
  69634) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit 69649)
  (nat_lit 0) (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf)) (nat_lit 69888) (nat_lit 0) (.node
  (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) (.node .leaf
  (nat_lit 70144) (nat_lit 0) .leaf)))) (nat_lit 73729) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) (.node .leaf (nat_lit
  1048833) (nat_lit 0) .leaf)) (nat_lit 1048834) (nat_lit 0) (.node (.node .leaf (nat_lit 1048848)
  (nat_lit 0) .leaf) (nat_lit 1048849) (nat_lit 0) (.node .leaf (nat_lit 1048864) (nat_lit 0)
  .leaf))) (nat_lit 1049089) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1049104) (nat_lit 0)
  .leaf) (nat_lit 1052673) (nat_lit 0) (.node .leaf (nat_lit 1052674) (nat_lit 0) .leaf)) (nat_lit
  1052688) (nat_lit 0) (.node (.node .leaf (nat_lit 1052689) (nat_lit 0) .leaf) (nat_lit 1052704)
  (nat_lit 0) (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf))))) (nat_lit 1052929) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit
  1053184) (nat_lit 0) .leaf) (nat_lit 1056769) (nat_lit 0) (.node .leaf (nat_lit 1056784)
  (nat_lit 0) .leaf)) (nat_lit 1057024) (nat_lit 0) (.node (.node .leaf (nat_lit 1114113) (nat_lit
  0) .leaf) (nat_lit 1114114) (nat_lit 0) (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf)))
  (nat_lit 1114129) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114144) (nat_lit 0) .leaf)
  (nat_lit 1118208) (nat_lit 0) (.node .leaf (nat_lit 1118209) (nat_lit 0) .leaf)) (nat_lit
  1118224) (nat_lit 0) (.node (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 16777473)
  (nat_lit 0) (.node .leaf (nat_lit 16777474) (nat_lit 0) .leaf)))) (nat_lit 16777488) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 16777489) (nat_lit 0) .leaf) (nat_lit 16777504)
  (nat_lit 0) (.node .leaf (nat_lit 16777729) (nat_lit 0) .leaf)) (nat_lit 16777744) (nat_lit 0)
  (.node (.node .leaf (nat_lit 16781313) (nat_lit 0) .leaf) (nat_lit 16781314) (nat_lit 0) (.node
  .leaf (nat_lit 16781328) (nat_lit 0) .leaf))) (nat_lit 16781329) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 16781344) (nat_lit 0) .leaf) (nat_lit 16781568) (nat_lit 0) (.node .leaf
  (nat_lit 16781569) (nat_lit 0) .leaf)) (nat_lit 16781584) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16781824) (nat_lit 0) .leaf) (nat_lit 16785409) (nat_lit 0) (.node .leaf (nat_lit
  16785424) (nat_lit 0) .leaf)))))) (nat_lit 16785664) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16842753) (nat_lit 0) .leaf) (nat_lit 16842754) (nat_lit 0)
  .leaf) (nat_lit 16842768) (nat_lit 0) (.node .leaf (nat_lit 16842769) (nat_lit 0) .leaf))
  (nat_lit 16842784) (nat_lit 0) (.node (.node .leaf (nat_lit 16843008) (nat_lit 0) .leaf)
  (nat_lit 16843009) (nat_lit 0) (.node .leaf (nat_lit 16843024) (nat_lit 0) .leaf))) (nat_lit
  16843264) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit
  16846849) (nat_lit 0) (.node .leaf (nat_lit 16846864) (nat_lit 0) .leaf)) (nat_lit 16847104)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16850944) (nat_lit 0) .leaf) (nat_lit 17825793)
  (nat_lit 0) (.node .leaf (nat_lit 17825794) (nat_lit 0) .leaf)))) (nat_lit 17825808) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 17825809) (nat_lit 0) .leaf) (nat_lit 17825824)
  (nat_lit 0) (.node .leaf (nat_lit 17826048) (nat_lit 0) .leaf)) (nat_lit 17826049) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17826064) (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit 0) (.node
  .leaf (nat_lit 17829888) (nat_lit 0) .leaf))) (nat_lit 17829889) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit 17830144) (nat_lit 0) (.node .leaf
  (nat_lit 17833984) (nat_lit 0) .leaf)) (nat_lit 17891328) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17891329) (nat_lit 0) .leaf) (nat_lit 17891344) (nat_lit 0) (.node .leaf (nat_lit
  17895424) (nat_lit 0) .leaf))))) (nat_lit 33554433) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 33554434) (nat_lit 0) .leaf) (nat_lit 33554448) (nat_lit 0) .leaf)
  (nat_lit 33554449) (nat_lit 0) (.node .leaf (nat_lit 33554464) (nat_lit 0) .leaf)) (nat_lit
  33554688) (nat_lit 0) (.node (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf) (nat_lit
  33554704) (nat_lit 0) (.node .leaf (nat_lit 33554944) (nat_lit 0) .leaf))) (nat_lit 33558528)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33558529) (nat_lit 0) .leaf) (nat_lit 33558544)
  (nat_lit 0) (.node .leaf (nat_lit 33558784) (nat_lit 0) .leaf)) (nat_lit 33562624) (nat_lit 0)
  (.node (.node .leaf (nat_lit 33619968) (nat_lit 0) .leaf) (nat_lit 33619969) (nat_lit 0) (.node
  .leaf (nat_lit 33619984) (nat_lit 0) .leaf)))) (nat_lit 33620224) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 33624064) (nat_lit 0) .leaf) (nat_lit 34603008) (nat_lit 0) (.node
  .leaf (nat_lit 34603009) (nat_lit 0) .leaf)) (nat_lit 34603024) (nat_lit 0) (.node (.node .leaf
  (nat_lit 34603264) (nat_lit 0) .leaf) (nat_lit 34607104) (nat_lit 0) (.node .leaf (nat_lit
  34668544) (nat_lit 0) .leaf))) (nat_lit 50331648) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit 50331664) (nat_lit 0) (.node .leaf (nat_lit
  50331904) (nat_lit 0) .leaf)) (nat_lit 50335744) (nat_lit 0) (.node (.node .leaf (nat_lit
  50397184) (nat_lit 0) .leaf) (nat_lit 51380224) (nat_lit 0) (.node .leaf (nat_lit 67108864)
  (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E43 : List (List ℕ) := (keysK tE43).map (digsK 7)
/-- The rows of the class 43, with the losses. -/
def U43 : List (List ℤ) := [[0, 0, -1, 0, -2, -2, 4], [0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 0, -1,
  1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1, 1,
  1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 43. -/
def S43 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 1, 0, 1], [0,
  0, 0, 0, 1, 3, 1], [0, 0, 0, 3, 1, 0, 1],
  [0, 0, 3, 0, 1, 0, 1], [0, 3, 0, 0, 1, 0, 1], [3, 0, 0, 0, 1, 0, 1]]), ([0, 0, 0, 0, 1, 1, -1,
  1], [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 0, 3, 0, 0, 1, 1], [0, 3, 0, 0, 0, 1, 1],
  [3, 0, 0, 0, 0, 1, 1]]), ([0, 0, 0, 0, 0, -1, 1], [[0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 2, 1, 1, 1],
  [0, 0, 2, 0, 1, 1, 1], [0, 2, 0, 0, 1, 1, 1], [2, 0, 0, 0, 1, 1, 1]]), ([0, 0, -1, 0, -2, -2,
  4], [[0, 0, 2, 0, 0, 1, 1], [0, 0, 2, 0, 1, 0, 1], [0, 0, 2, 1, 0, 1, 1], [0, 0, 2, 1, 1, 0, 1],
  [0, 1, 2, 0, 0, 1, 1], [0, 1, 2, 0, 1, 0, 1], [1, 0, 2, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 1]]),
  ([1, 1, 0, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 1, 1, 1,
  1], [0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 1, 0, 1], [0, 1, 0, 0, 1, 1, 1], [1, 0, 0, 0, 0, 1, 1],
  [1, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 1, 1, 1]]), ([1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 1, 1, 0, 1,
  1], [0, 0, 1, 1, 1, 0, 1], [0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 2, 1, 0, 1], [0, 1, 0, 2, 0, 1, 1],
  [0, 1, 0, 2, 1, 0, 1], [1, 0, 0, 2, 0, 1, 1], [1, 0, 0, 2, 1, 0, 1]]), ([1, 1, 1, 1, 1, 1, -3,
  1], [[0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 1],
  [0, 2, 0, 0, 0, 1, 1], [0, 2, 0, 0, 1, 0, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 1], [1,
  0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 0, 1], [2, 0, 0, 0, 0, 1, 1], [2, 0, 0, 0, 1, 0, 1]]), ([0,
  0, 1, 1, 1, 1, -2, 1], [[0, 2, 0, 1, 0, 1, 1], [0, 2, 0, 1, 1, 0, 1], [0, 2, 1, 0, 0, 1, 1], [0,
  2, 1, 0, 1, 0, 1], [2, 0, 0, 1, 0, 1, 1], [2, 0, 0, 1, 1, 0, 1], [2, 0, 1, 0, 0, 1, 1], [2, 0,
  1, 0, 1, 0, 1]])]
theorem ok43 : FacetFamily.Ok 6 (A43.map fun a => (a, 1)) U43 ![27, 27, 30, 35, 28, 28] 47 4 S43 :=
  by decide +kernel
/-- The facet family of the class 43. -/
noncomputable def F43 : FacetFamily 6 := FacetFamily.ofCheck (A43.map fun a => (a, 1)) U43 _ _ 4
  S43 ok43
/-- The packed raises of the exponents. -/
def As43 : List ℕ := [(nat_lit 4786174132486401), (nat_lit 5067649395458305), (nat_lit
  4522291341820161), (nat_lit
  4803766604792065), (nat_lit 4539883814125825), (nat_lit 4787273929392384), (nat_lit
  4523391138726144), (nat_lit 4785143324606722), (nat_lit 5066618587578626), (nat_lit
  4521260533940482), (nat_lit 4802735796912386), (nat_lit 4538853006246146), (nat_lit
  4504767858540801), (nat_lit 4786243121512705), (nat_lit 4522360330846465), (nat_lit
  4505867655446784), (nat_lit 4785212313633026), (nat_lit 4521329522966786), (nat_lit
  4504836847567105), (nat_lit 72340168543043601), (nat_lit 72621643806015505), (nat_lit
  72076285752377361), (nat_lit 72357761015349265), (nat_lit 72093878224683025), (nat_lit
  72341268339949584), (nat_lit 72077385549283344), (nat_lit 72339137735163922), (nat_lit
  72620612998135826), (nat_lit 72075254944497682), (nat_lit 72356730207469586), (nat_lit
  72092847416803346), (nat_lit 72058762269098001), (nat_lit 72340237532069905), (nat_lit
  72076354741403665), (nat_lit 72059862066003984), (nat_lit 72339206724190226), (nat_lit
  72075323933523986), (nat_lit 72058831258124305), (nat_lit 76842668658790400), (nat_lit
  77124143921762304), (nat_lit 76578785868124160), (nat_lit 76860261131096064), (nat_lit
  76596378340429824), (nat_lit 76561262384844800), (nat_lit 76842737647816704), (nat_lit
  76578854857150464), (nat_lit 76561331373871104)]
/-- The packed raises of all exponents. -/
def Es43 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 4786174132486401)), ((nat_lit 0), (nat_lit
  5067649395458305)), ((nat_lit
  0), (nat_lit 4522291341820161)), ((nat_lit 0), (nat_lit 4803766604792065)), ((nat_lit 0),
  (nat_lit 4539883814125825)), ((nat_lit 0), (nat_lit 4787273929392384)), ((nat_lit 0), (nat_lit
  4523391138726144)), ((nat_lit 0), (nat_lit 4785143324606722)), ((nat_lit 0), (nat_lit
  5066618587578626)), ((nat_lit 0), (nat_lit 4521260533940482)), ((nat_lit 0), (nat_lit
  4802735796912386)), ((nat_lit 0), (nat_lit 4538853006246146)), ((nat_lit 0), (nat_lit
  4504767858540801)), ((nat_lit 0), (nat_lit 4786243121512705)), ((nat_lit 0), (nat_lit
  4522360330846465)), ((nat_lit 0), (nat_lit 4505867655446784)), ((nat_lit 0), (nat_lit
  4785212313633026)), ((nat_lit 0), (nat_lit 4521329522966786)), ((nat_lit 0), (nat_lit
  4504836847567105)), ((nat_lit 0), (nat_lit 72340168543043601)), ((nat_lit 0), (nat_lit
  72621643806015505)), ((nat_lit 0), (nat_lit 72076285752377361)), ((nat_lit 0), (nat_lit
  72357761015349265)), ((nat_lit 0), (nat_lit 72093878224683025)), ((nat_lit 0), (nat_lit
  72341268339949584)), ((nat_lit 0), (nat_lit 72077385549283344)), ((nat_lit 0), (nat_lit
  72339137735163922)), ((nat_lit 0), (nat_lit 72620612998135826)), ((nat_lit 0), (nat_lit
  72075254944497682)), ((nat_lit 0), (nat_lit 72356730207469586)), ((nat_lit 0), (nat_lit
  72092847416803346)), ((nat_lit 0), (nat_lit 72058762269098001)), ((nat_lit 0), (nat_lit
  72340237532069905)), ((nat_lit 0), (nat_lit 72076354741403665)), ((nat_lit 0), (nat_lit
  72059862066003984)), ((nat_lit 0), (nat_lit 72339206724190226)), ((nat_lit 0), (nat_lit
  72075323933523986)), ((nat_lit 0), (nat_lit 72058831258124305)), ((nat_lit 0), (nat_lit
  76842668658790400)), ((nat_lit 0), (nat_lit 77124143921762304)), ((nat_lit 0), (nat_lit
  76578785868124160)), ((nat_lit 0), (nat_lit 76860261131096064)), ((nat_lit 0), (nat_lit
  76596378340429824)), ((nat_lit 0), (nat_lit 76561262384844800)), ((nat_lit 0), (nat_lit
  76842737647816704)), ((nat_lit 0), (nat_lit 76578854857150464)), ((nat_lit 0), (nat_lit
  76561331373871104)), ((nat_lit 16777216), (nat_lit 282574506164499)), ((nat_lit 16777216),
  (nat_lit 564049769136403)), ((nat_lit 16777216), (nat_lit 18691715498259)), ((nat_lit 16777216),
  (nat_lit 300166978470163)), ((nat_lit 16777216), (nat_lit 36284187803923)), ((nat_lit 16777216),
  (nat_lit 283674303070482)), ((nat_lit 16777216), (nat_lit 19791512404242)), ((nat_lit 16777216),
  (nat_lit 281543698284820)), ((nat_lit 16777216), (nat_lit 563018961256724)), ((nat_lit
  16777216), (nat_lit 17660907618580)), ((nat_lit 16777216), (nat_lit 299136170590484)), ((nat_lit
  16777216), (nat_lit 35253379924244)), ((nat_lit 16777216), (nat_lit 1168232218899)), ((nat_lit
  16777216), (nat_lit 282643495190803)), ((nat_lit 16777216), (nat_lit 18760704524563)), ((nat_lit
  16777216), (nat_lit 2268029124882)), ((nat_lit 16777216), (nat_lit 281612687311124)), ((nat_lit
  16777216), (nat_lit 17729896644884)), ((nat_lit 16777216), (nat_lit 1237221245203)), ((nat_lit
  16777216), (nat_lit 4785074621911298)), ((nat_lit 16777216), (nat_lit 5066549884883202)),
  ((nat_lit 16777216), (nat_lit 4521191831245058)), ((nat_lit 16777216), (nat_lit
  4802667094216962)), ((nat_lit 16777216), (nat_lit 4538784303550722)), ((nat_lit 16777216),
  (nat_lit 4504699155845377)), ((nat_lit 16777216), (nat_lit 4786174418817281)), ((nat_lit
  16777216), (nat_lit 4522291628151041)), ((nat_lit 16777216), (nat_lit 4505798952751360)),
  ((nat_lit 16777216), (nat_lit 4503668347965698)), ((nat_lit 16777216), (nat_lit
  4785143610937602)), ((nat_lit 16777216), (nat_lit 4521260820271362)), ((nat_lit 16777216),
  (nat_lit 4504768144871681)), ((nat_lit 16777216), (nat_lit 4503737336992002)), ((nat_lit
  16777216), (nat_lit 72339069032468498)), ((nat_lit 16777216), (nat_lit 72620544295440402)),
  ((nat_lit 16777216), (nat_lit 72075186241802258)), ((nat_lit 16777216), (nat_lit
  72356661504774162)), ((nat_lit 16777216), (nat_lit 72092778714107922)), ((nat_lit 16777216),
  (nat_lit 72058693566402577)), ((nat_lit 16777216), (nat_lit 72340168829374481)), ((nat_lit
  16777216), (nat_lit 72076286038708241)), ((nat_lit 16777216), (nat_lit 72059793363308560)),
  ((nat_lit 16777216), (nat_lit 72057662758522898)), ((nat_lit 16777216), (nat_lit
  72339138021494802)), ((nat_lit 16777216), (nat_lit 72075255230828562)), ((nat_lit 16777216),
  (nat_lit 72058762555428881)), ((nat_lit 16777216), (nat_lit 72057731747549202)), ((nat_lit
  16777216), (nat_lit 76561193682149376)), ((nat_lit 16777216), (nat_lit 76842668945121280)),
  ((nat_lit 16777216), (nat_lit 76578786154455040)), ((nat_lit 16777216), (nat_lit
  76561262671175680)), ((nat_lit 33554432), (nat_lit 281474995589396)), ((nat_lit 33554432),
  (nat_lit 562950258561300)), ((nat_lit 33554432), (nat_lit 17592204923156)), ((nat_lit 33554432),
  (nat_lit 299067467895060)), ((nat_lit 33554432), (nat_lit 35184677228820)), ((nat_lit 33554432),
  (nat_lit 1099529523475)), ((nat_lit 33554432), (nat_lit 282574792495379)), ((nat_lit 33554432),
  (nat_lit 18692001829139)), ((nat_lit 33554432), (nat_lit 2199326429458)), ((nat_lit 33554432),
  (nat_lit 68721643796)), ((nat_lit 33554432), (nat_lit 281543984615700)), ((nat_lit 33554432),
  (nat_lit 17661193949460)), ((nat_lit 33554432), (nat_lit 1168518549779)), ((nat_lit 33554432),
  (nat_lit 137710670100)), ((nat_lit 33554432), (nat_lit 4503599645270274)), ((nat_lit 33554432),
  (nat_lit 4785074908242178)), ((nat_lit 33554432), (nat_lit 4521192117575938)), ((nat_lit
  33554432), (nat_lit 4504699442176257)), ((nat_lit 33554432), (nat_lit 4503668634296578)),
  ((nat_lit 33554432), (nat_lit 72057594055827474)), ((nat_lit 33554432), (nat_lit
  72339069318799378)), ((nat_lit 33554432), (nat_lit 72075186528133138)), ((nat_lit 33554432),
  (nat_lit 72058693852733457)), ((nat_lit 33554432), (nat_lit 72057663044853778)), ((nat_lit
  33554432), (nat_lit 76561193968480256)), ((nat_lit 50331648), (nat_lit 18948372)), ((nat_lit
  50331648), (nat_lit 281475281920276)), ((nat_lit 50331648), (nat_lit 17592491254036)), ((nat_lit
  50331648), (nat_lit 1099815854355)), ((nat_lit 50331648), (nat_lit 69007974676)), ((nat_lit
  50331648), (nat_lit 4503599931601154)), ((nat_lit 50331648), (nat_lit 72057594342158354)),
  ((nat_lit 67108864), (nat_lit 305279252))]
/-- The packed raises of the exponents of numerators. -/
def Et43 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 282574506164499)), ((nat_lit 16777216),
  (nat_lit
  564049769136403)), ((nat_lit 16777216), (nat_lit 18691715498259)), ((nat_lit 16777216), (nat_lit
  300166978470163)), ((nat_lit 16777216), (nat_lit 36284187803923)), ((nat_lit 16777216), (nat_lit
  283674303070482)), ((nat_lit 16777216), (nat_lit 19791512404242)), ((nat_lit 16777216), (nat_lit
  281543698284820)), ((nat_lit 16777216), (nat_lit 563018961256724)), ((nat_lit 16777216),
  (nat_lit 17660907618580)), ((nat_lit 16777216), (nat_lit 299136170590484)), ((nat_lit 16777216),
  (nat_lit 35253379924244)), ((nat_lit 16777216), (nat_lit 1168232218899)), ((nat_lit 16777216),
  (nat_lit 282643495190803)), ((nat_lit 16777216), (nat_lit 18760704524563)), ((nat_lit 16777216),
  (nat_lit 2268029124882)), ((nat_lit 16777216), (nat_lit 281612687311124)), ((nat_lit 16777216),
  (nat_lit 17729896644884)), ((nat_lit 16777216), (nat_lit 1237221245203)), ((nat_lit 16777216),
  (nat_lit 4785074621911298)), ((nat_lit 16777216), (nat_lit 5066549884883202)), ((nat_lit
  16777216), (nat_lit 4521191831245058)), ((nat_lit 16777216), (nat_lit 4802667094216962)),
  ((nat_lit 16777216), (nat_lit 4538784303550722)), ((nat_lit 16777216), (nat_lit
  4504699155845377)), ((nat_lit 16777216), (nat_lit 4786174418817281)), ((nat_lit 16777216),
  (nat_lit 4522291628151041)), ((nat_lit 16777216), (nat_lit 4505798952751360)), ((nat_lit
  16777216), (nat_lit 4503668347965698)), ((nat_lit 16777216), (nat_lit 4785143610937602)),
  ((nat_lit 16777216), (nat_lit 4521260820271362)), ((nat_lit 16777216), (nat_lit
  4504768144871681)), ((nat_lit 16777216), (nat_lit 4503737336992002)), ((nat_lit 16777216),
  (nat_lit 72339069032468498)), ((nat_lit 16777216), (nat_lit 72620544295440402)), ((nat_lit
  16777216), (nat_lit 72075186241802258)), ((nat_lit 16777216), (nat_lit 72356661504774162)),
  ((nat_lit 16777216), (nat_lit 72092778714107922)), ((nat_lit 16777216), (nat_lit
  72058693566402577)), ((nat_lit 16777216), (nat_lit 72340168829374481)), ((nat_lit 16777216),
  (nat_lit 72076286038708241)), ((nat_lit 16777216), (nat_lit 72059793363308560)), ((nat_lit
  16777216), (nat_lit 72057662758522898)), ((nat_lit 16777216), (nat_lit 72339138021494802)),
  ((nat_lit 16777216), (nat_lit 72075255230828562)), ((nat_lit 16777216), (nat_lit
  72058762555428881)), ((nat_lit 16777216), (nat_lit 72057731747549202)), ((nat_lit 16777216),
  (nat_lit 76561193682149376)), ((nat_lit 16777216), (nat_lit 76842668945121280)), ((nat_lit
  16777216), (nat_lit 76578786154455040)), ((nat_lit 16777216), (nat_lit 76561262671175680)),
  ((nat_lit 33554432), (nat_lit 281474995589396)), ((nat_lit 33554432), (nat_lit
  562950258561300)), ((nat_lit 33554432), (nat_lit 17592204923156)), ((nat_lit 33554432), (nat_lit
  299067467895060)), ((nat_lit 33554432), (nat_lit 35184677228820)), ((nat_lit 33554432), (nat_lit
  1099529523475)), ((nat_lit 33554432), (nat_lit 282574792495379)), ((nat_lit 33554432), (nat_lit
  18692001829139)), ((nat_lit 33554432), (nat_lit 2199326429458)), ((nat_lit 33554432), (nat_lit
  68721643796)), ((nat_lit 33554432), (nat_lit 281543984615700)), ((nat_lit 33554432), (nat_lit
  17661193949460)), ((nat_lit 33554432), (nat_lit 1168518549779)), ((nat_lit 33554432), (nat_lit
  137710670100)), ((nat_lit 33554432), (nat_lit 4503599645270274)), ((nat_lit 33554432), (nat_lit
  4785074908242178)), ((nat_lit 33554432), (nat_lit 4521192117575938)), ((nat_lit 33554432),
  (nat_lit 4504699442176257)), ((nat_lit 33554432), (nat_lit 4503668634296578)), ((nat_lit
  33554432), (nat_lit 72057594055827474)), ((nat_lit 33554432), (nat_lit 72339069318799378)),
  ((nat_lit 33554432), (nat_lit 72075186528133138)), ((nat_lit 33554432), (nat_lit
  72058693852733457)), ((nat_lit 33554432), (nat_lit 72057663044853778)), ((nat_lit 33554432),
  (nat_lit 76561193968480256)), ((nat_lit 50331648), (nat_lit 18948372)), ((nat_lit 50331648),
  (nat_lit 281475281920276)), ((nat_lit 50331648), (nat_lit 17592491254036)), ((nat_lit 50331648),
  (nat_lit 1099815854355)), ((nat_lit 50331648), (nat_lit 69007974676)), ((nat_lit 50331648),
  (nat_lit 4503599931601154)), ((nat_lit 50331648), (nat_lit 72057594342158354)), ((nat_lit
  67108864), (nat_lit 305279252))]
/-- The rows as pairs of natural numbers. -/
def V43 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 4)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 2), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0))]
/-- The columns of the rows. -/
def C43 : Cols := ⟨[(nat_lit 1329227995783708128829860553030631424), (nat_lit
  1298074213425962833186116832591872),
  (nat_lit 1267649392484154330189058277375), (nat_lit 1236732294058513362554191872), (nat_lit
  1361129467683752646109423358420501658622), (nat_lit
  1393796574908163945138238316969216021889022), (nat_lit 4832159196625255248430084), (nat_lit
  1181745669222510362624)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 281475262971904), (nat_lit 17592472305664),
  (nat_lit 1099796905983), (nat_lit 68989026304), (nat_lit 4503599912652782), (nat_lit
  72057594323209982), (nat_lit 0), (nat_lit 286330880)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 840044268), (nat_lit 0)]⟩
/-! ### The class 44: 6 lines -/

/-- The exponents of the class 44. -/
noncomputable def A44 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65808), (nat_lit 65824),
  (nat_lit 66049), (nat_lit 66064), (nat_lit
  69633), (nat_lit 69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69904), (nat_lit 70144),
  (nat_lit 131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424),
  (nat_lit 1048833), (nat_lit 1048848), (nat_lit 1048864), (nat_lit 1049089), (nat_lit 1049104),
  (nat_lit 1052673), (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944),
  (nat_lit 1053184), (nat_lit 1114113), (nat_lit 1114128), (nat_lit 1114144), (nat_lit 1114369),
  (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464),
  (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1183744), (nat_lit 2097409), (nat_lit 2097424),
  (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704),
  (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 44 with the total power of the variables off the face, packed. -/
def tE44 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65793) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf)) (nat_lit 66049)
  (nat_lit 0) (.node (.node .leaf (nat_lit 66064) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0)
  (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf))) (nat_lit 69664) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) (.node .leaf
  (nat_lit 70144) (nat_lit 0) .leaf)) (nat_lit 131329) (nat_lit 0) (.node (.node .leaf (nat_lit
  131344) (nat_lit 0) .leaf) (nat_lit 135169) (nat_lit 0) (.node .leaf (nat_lit 135184) (nat_lit
  0) .leaf)))) (nat_lit 135424) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1048833)
  (nat_lit 0) .leaf) (nat_lit 1048848) (nat_lit 0) (.node .leaf (nat_lit 1048864) (nat_lit 0)
  .leaf)) (nat_lit 1049089) (nat_lit 0) (.node (.node .leaf (nat_lit 1049104) (nat_lit 0) .leaf)
  (nat_lit 1052673) (nat_lit 0) (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf))) (nat_lit
  1052704) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf) (nat_lit
  1052944) (nat_lit 0) (.node .leaf (nat_lit 1053184) (nat_lit 0) .leaf)) (nat_lit 1114113)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit
  0) (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf))))) (nat_lit 1114384) (nat_lit 0) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118209)
  (nat_lit 0) (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf)) (nat_lit 1118464) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) (.node
  .leaf (nat_lit 1183744) (nat_lit 0) .leaf))) (nat_lit 2097409) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 2097424) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0) (.node .leaf (nat_lit
  2101264) (nat_lit 0) .leaf)) (nat_lit 2101504) (nat_lit 0) (.node (.node .leaf (nat_lit 2162689)
  (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) (.node .leaf (nat_lit 2166784) (nat_lit 0)
  .leaf)))) (nat_lit 16777473) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16777488)
  (nat_lit 0) .leaf) (nat_lit 16777504) (nat_lit 0) (.node .leaf (nat_lit 16777729) (nat_lit 0)
  .leaf)) (nat_lit 16777744) (nat_lit 0) (.node (.node .leaf (nat_lit 16781313) (nat_lit 0) .leaf)
  (nat_lit 16781328) (nat_lit 0) (.node .leaf (nat_lit 16781344) (nat_lit 0) .leaf))) (nat_lit
  16781568) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16781584) (nat_lit 0) .leaf) (nat_lit
  16781824) (nat_lit 0) (.node .leaf (nat_lit 16842753) (nat_lit 0) .leaf)) (nat_lit 16842768)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit 16843008)
  (nat_lit 0) (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf)))))) (nat_lit 16843024) (nat_lit
  0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16843264) (nat_lit 0) .leaf)
  (nat_lit 16846848) (nat_lit 0) (.node .leaf (nat_lit 16846849) (nat_lit 0) .leaf)) (nat_lit
  16846864) (nat_lit 0) (.node (.node .leaf (nat_lit 16847104) (nat_lit 0) .leaf) (nat_lit
  16908289) (nat_lit 0) (.node .leaf (nat_lit 16908304) (nat_lit 0) .leaf))) (nat_lit 16908544)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16912384) (nat_lit 0) .leaf) (nat_lit 17825793)
  (nat_lit 0) (.node .leaf (nat_lit 17825808) (nat_lit 0) .leaf)) (nat_lit 17825824) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0) (.node
  .leaf (nat_lit 17826064) (nat_lit 0) .leaf)))) (nat_lit 17826304) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829889) (nat_lit 0) (.node
  .leaf (nat_lit 17829904) (nat_lit 0) .leaf)) (nat_lit 17830144) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0) (.node .leaf (nat_lit
  17891344) (nat_lit 0) .leaf))) (nat_lit 17891584) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit 17956864) (nat_lit 0) (.node .leaf (nat_lit
  18874369) (nat_lit 0) .leaf)) (nat_lit 18874384) (nat_lit 0) (.node (.node .leaf (nat_lit
  18874624) (nat_lit 0) .leaf) (nat_lit 18878464) (nat_lit 0) (.node .leaf (nat_lit 18939904)
  (nat_lit 0) .leaf))))) (nat_lit 33554433) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 33554448) (nat_lit 0) .leaf) (nat_lit 33554464) (nat_lit 0) (.node .leaf (nat_lit
  33554688) (nat_lit 0) .leaf)) (nat_lit 33554689) (nat_lit 0) (.node (.node .leaf (nat_lit
  33554704) (nat_lit 0) .leaf) (nat_lit 33554944) (nat_lit 0) (.node .leaf (nat_lit 33558528)
  (nat_lit 0) .leaf))) (nat_lit 33558529) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  33558544) (nat_lit 0) .leaf) (nat_lit 33558784) (nat_lit 0) (.node .leaf (nat_lit 33619968)
  (nat_lit 0) .leaf)) (nat_lit 33619969) (nat_lit 0) (.node (.node .leaf (nat_lit 33619984)
  (nat_lit 0) .leaf) (nat_lit 33620224) (nat_lit 0) (.node .leaf (nat_lit 33624064) (nat_lit 0)
  .leaf)))) (nat_lit 33685504) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 34603008)
  (nat_lit 0) .leaf) (nat_lit 34603009) (nat_lit 0) (.node .leaf (nat_lit 34603024) (nat_lit 0)
  .leaf)) (nat_lit 34603264) (nat_lit 0) (.node (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf)
  (nat_lit 34668544) (nat_lit 0) (.node .leaf (nat_lit 35651584) (nat_lit 0) .leaf))) (nat_lit
  50331648) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit
  50331664) (nat_lit 0) (.node .leaf (nat_lit 50331904) (nat_lit 0) .leaf)) (nat_lit 50335744)
  (nat_lit 0) (.node (.node .leaf (nat_lit 50397184) (nat_lit 0) .leaf) (nat_lit 51380224)
  (nat_lit 0) (.node .leaf (nat_lit 67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E44 : List (List ℕ) := (keysK tE44).map (digsK 7)
/-- The rows of the class 44, with the losses. -/
def U44 : List (List ℤ) := [[-2, -1, -1, -2, 0, 0, 4], [-2, -1, 0, 0, 0, 0, 2], [0, 0, 0, -1, 0,
  0, 1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 0, 1, 1, 0, 1, -1, 1], [0, 0, 1, 1, 1, 0, -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1,
  0, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3,
  1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0,
  0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 44. -/
def S44 : List (List ℤ × List (List ℤ)) := [([-2, -1, -1, -2, 0, 0, 4], [[0, 0, 0, 2, 0, 0, 1],
  [0, 0, 0, 2, 0, 2, 1], [0, 0, 0, 2, 2, 0,
  1], [2, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 2, 1], [2, 0, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 0, 1,
  -2, 1], [[0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 0, 2, 2, 1], [0, 0, 2, 0, 0, 0, 1], [0, 0, 2, 0, 2, 0,
  1], [0, 2, 0, 0, 0, 0, 1], [0, 2, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 2, 0, 0,
  2, 1], [0, 2, 0, 0, 0, 2, 1]]), ([0, 0, 1, 1, 1, 1, -2, 1], [[0, 1, 0, 0, 1, 1, 1], [0, 2, 0, 1,
  0, 1, 1], [0, 2, 0, 1, 1, 0, 1], [0, 2, 2, 0, 0, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 2, 0, 0,
  0, 1]]), ([-2, -1, 0, 0, 0, 0, 2], [[1, 0, 0, 0, 1, 2, 1], [1, 0, 0, 0, 2, 1, 1], [1, 0, 0, 1,
  0, 1, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 0, 1, 2, 0, 1], [1, 0, 1, 0, 0,
  1, 1], [1, 0, 1, 0, 0, 2, 1], [1, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 2, 0, 1], [1, 0, 2, 0, 0, 1,
  1], [1, 0, 2, 0, 1, 0, 1]]), ([0, 0, 1, 1, 0, 1, -1, 1], [[0, 1, 0, 0, 2, 1, 1], [0, 1, 0, 1, 1,
  0, 1], [0, 1, 0, 1, 2, 0, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 2, 0, 1], [0, 2, 0, 0, 1, 1,
  1], [0, 2, 1, 0, 1, 0, 1]]), ([0, 0, 1, 1, 1, 0, -1, 1], [[0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 1, 0,
  1, 1], [0, 1, 0, 1, 0, 2, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 0, 2, 1], [0, 2, 1, 0, 0, 1,
  1]]), ([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 2, 0, 1, 1], [0, 0, 0, 2, 1,
  0, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 2, 0, 0, 1, 1], [0, 0, 2, 0, 1, 0, 1], [0, 0, 2, 1, 0, 0,
  1], [0, 0, 3, 0, 0, 0, 1], [0, 1, 1, 1, 0, 0, 1], [0, 1, 2, 0, 0, 0, 1], [0, 2, 0, 3, 0, 1, 2],
  [0, 2, 0, 3, 1, 0, 2]]), ([1, 1, 0, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 2, 1,
  1], [0, 0, 1, 1, 0, 1, 1], [0, 0, 1, 1, 0, 2, 1], [0, 0, 1, 1, 1, 0, 1], [0, 0, 1, 1, 2, 0, 1],
  [0, 0, 2, 1, 0, 1, 1], [0, 0, 2, 1, 1, 0, 1], [0, 1, 3, 0, 0, 0, 1]]), ([0, 0, 0, -1, 0, 0, 1],
  []), ([0, 0, 0, 0, 1, 1, -1, 1], [[0, 1, 2, 0, 0, 1, 1], [0, 1, 2, 0, 1, 0, 1]])]
theorem ok44 : FacetFamily.Ok 6 (A44.map fun a => (a, 1)) U44 ![15, 27, 31, 24, 39, 39] 47 4 S44 :=
  by decide +kernel
/-- The facet family of the class 44. -/
noncomputable def F44 : FacetFamily 6 := FacetFamily.ofCheck (A44.map fun a => (a, 1)) U44 _ _ 4
  S44 ok44
/-- The packed raises of the exponents. -/
def As44 : List ℕ := [(nat_lit 296305330352307568897), (nat_lit 19604169246664294674), (nat_lit
  38050914493168353537), (nat_lit 297458253029458379008), (nat_lit 20757091923815104785), (nat_lit
  295224466442007085056), (nat_lit 18523305336363810833), (nat_lit 36970050582867869696), (nat_lit
  1229482767010562081), (nat_lit 19676228013514620944), (nat_lit 2382405444161372192), (nat_lit
  296309835120183873793), (nat_lit 19608674014540599570), (nat_lit 295228971209883389952),
  (nat_lit 18527810104240115729), (nat_lit 1233987534886866977), (nat_lit 296301108163231416577),
  (nat_lit 19599947057588142354), (nat_lit 38046692304092201217), (nat_lit 297454030840382226688),
  (nat_lit 20752869734738952465), (nat_lit 295220244252930932736), (nat_lit 18519083147287658513),
  (nat_lit 36965828393791717376), (nat_lit 1225260577934409761), (nat_lit 19672005824438468624),
  (nat_lit 2378183255085219872), (nat_lit 295152690253956911362), (nat_lit 18451529148313637139),
  (nat_lit 36898274394817696002), (nat_lit 296305612931107721473), (nat_lit 19604451825464447250),
  (nat_lit 76842668659904546), (nat_lit 295224749020807237632), (nat_lit 18523587915163963409),
  (nat_lit 1229765345810714657), (nat_lit 295157195021833216258), (nat_lit 18456033916189942035),
  (nat_lit 81347436536209442), (nat_lit 296301390742031569153), (nat_lit 19600229636388294930),
  (nat_lit 295220526831731085312), (nat_lit 18519365726087811089), (nat_lit 1225543156734562337),
  (nat_lit 295152972832757063938), (nat_lit 18451811727113789715), (nat_lit 77125247460057122)]
/-- The packed raises of all exponents. -/
def Es44 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 296305330352307568897)), ((nat_lit 0), (nat_lit
  19604169246664294674)),
  ((nat_lit 0), (nat_lit 38050914493168353537)), ((nat_lit 0), (nat_lit 297458253029458379008)),
  ((nat_lit 0), (nat_lit 20757091923815104785)), ((nat_lit 0), (nat_lit 295224466442007085056)),
  ((nat_lit 0), (nat_lit 18523305336363810833)), ((nat_lit 0), (nat_lit 36970050582867869696)),
  ((nat_lit 0), (nat_lit 1229482767010562081)), ((nat_lit 0), (nat_lit 19676228013514620944)),
  ((nat_lit 0), (nat_lit 2382405444161372192)), ((nat_lit 0), (nat_lit 296309835120183873793)),
  ((nat_lit 0), (nat_lit 19608674014540599570)), ((nat_lit 0), (nat_lit 295228971209883389952)),
  ((nat_lit 0), (nat_lit 18527810104240115729)), ((nat_lit 0), (nat_lit 1233987534886866977)),
  ((nat_lit 0), (nat_lit 296301108163231416577)), ((nat_lit 0), (nat_lit 19599947057588142354)),
  ((nat_lit 0), (nat_lit 38046692304092201217)), ((nat_lit 0), (nat_lit 297454030840382226688)),
  ((nat_lit 0), (nat_lit 20752869734738952465)), ((nat_lit 0), (nat_lit 295220244252930932736)),
  ((nat_lit 0), (nat_lit 18519083147287658513)), ((nat_lit 0), (nat_lit 36965828393791717376)),
  ((nat_lit 0), (nat_lit 1225260577934409761)), ((nat_lit 0), (nat_lit 19672005824438468624)),
  ((nat_lit 0), (nat_lit 2378183255085219872)), ((nat_lit 0), (nat_lit 295152690253956911362)),
  ((nat_lit 0), (nat_lit 18451529148313637139)), ((nat_lit 0), (nat_lit 36898274394817696002)),
  ((nat_lit 0), (nat_lit 296305612931107721473)), ((nat_lit 0), (nat_lit 19604451825464447250)),
  ((nat_lit 0), (nat_lit 76842668659904546)), ((nat_lit 0), (nat_lit 295224749020807237632)),
  ((nat_lit 0), (nat_lit 18523587915163963409)), ((nat_lit 0), (nat_lit 1229765345810714657)),
  ((nat_lit 0), (nat_lit 295157195021833216258)), ((nat_lit 0), (nat_lit 18456033916189942035)),
  ((nat_lit 0), (nat_lit 81347436536209442)), ((nat_lit 0), (nat_lit 296301390742031569153)),
  ((nat_lit 0), (nat_lit 19600229636388294930)), ((nat_lit 0), (nat_lit 295220526831731085312)),
  ((nat_lit 0), (nat_lit 18519365726087811089)), ((nat_lit 0), (nat_lit 1225543156734562337)),
  ((nat_lit 0), (nat_lit 295152972832757063938)), ((nat_lit 0), (nat_lit 18451811727113789715)),
  ((nat_lit 0), (nat_lit 77125247460057122)), ((nat_lit 16777216), (nat_lit
  296300826757243666689)), ((nat_lit 16777216), (nat_lit 19599665651600392466)), ((nat_lit
  16777216), (nat_lit 38046410898104451329)), ((nat_lit 16777216), (nat_lit
  297453749434394476800)), ((nat_lit 16777216), (nat_lit 20752588328751202577)), ((nat_lit
  16777216), (nat_lit 295219962846943182848)), ((nat_lit 16777216), (nat_lit
  18518801741299908625)), ((nat_lit 16777216), (nat_lit 36965546987803967488)), ((nat_lit
  16777216), (nat_lit 1224979171946659873)), ((nat_lit 16777216), (nat_lit 19671724418450718736)),
  ((nat_lit 16777216), (nat_lit 2377901849097469984)), ((nat_lit 16777216), (nat_lit
  295152408847969161474)), ((nat_lit 16777216), (nat_lit 18451247742325887251)), ((nat_lit
  16777216), (nat_lit 36897992988829946114)), ((nat_lit 16777216), (nat_lit 1157425172972638499)),
  ((nat_lit 16777216), (nat_lit 296305331525119971585)), ((nat_lit 16777216), (nat_lit
  19604170419476697362)), ((nat_lit 16777216), (nat_lit 2310347850123448610)), ((nat_lit
  16777216), (nat_lit 76561262672154658)), ((nat_lit 16777216), (nat_lit 295224467614819487744)),
  ((nat_lit 16777216), (nat_lit 18523306509176213521)), ((nat_lit 16777216), (nat_lit
  1229483939822964769)), ((nat_lit 16777216), (nat_lit 295156913615845466370)), ((nat_lit
  16777216), (nat_lit 18455752510202192147)), ((nat_lit 16777216), (nat_lit 1161929940848943395)),
  ((nat_lit 16777216), (nat_lit 81066030548459554)), ((nat_lit 16777216), (nat_lit
  295148186658893009154)), ((nat_lit 16777216), (nat_lit 18447025553249734931)), ((nat_lit
  16777216), (nat_lit 36893770799753793794)), ((nat_lit 16777216), (nat_lit 1153202983896486179)),
  ((nat_lit 16777216), (nat_lit 296301109336043819265)), ((nat_lit 16777216), (nat_lit
  19599948230400545042)), ((nat_lit 16777216), (nat_lit 2306125661047296290)), ((nat_lit
  16777216), (nat_lit 72339073596002338)), ((nat_lit 16777216), (nat_lit 295220245425743335424)),
  ((nat_lit 16777216), (nat_lit 18519084320100061201)), ((nat_lit 16777216), (nat_lit
  1225261750746812449)), ((nat_lit 16777216), (nat_lit 4785074621980964)), ((nat_lit 16777216),
  (nat_lit 295152691426769314050)), ((nat_lit 16777216), (nat_lit 18451530321126039827)),
  ((nat_lit 16777216), (nat_lit 1157707751772791075)), ((nat_lit 16777216), (nat_lit
  76843841472307234)), ((nat_lit 16777216), (nat_lit 9289842498285860)), ((nat_lit 16777216),
  (nat_lit 295148469237693161730)), ((nat_lit 16777216), (nat_lit 18447308132049887507)),
  ((nat_lit 16777216), (nat_lit 1153485562696638755)), ((nat_lit 16777216), (nat_lit
  72621652396154914)), ((nat_lit 16777216), (nat_lit 5067653422133540)), ((nat_lit 33554432),
  (nat_lit 295147905252905259266)), ((nat_lit 33554432), (nat_lit 18446744147261985043)),
  ((nat_lit 33554432), (nat_lit 36893489393766043906)), ((nat_lit 33554432), (nat_lit
  1152921577908736291)), ((nat_lit 33554432), (nat_lit 296300827930056069377)), ((nat_lit
  33554432), (nat_lit 19599666824412795154)), ((nat_lit 33554432), (nat_lit 2305844255059546402)),
  ((nat_lit 33554432), (nat_lit 72057667608252450)), ((nat_lit 33554432), (nat_lit
  295219964019755585536)), ((nat_lit 33554432), (nat_lit 18518802914112311313)), ((nat_lit
  33554432), (nat_lit 1224980344759062561)), ((nat_lit 33554432), (nat_lit 4503668634231076)),
  ((nat_lit 33554432), (nat_lit 295152410020781564162)), ((nat_lit 33554432), (nat_lit
  18451248915138289939)), ((nat_lit 33554432), (nat_lit 1157426345785041187)), ((nat_lit
  33554432), (nat_lit 76562435484557346)), ((nat_lit 33554432), (nat_lit 9008436510535972)),
  ((nat_lit 33554432), (nat_lit 281479558078756)), ((nat_lit 33554432), (nat_lit
  295148187831705411842)), ((nat_lit 33554432), (nat_lit 18447026726062137619)), ((nat_lit
  33554432), (nat_lit 1153204156708888867)), ((nat_lit 33554432), (nat_lit 72340246408405026)),
  ((nat_lit 33554432), (nat_lit 4786247434383652)), ((nat_lit 33554432), (nat_lit
  564058358231332)), ((nat_lit 50331648), (nat_lit 73570328868)), ((nat_lit 50331648), (nat_lit
  295147906425717661954)), ((nat_lit 50331648), (nat_lit 18446745320074387731)), ((nat_lit
  50331648), (nat_lit 1152922750721138979)), ((nat_lit 50331648), (nat_lit 72058840420655138)),
  ((nat_lit 50331648), (nat_lit 4504841446633764)), ((nat_lit 50331648), (nat_lit
  282652370481444)), ((nat_lit 67108864), (nat_lit 1246382731556))]
/-- The packed raises of the exponents of numerators. -/
def Et44 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 296300826757243666689)), ((nat_lit
  16777216), (nat_lit
  19599665651600392466)), ((nat_lit 16777216), (nat_lit 38046410898104451329)), ((nat_lit
  16777216), (nat_lit 297453749434394476800)), ((nat_lit 16777216), (nat_lit
  20752588328751202577)), ((nat_lit 16777216), (nat_lit 295219962846943182848)), ((nat_lit
  16777216), (nat_lit 18518801741299908625)), ((nat_lit 16777216), (nat_lit
  36965546987803967488)), ((nat_lit 16777216), (nat_lit 1224979171946659873)), ((nat_lit
  16777216), (nat_lit 19671724418450718736)), ((nat_lit 16777216), (nat_lit 2377901849097469984)),
  ((nat_lit 16777216), (nat_lit 295152408847969161474)), ((nat_lit 16777216), (nat_lit
  18451247742325887251)), ((nat_lit 16777216), (nat_lit 36897992988829946114)), ((nat_lit
  16777216), (nat_lit 1157425172972638499)), ((nat_lit 16777216), (nat_lit
  296305331525119971585)), ((nat_lit 16777216), (nat_lit 19604170419476697362)), ((nat_lit
  16777216), (nat_lit 2310347850123448610)), ((nat_lit 16777216), (nat_lit 76561262672154658)),
  ((nat_lit 16777216), (nat_lit 295224467614819487744)), ((nat_lit 16777216), (nat_lit
  18523306509176213521)), ((nat_lit 16777216), (nat_lit 1229483939822964769)), ((nat_lit
  16777216), (nat_lit 295156913615845466370)), ((nat_lit 16777216), (nat_lit
  18455752510202192147)), ((nat_lit 16777216), (nat_lit 1161929940848943395)), ((nat_lit
  16777216), (nat_lit 81066030548459554)), ((nat_lit 16777216), (nat_lit 295148186658893009154)),
  ((nat_lit 16777216), (nat_lit 18447025553249734931)), ((nat_lit 16777216), (nat_lit
  36893770799753793794)), ((nat_lit 16777216), (nat_lit 1153202983896486179)), ((nat_lit
  16777216), (nat_lit 296301109336043819265)), ((nat_lit 16777216), (nat_lit
  19599948230400545042)), ((nat_lit 16777216), (nat_lit 2306125661047296290)), ((nat_lit
  16777216), (nat_lit 72339073596002338)), ((nat_lit 16777216), (nat_lit 295220245425743335424)),
  ((nat_lit 16777216), (nat_lit 18519084320100061201)), ((nat_lit 16777216), (nat_lit
  1225261750746812449)), ((nat_lit 16777216), (nat_lit 4785074621980964)), ((nat_lit 16777216),
  (nat_lit 295152691426769314050)), ((nat_lit 16777216), (nat_lit 18451530321126039827)),
  ((nat_lit 16777216), (nat_lit 1157707751772791075)), ((nat_lit 16777216), (nat_lit
  76843841472307234)), ((nat_lit 16777216), (nat_lit 9289842498285860)), ((nat_lit 16777216),
  (nat_lit 295148469237693161730)), ((nat_lit 16777216), (nat_lit 18447308132049887507)),
  ((nat_lit 16777216), (nat_lit 1153485562696638755)), ((nat_lit 16777216), (nat_lit
  72621652396154914)), ((nat_lit 16777216), (nat_lit 5067653422133540)), ((nat_lit 33554432),
  (nat_lit 295147905252905259266)), ((nat_lit 33554432), (nat_lit 18446744147261985043)),
  ((nat_lit 33554432), (nat_lit 36893489393766043906)), ((nat_lit 33554432), (nat_lit
  1152921577908736291)), ((nat_lit 33554432), (nat_lit 296300827930056069377)), ((nat_lit
  33554432), (nat_lit 19599666824412795154)), ((nat_lit 33554432), (nat_lit 2305844255059546402)),
  ((nat_lit 33554432), (nat_lit 72057667608252450)), ((nat_lit 33554432), (nat_lit
  295219964019755585536)), ((nat_lit 33554432), (nat_lit 18518802914112311313)), ((nat_lit
  33554432), (nat_lit 1224980344759062561)), ((nat_lit 33554432), (nat_lit 4503668634231076)),
  ((nat_lit 33554432), (nat_lit 295152410020781564162)), ((nat_lit 33554432), (nat_lit
  18451248915138289939)), ((nat_lit 33554432), (nat_lit 1157426345785041187)), ((nat_lit
  33554432), (nat_lit 76562435484557346)), ((nat_lit 33554432), (nat_lit 9008436510535972)),
  ((nat_lit 33554432), (nat_lit 281479558078756)), ((nat_lit 33554432), (nat_lit
  295148187831705411842)), ((nat_lit 33554432), (nat_lit 18447026726062137619)), ((nat_lit
  33554432), (nat_lit 1153204156708888867)), ((nat_lit 33554432), (nat_lit 72340246408405026)),
  ((nat_lit 33554432), (nat_lit 4786247434383652)), ((nat_lit 33554432), (nat_lit
  564058358231332)), ((nat_lit 50331648), (nat_lit 73570328868)), ((nat_lit 50331648), (nat_lit
  295147906425717661954)), ((nat_lit 50331648), (nat_lit 18446745320074387731)), ((nat_lit
  50331648), (nat_lit 1152922750721138979)), ((nat_lit 50331648), (nat_lit 72058840420655138)),
  ((nat_lit 50331648), (nat_lit 4504841446633764)), ((nat_lit 50331648), (nat_lit
  282652370481444)), ((nat_lit 67108864), (nat_lit 1246382731556))]
/-- The rows as pairs of natural numbers. -/
def V44 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 4)],
  [(nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C44 : Cols := ⟨[(nat_lit 1496577676626844586943767943818140831012169030039550), (nat_lit
  1461501637330901621398359949383301904150038576127), (nat_lit
  1427247692704663075733401457030807417102794751), (nat_lit
  1393796573611358621462650564973520724426750), (nat_lit
  1361128170878427760415260126280180301824), (nat_lit 1327931189222091321198613167268167680),
  (nat_lit 5188491428435029831745470955784196), (nat_lit 1268889750375080065623287398400)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 295147906352147333086), (nat_lit 18446745246504058863), (nat_lit
  1152922677150810111), (nat_lit 72058766850326270), (nat_lit 4504767876304896), (nat_lit
  282578800152576), (nat_lit 0), (nat_lit 1172812402688)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3444866879196), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
