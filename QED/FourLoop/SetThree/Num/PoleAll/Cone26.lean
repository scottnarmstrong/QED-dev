/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 59 to 59 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 59: 6 lines -/

/-- The exponents of the class 59. -/
noncomputable def A59 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
  (nat_lit 65809), (nat_lit 65824), (nat_lit
  66049), (nat_lit 66064), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649),
  (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 70144), (nat_lit
  73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 131329), (nat_lit 131344), (nat_lit 135169),
  (nat_lit 135184), (nat_lit 135424), (nat_lit 1048833), (nat_lit 1048834), (nat_lit 1048848),
  (nat_lit 1048849), (nat_lit 1048864), (nat_lit 1049089), (nat_lit 1049104), (nat_lit 1052673),
  (nat_lit 1052674), (nat_lit 1052688), (nat_lit 1052689), (nat_lit 1052704), (nat_lit 1052928),
  (nat_lit 1052929), (nat_lit 1052944), (nat_lit 1053184), (nat_lit 1056769), (nat_lit 1056784),
  (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114114), (nat_lit 1114128), (nat_lit 1114129),
  (nat_lit 1114144), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209),
  (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664),
  (nat_lit 1183744), (nat_lit 2097409), (nat_lit 2097424), (nat_lit 2101249), (nat_lit 2101264),
  (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 59 with the total power of the variables off the face, packed. -/
def tE59 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65809)
  (nat_lit 0) .leaf)) (nat_lit 65824) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 66049)
  (nat_lit 0) .leaf) (nat_lit 66064) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0) (.node .leaf
  (nat_lit 69634) (nat_lit 0) .leaf))) (nat_lit 69648) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 69649) (nat_lit 0) .leaf) (nat_lit 69664) (nat_lit 0) .leaf) (nat_lit 69888)
  (nat_lit 0) (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf)) (nat_lit 69904) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 70144) (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit 0) .leaf)
  (nat_lit 73744) (nat_lit 0) (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf)))) (nat_lit 131329)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 131344) (nat_lit 0) .leaf)
  (nat_lit 135169) (nat_lit 0) .leaf) (nat_lit 135184) (nat_lit 0) (.node .leaf (nat_lit 135424)
  (nat_lit 0) .leaf)) (nat_lit 1048833) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1048834)
  (nat_lit 0) .leaf) (nat_lit 1048848) (nat_lit 0) .leaf) (nat_lit 1048849) (nat_lit 0) (.node
  .leaf (nat_lit 1048864) (nat_lit 0) .leaf))) (nat_lit 1049089) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1049104) (nat_lit 0) .leaf) (nat_lit 1052673) (nat_lit 0) .leaf) (nat_lit
  1052674) (nat_lit 0) (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf)) (nat_lit 1052689)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052704) (nat_lit 0) .leaf) (nat_lit 1052928)
  (nat_lit 0) .leaf) (nat_lit 1052929) (nat_lit 0) (.node .leaf (nat_lit 1052944) (nat_lit 0)
  .leaf))))) (nat_lit 1053184) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1056769) (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) .leaf) (nat_lit 1057024)
  (nat_lit 0) (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf)) (nat_lit 1114114) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114129) (nat_lit 0)
  .leaf) (nat_lit 1114144) (nat_lit 0) (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf)))
  (nat_lit 1114384) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1118208) (nat_lit 0)
  .leaf) (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node .leaf (nat_lit
  1118464) (nat_lit 0) .leaf)) (nat_lit 1122304) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1183744) (nat_lit 0)
  (.node .leaf (nat_lit 2097409) (nat_lit 0) .leaf)))) (nat_lit 2097424) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0)
  .leaf) (nat_lit 2101504) (nat_lit 0) (.node .leaf (nat_lit 2162689) (nat_lit 0) .leaf)) (nat_lit
  2162704) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit
  16777473) (nat_lit 0) .leaf) (nat_lit 16777474) (nat_lit 0) (.node .leaf (nat_lit 16777488)
  (nat_lit 0) .leaf))) (nat_lit 16777489) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16777504) (nat_lit 0) .leaf) (nat_lit 16777729) (nat_lit 0) .leaf) (nat_lit 16777744) (nat_lit
  0) (.node .leaf (nat_lit 16781313) (nat_lit 0) .leaf)) (nat_lit 16781314) (nat_lit 0) (.node
  (.node .leaf (nat_lit 16781328) (nat_lit 0) .leaf) (nat_lit 16781329) (nat_lit 0) (.node .leaf
  (nat_lit 16781344) (nat_lit 0) .leaf)))))) (nat_lit 16781568) (nat_lit 0) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 16781569) (nat_lit 0) .leaf) (nat_lit 16781584)
  (nat_lit 0) .leaf) (nat_lit 16781824) (nat_lit 0) (.node .leaf (nat_lit 16785409) (nat_lit 0)
  .leaf)) (nat_lit 16785424) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16785664) (nat_lit 0)
  .leaf) (nat_lit 16842753) (nat_lit 0) .leaf) (nat_lit 16842754) (nat_lit 0) (.node .leaf
  (nat_lit 16842768) (nat_lit 0) .leaf))) (nat_lit 16842769) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0) .leaf)
  (nat_lit 16843009) (nat_lit 0) (.node .leaf (nat_lit 16843024) (nat_lit 0) .leaf)) (nat_lit
  16843264) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit
  16846849) (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0) (.node .leaf (nat_lit 16847104)
  (nat_lit 0) .leaf)))) (nat_lit 16850944) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 16908289) (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0) .leaf) (nat_lit 16908544)
  (nat_lit 0) (.node .leaf (nat_lit 16912384) (nat_lit 0) .leaf)) (nat_lit 17825793) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 17825794) (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0)
  .leaf) (nat_lit 17825809) (nat_lit 0) (.node .leaf (nat_lit 17825824) (nat_lit 0) .leaf)))
  (nat_lit 17826048) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 17826049) (nat_lit 0)
  .leaf) (nat_lit 17826064) (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit 0) (.node .leaf
  (nat_lit 17829888) (nat_lit 0) .leaf)) (nat_lit 17829889) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit 17830144) (nat_lit 0) .leaf) (nat_lit 17833984)
  (nat_lit 0) (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf))))) (nat_lit 17891329) (nat_lit
  0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf)
  (nat_lit 17891584) (nat_lit 0) .leaf) (nat_lit 17895424) (nat_lit 0) (.node .leaf (nat_lit
  17956864) (nat_lit 0) .leaf)) (nat_lit 18874369) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  18874384) (nat_lit 0) .leaf) (nat_lit 18874624) (nat_lit 0) .leaf) (nat_lit 18878464) (nat_lit
  0) (.node .leaf (nat_lit 18939904) (nat_lit 0) .leaf))) (nat_lit 33554433) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 33554434) (nat_lit 0) .leaf) (nat_lit 33554448) (nat_lit 0)
  .leaf) (nat_lit 33554449) (nat_lit 0) (.node .leaf (nat_lit 33554464) (nat_lit 0) .leaf))
  (nat_lit 33554688) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf)
  (nat_lit 33554704) (nat_lit 0) .leaf) (nat_lit 33554944) (nat_lit 0) (.node .leaf (nat_lit
  33558528) (nat_lit 0) .leaf)))) (nat_lit 33558529) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 33558544) (nat_lit 0) .leaf) (nat_lit 33558784) (nat_lit 0) .leaf)
  (nat_lit 33562624) (nat_lit 0) (.node .leaf (nat_lit 33619968) (nat_lit 0) .leaf)) (nat_lit
  33619969) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33619984) (nat_lit 0) .leaf) (nat_lit
  33620224) (nat_lit 0) .leaf) (nat_lit 33624064) (nat_lit 0) (.node .leaf (nat_lit 33685504)
  (nat_lit 0) .leaf))) (nat_lit 34603008) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  34603009) (nat_lit 0) .leaf) (nat_lit 34603024) (nat_lit 0) .leaf) (nat_lit 34603264) (nat_lit
  0) (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf)) (nat_lit 34668544) (nat_lit 0) (.node
  (.node .leaf (nat_lit 35651584) (nat_lit 0) .leaf) (nat_lit 50331648) (nat_lit 0) (.node .leaf
  (nat_lit 50331649) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E59 : List (List ℕ) := (keysK tE59).map (digsK 7)
/-- The rows of the class 59, with the losses. -/
def U59 : List (List ℤ) := [[0, 0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 1, 0, 1, -1, 1], [0, 0, 1, 1, 1,
  0, -1, 1], [0, 0, 1, 1,
  1, 1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1, 1, 0, 0, 1, -1, 1], [1, 1, 1, 0, 1, 0, -1, 1],
  [1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1,
  1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0,
  1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 59. -/
def S59 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 3, 1],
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
  1, 0, 1, 1], [1, 0, 0, 2, 0, 1, 1]]), ([0, 0, 0, 0, 1, 1, -1, 1], [[0, 0, 2, 0, 0, 1, 1], [0, 0,
  3, 0, 0, 1, 1], [0, 0, 3, 0, 1, 0, 1], [0, 2, 0, 0, 0, 1, 1], [0, 3, 0, 0, 0, 1, 1], [0, 3, 0,
  0, 1, 0, 1], [2, 0, 0, 0, 0, 1, 1], [3, 0, 0, 0, 0, 1, 1], [3, 0, 0, 0, 1, 0, 1]]), ([0, 0, 1,
  1, 0, 1, -1, 1], [[0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 2, 1, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1,
  0, 2, 0, 1], [0, 2, 0, 1, 1, 0, 1], [0, 2, 1, 0, 1, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0,
  2, 1, 1], [1, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 2, 0, 1], [2, 0, 0, 1, 1, 0, 1], [2, 0, 1, 0, 1,
  0, 1]]), ([0, 0, 1, 1, 1, 1, -2, 1], [[0, 1, 1, 0, 0, 1, 1], [0, 2, 0, 0, 0, 2, 1], [0, 2, 0, 0,
  1, 1, 1], [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 1, 1], [2, 0, 0, 0, 0,
  2, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 0, 1, 0, 1, 1], [2, 0, 1, 0, 0, 1, 1]]), ([0, 0, 1, 1, 1,
  0, -1, 1], [[0, 1, 0, 1, 0, 2, 1], [1, 0, 0, 1, 0, 2, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0,
  0, 1, 1, 2, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 1, 0, 2, 1], [0, 0, 2, 0, 0, 2, 1], [0, 1, 0,
  0, 1, 2, 1], [0, 1, 1, 0, 0, 2, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 1, 0, 0, 2, 1]]), ([1, 1, 0,
  1, 0, 0, -1, 1], [[0, 0, 2, 1, 0, 1, 1], [0, 0, 2, 1, 1, 0, 1], [0, 1, 2, 0, 0, 1, 1], [0, 1, 2,
  0, 1, 0, 1], [1, 0, 2, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 1]])]
theorem ok59 : FacetFamily.Ok 6 (A59.map fun a => (a, 1)) U59 ![34, 34, 39, 44, 50, 50] 66 4 S59 :=
  by decide +kernel
/-- The facet family of the class 59. -/
noncomputable def F59 : FacetFamily 6 := FacetFamily.ofCheck (A59.map fun a => (a, 1)) U59 _ _ 4
  S59 ok59
/-- The packed raises of the exponents. -/
def As59 : List ℕ := [(nat_lit 296305330352609558784), (nat_lit 591453236704774783232), (nat_lit
  19604169246966284544), (nat_lit 314752075599131508992), (nat_lit 38050914493488234752), (nat_lit
  297458253030028743184), (nat_lit 20757091924385468944), (nat_lit 295224466441754444032),
  (nat_lit 590372372793919668480), (nat_lit 18523305336111169792), (nat_lit
  313671211688276394240), (nat_lit 36970050582633120000), (nat_lit 1229482767008403984), (nat_lit
  296377389119173628432), (nat_lit 19676228013530354192), (nat_lit 2382405444427588384), (nat_lit
  295296525208318513680), (nat_lit 18595364102675239440), (nat_lit 1301541533572473632), (nat_lit
  296309835120753250817), (nat_lit 19608674015109976577), (nat_lit 295228971209898136065),
  (nat_lit 18527810104254861825), (nat_lit 1233987535152096017), (nat_lit 296301108163518660624),
  (nat_lit 591449014515683885072), (nat_lit 19599947057875386384), (nat_lit
  314747853410040610832), (nat_lit 38046692304397336592), (nat_lit 297454030840937845024),
  (nat_lit 20752869735294570784), (nat_lit 295220244252663545872), (nat_lit
  590368150604828770320), (nat_lit 18519083147020271632), (nat_lit 313666989499185496080),
  (nat_lit 36965828393542221840), (nat_lit 1225260577917505824), (nat_lit 296373166930082730272),
  (nat_lit 19672005824439456032), (nat_lit 2378183255336690224), (nat_lit 295292303019227615520),
  (nat_lit 18591141913584341280), (nat_lit 1297319344481575472), (nat_lit 295152690254243168257),
  (nat_lit 590300596606408392705), (nat_lit 18451529148599894017), (nat_lit
  313599435500765118465), (nat_lit 36898274395121844225), (nat_lit 296305612931662352657),
  (nat_lit 19604451826019078417), (nat_lit 76842668642013457), (nat_lit 295224749020807237905),
  (nat_lit 18523587915163963665), (nat_lit 1229765346061197857), (nat_lit 148901435206083105),
  (nat_lit 295157195022386860290), (nat_lit 18456033916743586050), (nat_lit 81347436785705490),
  (nat_lit 296301390742571454497), (nat_lit 19600229636928180257), (nat_lit
  295220526831716339745), (nat_lit 18519365726073065505), (nat_lit 1225543156970299697), (nat_lit
  295152972833295962130), (nat_lit 18451811727652687890), (nat_lit 77125247694807330)]
/-- The packed raises of all exponents. -/
def Es59 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 296305330352609558784)), ((nat_lit 0), (nat_lit
  591453236704774783232)),
  ((nat_lit 0), (nat_lit 19604169246966284544)), ((nat_lit 0), (nat_lit 314752075599131508992)),
  ((nat_lit 0), (nat_lit 38050914493488234752)), ((nat_lit 0), (nat_lit 297458253030028743184)),
  ((nat_lit 0), (nat_lit 20757091924385468944)), ((nat_lit 0), (nat_lit 295224466441754444032)),
  ((nat_lit 0), (nat_lit 590372372793919668480)), ((nat_lit 0), (nat_lit 18523305336111169792)),
  ((nat_lit 0), (nat_lit 313671211688276394240)), ((nat_lit 0), (nat_lit 36970050582633120000)),
  ((nat_lit 0), (nat_lit 1229482767008403984)), ((nat_lit 0), (nat_lit 296377389119173628432)),
  ((nat_lit 0), (nat_lit 19676228013530354192)), ((nat_lit 0), (nat_lit 2382405444427588384)),
  ((nat_lit 0), (nat_lit 295296525208318513680)), ((nat_lit 0), (nat_lit 18595364102675239440)),
  ((nat_lit 0), (nat_lit 1301541533572473632)), ((nat_lit 0), (nat_lit 296309835120753250817)),
  ((nat_lit 0), (nat_lit 19608674015109976577)), ((nat_lit 0), (nat_lit 295228971209898136065)),
  ((nat_lit 0), (nat_lit 18527810104254861825)), ((nat_lit 0), (nat_lit 1233987535152096017)),
  ((nat_lit 0), (nat_lit 296301108163518660624)), ((nat_lit 0), (nat_lit 591449014515683885072)),
  ((nat_lit 0), (nat_lit 19599947057875386384)), ((nat_lit 0), (nat_lit 314747853410040610832)),
  ((nat_lit 0), (nat_lit 38046692304397336592)), ((nat_lit 0), (nat_lit 297454030840937845024)),
  ((nat_lit 0), (nat_lit 20752869735294570784)), ((nat_lit 0), (nat_lit 295220244252663545872)),
  ((nat_lit 0), (nat_lit 590368150604828770320)), ((nat_lit 0), (nat_lit 18519083147020271632)),
  ((nat_lit 0), (nat_lit 313666989499185496080)), ((nat_lit 0), (nat_lit 36965828393542221840)),
  ((nat_lit 0), (nat_lit 1225260577917505824)), ((nat_lit 0), (nat_lit 296373166930082730272)),
  ((nat_lit 0), (nat_lit 19672005824439456032)), ((nat_lit 0), (nat_lit 2378183255336690224)),
  ((nat_lit 0), (nat_lit 295292303019227615520)), ((nat_lit 0), (nat_lit 18591141913584341280)),
  ((nat_lit 0), (nat_lit 1297319344481575472)), ((nat_lit 0), (nat_lit 295152690254243168257)),
  ((nat_lit 0), (nat_lit 590300596606408392705)), ((nat_lit 0), (nat_lit 18451529148599894017)),
  ((nat_lit 0), (nat_lit 313599435500765118465)), ((nat_lit 0), (nat_lit 36898274395121844225)),
  ((nat_lit 0), (nat_lit 296305612931662352657)), ((nat_lit 0), (nat_lit 19604451826019078417)),
  ((nat_lit 0), (nat_lit 76842668642013457)), ((nat_lit 0), (nat_lit 295224749020807237905)),
  ((nat_lit 0), (nat_lit 18523587915163963665)), ((nat_lit 0), (nat_lit 1229765346061197857)),
  ((nat_lit 0), (nat_lit 148901435206083105)), ((nat_lit 0), (nat_lit 295157195022386860290)),
  ((nat_lit 0), (nat_lit 18456033916743586050)), ((nat_lit 0), (nat_lit 81347436785705490)),
  ((nat_lit 0), (nat_lit 296301390742571454497)), ((nat_lit 0), (nat_lit 19600229636928180257)),
  ((nat_lit 0), (nat_lit 295220526831716339745)), ((nat_lit 0), (nat_lit 18519365726073065505)),
  ((nat_lit 0), (nat_lit 1225543156970299697)), ((nat_lit 0), (nat_lit 295152972833295962130)),
  ((nat_lit 0), (nat_lit 18451811727652687890)), ((nat_lit 0), (nat_lit 77125247694807330)),
  ((nat_lit 16777216), (nat_lit 296300826757278269712)), ((nat_lit 16777216), (nat_lit
  591448733109443494160)), ((nat_lit 16777216), (nat_lit 19599665651634995472)), ((nat_lit
  16777216), (nat_lit 314747572003800219920)), ((nat_lit 16777216), (nat_lit
  38046410898156945680)), ((nat_lit 16777216), (nat_lit 297453749434697454112)), ((nat_lit
  16777216), (nat_lit 20752588329054179872)), ((nat_lit 16777216), (nat_lit
  295219962846423154960)), ((nat_lit 16777216), (nat_lit 590367869198588379408)), ((nat_lit
  16777216), (nat_lit 18518801740779880720)), ((nat_lit 16777216), (nat_lit
  313666708092945105168)), ((nat_lit 16777216), (nat_lit 36965546987301830928)), ((nat_lit
  16777216), (nat_lit 1224979171677114912)), ((nat_lit 16777216), (nat_lit
  296372885523842339360)), ((nat_lit 16777216), (nat_lit 19671724418199065120)), ((nat_lit
  16777216), (nat_lit 2377901849096299312)), ((nat_lit 16777216), (nat_lit
  295292021612987224608)), ((nat_lit 16777216), (nat_lit 18590860507343950368)), ((nat_lit
  16777216), (nat_lit 1297037938241184560)), ((nat_lit 16777216), (nat_lit
  295152408848002777345)), ((nat_lit 16777216), (nat_lit 590300315200168001793)), ((nat_lit
  16777216), (nat_lit 18451247742359503105)), ((nat_lit 16777216), (nat_lit
  313599154094524727553)), ((nat_lit 16777216), (nat_lit 36897992988881453313)), ((nat_lit
  16777216), (nat_lit 1157425173256737297)), ((nat_lit 16777216), (nat_lit
  296305331525421961745)), ((nat_lit 16777216), (nat_lit 19604170419778687505)), ((nat_lit
  16777216), (nat_lit 2310347850675921697)), ((nat_lit 16777216), (nat_lit 76561262401622545)),
  ((nat_lit 16777216), (nat_lit 295224467614566846993)), ((nat_lit 16777216), (nat_lit
  18523306508923572753)), ((nat_lit 16777216), (nat_lit 1229483939820806945)), ((nat_lit
  16777216), (nat_lit 148620028965692193)), ((nat_lit 16777216), (nat_lit 295156913616146469378)),
  ((nat_lit 16777216), (nat_lit 18455752510503195138)), ((nat_lit 16777216), (nat_lit
  1161929941400429330)), ((nat_lit 16777216), (nat_lit 81066030545314578)), ((nat_lit 16777216),
  (nat_lit 295148186658911879185)), ((nat_lit 16777216), (nat_lit 590296093011077103633)),
  ((nat_lit 16777216), (nat_lit 18447025553268604945)), ((nat_lit 16777216), (nat_lit
  313594931905433829393)), ((nat_lit 16777216), (nat_lit 36893770799790555153)), ((nat_lit
  16777216), (nat_lit 1153202984165839137)), ((nat_lit 16777216), (nat_lit
  296301109336331063585)), ((nat_lit 16777216), (nat_lit 19599948230687789345)), ((nat_lit
  16777216), (nat_lit 2306125661585023537)), ((nat_lit 16777216), (nat_lit 72339073310724385)),
  ((nat_lit 16777216), (nat_lit 295220245425475948833)), ((nat_lit 16777216), (nat_lit
  18519084319832674593)), ((nat_lit 16777216), (nat_lit 1225261750729908785)), ((nat_lit
  16777216), (nat_lit 144397839874794033)), ((nat_lit 16777216), (nat_lit 4785074890346770)),
  ((nat_lit 16777216), (nat_lit 295152691427055571218)), ((nat_lit 16777216), (nat_lit
  18451530321412296978)), ((nat_lit 16777216), (nat_lit 1157707752309531170)), ((nat_lit
  16777216), (nat_lit 76843841454416418)), ((nat_lit 16777216), (nat_lit 9289843034038803)),
  ((nat_lit 16777216), (nat_lit 295148469237964673058)), ((nat_lit 16777216), (nat_lit
  18447308132321398818)), ((nat_lit 16777216), (nat_lit 1153485563218633010)), ((nat_lit
  16777216), (nat_lit 72621652363518258)), ((nat_lit 16777216), (nat_lit 5067653943140643)),
  ((nat_lit 33554432), (nat_lit 295147905252671488273)), ((nat_lit 33554432), (nat_lit
  590295811604836712721)), ((nat_lit 33554432), (nat_lit 18446744147028214033)), ((nat_lit
  33554432), (nat_lit 313594650499193438481)), ((nat_lit 33554432), (nat_lit
  36893489393550164241)), ((nat_lit 33554432), (nat_lit 1152921577925448225)), ((nat_lit
  33554432), (nat_lit 296300827930090672673)), ((nat_lit 33554432), (nat_lit
  19599666824447398433)), ((nat_lit 33554432), (nat_lit 2305844255344632625)), ((nat_lit
  33554432), (nat_lit 72057667070333473)), ((nat_lit 33554432), (nat_lit 295219964019235557921)),
  ((nat_lit 33554432), (nat_lit 18518802913592283681)), ((nat_lit 33554432), (nat_lit
  1224980344489517873)), ((nat_lit 33554432), (nat_lit 144116433634403121)), ((nat_lit 33554432),
  (nat_lit 4503668649955858)), ((nat_lit 33554432), (nat_lit 295152410020815180306)), ((nat_lit
  33554432), (nat_lit 18451248915171906066)), ((nat_lit 33554432), (nat_lit 1157426346069140258)),
  ((nat_lit 33554432), (nat_lit 76562435214025506)), ((nat_lit 33554432), (nat_lit
  9008436793647891)), ((nat_lit 33554432), (nat_lit 281479559057698)), ((nat_lit 33554432),
  (nat_lit 295148187831724282146)), ((nat_lit 33554432), (nat_lit 18447026726081007906)),
  ((nat_lit 33554432), (nat_lit 1153204156978242098)), ((nat_lit 33554432), (nat_lit
  72340246123127346)), ((nat_lit 33554432), (nat_lit 4786247702749731)), ((nat_lit 33554432),
  (nat_lit 564058611851571)), ((nat_lit 50331648), (nat_lit 73318666786)), ((nat_lit 50331648),
  (nat_lit 295147906425483891234))]
/-- The packed raises of the exponents of numerators. -/
def Et59 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 296300826757278269712)), ((nat_lit
  16777216), (nat_lit
  591448733109443494160)), ((nat_lit 16777216), (nat_lit 19599665651634995472)), ((nat_lit
  16777216), (nat_lit 314747572003800219920)), ((nat_lit 16777216), (nat_lit
  38046410898156945680)), ((nat_lit 16777216), (nat_lit 297453749434697454112)), ((nat_lit
  16777216), (nat_lit 20752588329054179872)), ((nat_lit 16777216), (nat_lit
  295219962846423154960)), ((nat_lit 16777216), (nat_lit 590367869198588379408)), ((nat_lit
  16777216), (nat_lit 18518801740779880720)), ((nat_lit 16777216), (nat_lit
  313666708092945105168)), ((nat_lit 16777216), (nat_lit 36965546987301830928)), ((nat_lit
  16777216), (nat_lit 1224979171677114912)), ((nat_lit 16777216), (nat_lit
  296372885523842339360)), ((nat_lit 16777216), (nat_lit 19671724418199065120)), ((nat_lit
  16777216), (nat_lit 2377901849096299312)), ((nat_lit 16777216), (nat_lit
  295292021612987224608)), ((nat_lit 16777216), (nat_lit 18590860507343950368)), ((nat_lit
  16777216), (nat_lit 1297037938241184560)), ((nat_lit 16777216), (nat_lit
  295152408848002777345)), ((nat_lit 16777216), (nat_lit 590300315200168001793)), ((nat_lit
  16777216), (nat_lit 18451247742359503105)), ((nat_lit 16777216), (nat_lit
  313599154094524727553)), ((nat_lit 16777216), (nat_lit 36897992988881453313)), ((nat_lit
  16777216), (nat_lit 1157425173256737297)), ((nat_lit 16777216), (nat_lit
  296305331525421961745)), ((nat_lit 16777216), (nat_lit 19604170419778687505)), ((nat_lit
  16777216), (nat_lit 2310347850675921697)), ((nat_lit 16777216), (nat_lit 76561262401622545)),
  ((nat_lit 16777216), (nat_lit 295224467614566846993)), ((nat_lit 16777216), (nat_lit
  18523306508923572753)), ((nat_lit 16777216), (nat_lit 1229483939820806945)), ((nat_lit
  16777216), (nat_lit 148620028965692193)), ((nat_lit 16777216), (nat_lit 295156913616146469378)),
  ((nat_lit 16777216), (nat_lit 18455752510503195138)), ((nat_lit 16777216), (nat_lit
  1161929941400429330)), ((nat_lit 16777216), (nat_lit 81066030545314578)), ((nat_lit 16777216),
  (nat_lit 295148186658911879185)), ((nat_lit 16777216), (nat_lit 590296093011077103633)),
  ((nat_lit 16777216), (nat_lit 18447025553268604945)), ((nat_lit 16777216), (nat_lit
  313594931905433829393)), ((nat_lit 16777216), (nat_lit 36893770799790555153)), ((nat_lit
  16777216), (nat_lit 1153202984165839137)), ((nat_lit 16777216), (nat_lit
  296301109336331063585)), ((nat_lit 16777216), (nat_lit 19599948230687789345)), ((nat_lit
  16777216), (nat_lit 2306125661585023537)), ((nat_lit 16777216), (nat_lit 72339073310724385)),
  ((nat_lit 16777216), (nat_lit 295220245425475948833)), ((nat_lit 16777216), (nat_lit
  18519084319832674593)), ((nat_lit 16777216), (nat_lit 1225261750729908785)), ((nat_lit
  16777216), (nat_lit 144397839874794033)), ((nat_lit 16777216), (nat_lit 4785074890346770)),
  ((nat_lit 16777216), (nat_lit 295152691427055571218)), ((nat_lit 16777216), (nat_lit
  18451530321412296978)), ((nat_lit 16777216), (nat_lit 1157707752309531170)), ((nat_lit
  16777216), (nat_lit 76843841454416418)), ((nat_lit 16777216), (nat_lit 9289843034038803)),
  ((nat_lit 16777216), (nat_lit 295148469237964673058)), ((nat_lit 16777216), (nat_lit
  18447308132321398818)), ((nat_lit 16777216), (nat_lit 1153485563218633010)), ((nat_lit
  16777216), (nat_lit 72621652363518258)), ((nat_lit 16777216), (nat_lit 5067653943140643)),
  ((nat_lit 33554432), (nat_lit 295147905252671488273)), ((nat_lit 33554432), (nat_lit
  590295811604836712721)), ((nat_lit 33554432), (nat_lit 18446744147028214033)), ((nat_lit
  33554432), (nat_lit 313594650499193438481)), ((nat_lit 33554432), (nat_lit
  36893489393550164241)), ((nat_lit 33554432), (nat_lit 1152921577925448225)), ((nat_lit
  33554432), (nat_lit 296300827930090672673)), ((nat_lit 33554432), (nat_lit
  19599666824447398433)), ((nat_lit 33554432), (nat_lit 2305844255344632625)), ((nat_lit
  33554432), (nat_lit 72057667070333473)), ((nat_lit 33554432), (nat_lit 295219964019235557921)),
  ((nat_lit 33554432), (nat_lit 18518802913592283681)), ((nat_lit 33554432), (nat_lit
  1224980344489517873)), ((nat_lit 33554432), (nat_lit 144116433634403121)), ((nat_lit 33554432),
  (nat_lit 4503668649955858)), ((nat_lit 33554432), (nat_lit 295152410020815180306)), ((nat_lit
  33554432), (nat_lit 18451248915171906066)), ((nat_lit 33554432), (nat_lit 1157426346069140258)),
  ((nat_lit 33554432), (nat_lit 76562435214025506)), ((nat_lit 33554432), (nat_lit
  9008436793647891)), ((nat_lit 33554432), (nat_lit 281479559057698)), ((nat_lit 33554432),
  (nat_lit 295148187831724282146)), ((nat_lit 33554432), (nat_lit 18447026726081007906)),
  ((nat_lit 33554432), (nat_lit 1153204156978242098)), ((nat_lit 33554432), (nat_lit
  72340246123127346)), ((nat_lit 33554432), (nat_lit 4786247702749731)), ((nat_lit 33554432),
  (nat_lit 564058611851571)), ((nat_lit 50331648), (nat_lit 73318666786)), ((nat_lit 50331648),
  (nat_lit 295147906425483891234))]
/-- The rows as pairs of natural numbers. -/
def V59 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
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
def C59 : Cols := ⟨[(nat_lit 1496577676626844586943767943818141985060673055358976), (nat_lit
  1461501637330901621398359949384455952654063894528), (nat_lit
  1427247692704663075733402637622427036077261824), (nat_lit
  1393796573611358621461468819305399875273728), (nat_lit
  1361128170878427761595850621097685811201), (nat_lit 1327931189222092500638437180467840001),
  (nat_lit 5188491428433850393046257075485695), (nat_lit 1268889750375080065623288448001)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 295147906352165224448), (nat_lit 18446745246521950208), (nat_lit
  1152922677419184400), (nat_lit 72058766564069648), (nat_lit 4504768143692033), (nat_lit
  282579052793873), (nat_lit 0), (nat_lit 1172812402961)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3445118542097), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
