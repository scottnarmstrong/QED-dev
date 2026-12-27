/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 57 to 57 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 57: 6 lines -/

/-- The exponents of the class 57. -/
noncomputable def A57 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit 4609),
  (nat_lit 4624), (nat_lit 8449), (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit
  65808), (nat_lit 65809), (nat_lit 65824), (nat_lit 66049), (nat_lit 66064), (nat_lit 69888),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 70144), (nat_lit 73984), (nat_lit 131329), (nat_lit
  131344), (nat_lit 135424), (nat_lit 1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit
  1052689), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit
  1053184), (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit
  1114114), (nat_lit 1114128), (nat_lit 1114129), (nat_lit 1114144), (nat_lit 1114368), (nat_lit
  1114369), (nat_lit 1114384), (nat_lit 1114624), (nat_lit 1118208), (nat_lit 1118209), (nat_lit
  1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664), (nat_lit
  1179904), (nat_lit 1183744), (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2101504), (nat_lit
  2162689), (nat_lit 2162704), (nat_lit 2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 57 with the total power of the variables off the face, packed. -/
def tE57 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) (.node .leaf (nat_lit 4369)
  (nat_lit 0) .leaf)) (nat_lit 4384) (nat_lit 0) (.node (.node .leaf (nat_lit 4609) (nat_lit 0)
  .leaf) (nat_lit 4624) (nat_lit 0) (.node .leaf (nat_lit 8449) (nat_lit 0) .leaf))) (nat_lit
  8464) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf) (nat_lit
  65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65809) (nat_lit 0)
  .leaf)) (nat_lit 65824) (nat_lit 0) (.node (.node .leaf (nat_lit 66049) (nat_lit 0) .leaf)
  (nat_lit 66064) (nat_lit 0) (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf)))) (nat_lit 69889)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit
  70144) (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) (.node .leaf (nat_lit 131329) (nat_lit 0)
  .leaf)) (nat_lit 131344) (nat_lit 0) (.node (.node .leaf (nat_lit 135424) (nat_lit 0) .leaf)
  (nat_lit 1052673) (nat_lit 0) (.node .leaf (nat_lit 1052674) (nat_lit 0) .leaf))) (nat_lit
  1052688) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1052689) (nat_lit 0) .leaf)
  (nat_lit 1052704) (nat_lit 0) .leaf) (nat_lit 1052928) (nat_lit 0) (.node .leaf (nat_lit
  1052929) (nat_lit 0) .leaf)) (nat_lit 1052944) (nat_lit 0) (.node (.node .leaf (nat_lit 1053184)
  (nat_lit 0) .leaf) (nat_lit 1056769) (nat_lit 0) (.node .leaf (nat_lit 1056784) (nat_lit 0)
  .leaf))))) (nat_lit 1057024) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114114) (nat_lit 0) .leaf) (nat_lit 1114128)
  (nat_lit 0) (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf)) (nat_lit 1114144) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369) (nat_lit 0) (.node
  .leaf (nat_lit 1114384) (nat_lit 0) .leaf))) (nat_lit 1114624) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit
  1118224) (nat_lit 0) (.node .leaf (nat_lit 1118464) (nat_lit 0) .leaf)) (nat_lit 1122304)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit
  0) (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf)))) (nat_lit 1183744) (nat_lit 0) (.node
  (.node (.node (.node (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264)
  (nat_lit 0) .leaf) (nat_lit 2101504) (nat_lit 0) (.node .leaf (nat_lit 2162689) (nat_lit 0)
  .leaf)) (nat_lit 2162704) (nat_lit 0) (.node (.node .leaf (nat_lit 2162944) (nat_lit 0) .leaf)
  (nat_lit 2166784) (nat_lit 0) (.node .leaf (nat_lit 16777473) (nat_lit 0) .leaf))) (nat_lit
  16777474) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16777488) (nat_lit 0) .leaf)
  (nat_lit 16777489) (nat_lit 0) .leaf) (nat_lit 16777504) (nat_lit 0) (.node .leaf (nat_lit
  16777729) (nat_lit 0) .leaf)) (nat_lit 16777744) (nat_lit 0) (.node (.node .leaf (nat_lit
  16781313) (nat_lit 0) .leaf) (nat_lit 16781314) (nat_lit 0) (.node .leaf (nat_lit 16781328)
  (nat_lit 0) .leaf)))))) (nat_lit 16781329) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 16781344) (nat_lit 0) .leaf) (nat_lit 16781568) (nat_lit 0) .leaf)
  (nat_lit 16781569) (nat_lit 0) (.node .leaf (nat_lit 16781584) (nat_lit 0) .leaf)) (nat_lit
  16781824) (nat_lit 0) (.node (.node .leaf (nat_lit 16785409) (nat_lit 0) .leaf) (nat_lit
  16785424) (nat_lit 0) (.node .leaf (nat_lit 16785664) (nat_lit 0) .leaf))) (nat_lit 16842753)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16842754) (nat_lit 0) .leaf) (nat_lit
  16842768) (nat_lit 0) .leaf) (nat_lit 16842769) (nat_lit 0) (.node .leaf (nat_lit 16842784)
  (nat_lit 0) .leaf)) (nat_lit 16843008) (nat_lit 0) (.node (.node .leaf (nat_lit 16843009)
  (nat_lit 0) .leaf) (nat_lit 16843024) (nat_lit 0) (.node .leaf (nat_lit 16843264) (nat_lit 0)
  .leaf)))) (nat_lit 16846848) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  16846849) (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit
  0) (.node .leaf (nat_lit 16850944) (nat_lit 0) .leaf)) (nat_lit 16908289) (nat_lit 0) (.node
  (.node .leaf (nat_lit 16908304) (nat_lit 0) .leaf) (nat_lit 16908544) (nat_lit 0) (.node .leaf
  (nat_lit 16912384) (nat_lit 0) .leaf))) (nat_lit 17825793) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 17825794) (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0) .leaf)
  (nat_lit 17825809) (nat_lit 0) (.node .leaf (nat_lit 17825824) (nat_lit 0) .leaf)) (nat_lit
  17826048) (nat_lit 0) (.node (.node .leaf (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit
  17826064) (nat_lit 0) (.node .leaf (nat_lit 17826304) (nat_lit 0) .leaf))))) (nat_lit 17829888)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17829889) (nat_lit 0)
  .leaf) (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit 17830144) (nat_lit 0) (.node .leaf
  (nat_lit 17833984) (nat_lit 0) .leaf)) (nat_lit 17891328) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17891329) (nat_lit 0) .leaf) (nat_lit 17891344) (nat_lit 0) (.node .leaf (nat_lit
  17891584) (nat_lit 0) .leaf))) (nat_lit 17895424) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 17956864) (nat_lit 0) .leaf) (nat_lit 18874369) (nat_lit 0) .leaf) (nat_lit 18874384)
  (nat_lit 0) (.node .leaf (nat_lit 18874624) (nat_lit 0) .leaf)) (nat_lit 18878464) (nat_lit 0)
  (.node (.node .leaf (nat_lit 18939904) (nat_lit 0) .leaf) (nat_lit 33554433) (nat_lit 0) (.node
  .leaf (nat_lit 33554434) (nat_lit 0) .leaf)))) (nat_lit 33554448) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 33554449) (nat_lit 0) .leaf) (nat_lit 33554464) (nat_lit 0)
  .leaf) (nat_lit 33554688) (nat_lit 0) (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf))
  (nat_lit 33554704) (nat_lit 0) (.node (.node .leaf (nat_lit 33554944) (nat_lit 0) .leaf)
  (nat_lit 33558528) (nat_lit 0) (.node .leaf (nat_lit 33558529) (nat_lit 0) .leaf))) (nat_lit
  33558544) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33558784) (nat_lit 0) .leaf) (nat_lit
  33562624) (nat_lit 0) (.node .leaf (nat_lit 34603008) (nat_lit 0) .leaf)) (nat_lit 34603009)
  (nat_lit 0) (.node (.node .leaf (nat_lit 34603024) (nat_lit 0) .leaf) (nat_lit 34607104)
  (nat_lit 0) (.node .leaf (nat_lit 35651584) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E57 : List (List ℕ) := (keysK tE57).map (digsK 7)
/-- The rows of the class 57, with the losses. -/
def U57 : List (List ℤ) := [[0, 0, 0, 1, 1, 0, -1, 1], [0, 0, 1, 0, 0, 1, -1, 1], [1, 1, 0, 0, 1,
  1, -1, 1], [1, 1, 0, 1,
  0, 1, -1, 1], [1, 1, 0, 1, 1, 1, -2, 1], [1, 1, 1, 0, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, -2, 1],
  [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1,
  1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0,
  1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 57. -/
def S57 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 3, 1],
  [0, 0, 0, 0, 3, 0, 1], [0, 0, 0, 3, 0, 0,
  1], [0, 0, 3, 0, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1], [3, 0, 0, 0, 0, 0, 1]]), ([1, 1, 0, 1, 1, 1,
  -2, 1], [[0, 0, 1, 0, 0, 2, 1], [0, 0, 1, 0, 2, 0, 1], [0, 0, 1, 2, 0, 0, 1], [0, 0, 2, 0, 0, 2,
  1], [0, 0, 2, 0, 2, 0, 1], [0, 0, 2, 2, 0, 0, 1], [0, 2, 1, 0, 0, 0, 1], [0, 2, 2, 0, 0, 0, 1],
  [2, 0, 1, 0, 0, 0, 1], [2, 0, 2, 0, 0, 0, 1]]), ([1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 1, 0, 2,
  1], [0, 0, 0, 1, 2, 0, 1], [0, 0, 0, 2, 0, 2, 1], [0, 0, 0, 2, 2, 0, 1], [0, 0, 1, 1, 0, 1, 1],
  [0, 0, 1, 1, 1, 0, 1], [0, 1, 1, 1, 0, 0, 1], [0, 2, 0, 1, 0, 0, 1], [0, 2, 0, 2, 0, 0, 1], [1,
  0, 1, 1, 0, 0, 1], [2, 0, 0, 1, 0, 0, 1], [2, 0, 0, 2, 0, 0, 1]]), ([1, 1, 0, 0, 1, 1, -1, 1],
  [[0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 2, 1, 0, 1], [0, 0, 2, 1, 0, 1, 1], [0, 0, 2, 1, 1, 0, 1], [0,
  1, 1, 2, 0, 0, 1], [0, 1, 2, 1, 0, 0, 1], [1, 0, 1, 2, 0, 0, 1], [1, 0, 2, 1, 0, 0, 1]]), ([1,
  1, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 0, 3, 1], [0, 0, 0, 1, 3, 0, 1], [0, 0, 1, 0, 0, 3, 1], [0,
  0, 1, 0, 3, 0, 1], [0, 1, 0, 0, 0, 2, 1], [0, 1, 0, 0, 0, 3, 1], [0, 1, 0, 0, 2, 0, 1], [0, 1,
  0, 0, 3, 0, 1], [1, 0, 0, 0, 0, 2, 1], [1, 0, 0, 0, 0, 3, 1], [1, 0, 0, 0, 2, 0, 1], [1, 0, 0,
  0, 3, 0, 1]]), ([1, 1, 0, 1, 0, 1, -1, 1], [[0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 2, 1, 1], [0, 0,
  2, 0, 1, 1, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 2, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 1], [1, 0, 2,
  0, 1, 0, 1]]), ([1, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 2, 1], [0, 0,
  0, 2, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 2, 0, 1, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0,
  2, 0, 1, 1]]), ([1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 1, 2, 1, 1], [0, 0, 1, 1, 2, 0, 1], [0, 1,
  0, 0, 1, 1, 1], [0, 1, 0, 0, 2, 1, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 2, 0, 1], [0, 2, 0,
  0, 1, 0, 1], [0, 2, 0, 0, 2, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 2, 1, 1], [1, 0, 0, 1,
  1, 0, 1], [1, 0, 1, 0, 2, 0, 1], [2, 0, 0, 0, 1, 0, 1], [2, 0, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1,
  1, 0, -2, 1], [[0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 1,
  0, 2, 1], [0, 1, 1, 0, 0, 1, 1], [0, 2, 0, 0, 0, 1, 1], [0, 2, 0, 0, 0, 2, 1], [1, 0, 0, 0, 1,
  2, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 1, 0, 0, 1, 1], [2, 0, 0, 0, 0, 1, 1], [2, 0, 0, 0, 0, 2,
  1]]), ([0, 0, 0, 1, 1, 0, -1, 1], [[0, 3, 0, 0, 1, 0, 1], [0, 3, 0, 1, 0, 0, 1], [3, 0, 0, 0, 1,
  0, 1], [3, 0, 0, 1, 0, 0, 1]]), ([0, 0, 1, 0, 0, 1, -1, 1], [[0, 2, 0, 0, 1, 1, 1], [0, 2, 0, 1,
  0, 1, 1], [0, 2, 1, 0, 1, 0, 1], [0, 2, 1, 1, 0, 0, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 0, 1, 0,
  1, 1], [2, 0, 1, 0, 1, 0, 1], [2, 0, 1, 1, 0, 0, 1]])]
theorem ok57 : FacetFamily.Ok 6 (A57.map fun a => (a, 1)) U57 ![28, 28, 44, 44, 44, 44] 61 4 S57 :=
  by decide +kernel
/-- The facet family of the class 57. -/
noncomputable def F57 : FacetFamily 6 := FacetFamily.ofCheck (A57.map fun a => (a, 1)) U57 _ _ 4
  S57 ok57
/-- The packed raises of the exponents. -/
def As57 : List ℕ := [(nat_lit 296372884351549968384), (nat_lit 591520790703715197184), (nat_lit
  19671723245906694144), (nat_lit 314819629598071922944), (nat_lit 38118468492428648704), (nat_lit
  297525807028969148432), (nat_lit 20824645923325874192), (nat_lit 296444943118382473217),
  (nat_lit 19743782012739198977), (nat_lit 296305330352593830144), (nat_lit
  591453236704759058944), (nat_lit 19604169246950555904), (nat_lit 314752075599115784704),
  (nat_lit 38050914493472510464), (nat_lit 297458253030013010192), (nat_lit 20757091924369735952),
  (nat_lit 1229482767261106177), (nat_lit 296377389119426334977), (nat_lit 19676228013783060737),
  (nat_lit 2382405444680286225), (nat_lit 1301541534093611010), (nat_lit 296309835120470196737),
  (nat_lit 19608674014826922497), (nat_lit 1233987535137472770), (nat_lit 295220244252930941184),
  (nat_lit 590368150605096169984), (nat_lit 18519083147287666944), (nat_lit
  313666989499452895744), (nat_lit 36965828393809621504), (nat_lit 1225260578184892432), (nat_lit
  296373166930350121232), (nat_lit 19672005824706846992), (nat_lit 2378183255604072480), (nat_lit
  295292303019763446017), (nat_lit 18591141914120171777), (nat_lit 1297319345017397265), (nat_lit
  295152690253974802944), (nat_lit 590300596606140031744), (nat_lit 18451529148331528704),
  (nat_lit 313599435500496757504), (nat_lit 36898274394853483264), (nat_lit 1157706579228754192),
  (nat_lit 296305612931393982992), (nat_lit 19604451825750708752), (nat_lit 2310629256647934240),
  (nat_lit 76842668642078977), (nat_lit 295224749020807307777), (nat_lit 18523587915164033537),
  (nat_lit 1229765346061259025), (nat_lit 148901435474583810), (nat_lit 295157195021851169537),
  (nat_lit 18456033916207895297), (nat_lit 1162211347105120785), (nat_lit 81347436518445570),
  (nat_lit 295220526831731094032), (nat_lit 18519365726087819792), (nat_lit 1225543156985045280),
  (nat_lit 295152972832774955792), (nat_lit 18451811727131681552), (nat_lit 1157989158028907040),
  (nat_lit 77125247442231825)]
/-- The packed raises of all exponents. -/
def Es57 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 296372884351549968384)), ((nat_lit 0), (nat_lit
  591520790703715197184)),
  ((nat_lit 0), (nat_lit 19671723245906694144)), ((nat_lit 0), (nat_lit 314819629598071922944)),
  ((nat_lit 0), (nat_lit 38118468492428648704)), ((nat_lit 0), (nat_lit 297525807028969148432)),
  ((nat_lit 0), (nat_lit 20824645923325874192)), ((nat_lit 0), (nat_lit 296444943118382473217)),
  ((nat_lit 0), (nat_lit 19743782012739198977)), ((nat_lit 0), (nat_lit 296305330352593830144)),
  ((nat_lit 0), (nat_lit 591453236704759058944)), ((nat_lit 0), (nat_lit 19604169246950555904)),
  ((nat_lit 0), (nat_lit 314752075599115784704)), ((nat_lit 0), (nat_lit 38050914493472510464)),
  ((nat_lit 0), (nat_lit 297458253030013010192)), ((nat_lit 0), (nat_lit 20757091924369735952)),
  ((nat_lit 0), (nat_lit 1229482767261106177)), ((nat_lit 0), (nat_lit 296377389119426334977)),
  ((nat_lit 0), (nat_lit 19676228013783060737)), ((nat_lit 0), (nat_lit 2382405444680286225)),
  ((nat_lit 0), (nat_lit 1301541534093611010)), ((nat_lit 0), (nat_lit 296309835120470196737)),
  ((nat_lit 0), (nat_lit 19608674014826922497)), ((nat_lit 0), (nat_lit 1233987535137472770)),
  ((nat_lit 0), (nat_lit 295220244252930941184)), ((nat_lit 0), (nat_lit 590368150605096169984)),
  ((nat_lit 0), (nat_lit 18519083147287666944)), ((nat_lit 0), (nat_lit 313666989499452895744)),
  ((nat_lit 0), (nat_lit 36965828393809621504)), ((nat_lit 0), (nat_lit 1225260578184892432)),
  ((nat_lit 0), (nat_lit 296373166930350121232)), ((nat_lit 0), (nat_lit 19672005824706846992)),
  ((nat_lit 0), (nat_lit 2378183255604072480)), ((nat_lit 0), (nat_lit 295292303019763446017)),
  ((nat_lit 0), (nat_lit 18591141914120171777)), ((nat_lit 0), (nat_lit 1297319345017397265)),
  ((nat_lit 0), (nat_lit 295152690253974802944)), ((nat_lit 0), (nat_lit 590300596606140031744)),
  ((nat_lit 0), (nat_lit 18451529148331528704)), ((nat_lit 0), (nat_lit 313599435500496757504)),
  ((nat_lit 0), (nat_lit 36898274394853483264)), ((nat_lit 0), (nat_lit 1157706579228754192)),
  ((nat_lit 0), (nat_lit 296305612931393982992)), ((nat_lit 0), (nat_lit 19604451825750708752)),
  ((nat_lit 0), (nat_lit 2310629256647934240)), ((nat_lit 0), (nat_lit 76842668642078977)),
  ((nat_lit 0), (nat_lit 295224749020807307777)), ((nat_lit 0), (nat_lit 18523587915164033537)),
  ((nat_lit 0), (nat_lit 1229765346061259025)), ((nat_lit 0), (nat_lit 148901435474583810)),
  ((nat_lit 0), (nat_lit 295157195021851169537)), ((nat_lit 0), (nat_lit 18456033916207895297)),
  ((nat_lit 0), (nat_lit 1162211347105120785)), ((nat_lit 0), (nat_lit 81347436518445570)),
  ((nat_lit 0), (nat_lit 295220526831731094032)), ((nat_lit 0), (nat_lit 18519365726087819792)),
  ((nat_lit 0), (nat_lit 1225543156985045280)), ((nat_lit 0), (nat_lit 295152972832774955792)),
  ((nat_lit 0), (nat_lit 18451811727131681552)), ((nat_lit 0), (nat_lit 1157989158028907040)),
  ((nat_lit 0), (nat_lit 77125247442231825)), ((nat_lit 16777216), (nat_lit
  296300826757529866512)), ((nat_lit 16777216), (nat_lit 591448733109695095312)), ((nat_lit
  16777216), (nat_lit 19599665651886592272)), ((nat_lit 16777216), (nat_lit
  314747572004051821072)), ((nat_lit 16777216), (nat_lit 38046410898408546832)), ((nat_lit
  16777216), (nat_lit 297453749434949046560)), ((nat_lit 16777216), (nat_lit
  20752588329305772320)), ((nat_lit 16777216), (nat_lit 295219962846943191297)), ((nat_lit
  16777216), (nat_lit 590367869199108420097)), ((nat_lit 16777216), (nat_lit
  18518801741299917057)), ((nat_lit 16777216), (nat_lit 313666708093465145857)), ((nat_lit
  16777216), (nat_lit 36965546987821871617)), ((nat_lit 16777216), (nat_lit 1224979172197142545)),
  ((nat_lit 16777216), (nat_lit 296372885524362371345)), ((nat_lit 16777216), (nat_lit
  19671724418719097105)), ((nat_lit 16777216), (nat_lit 2377901849616322593)), ((nat_lit
  16777216), (nat_lit 295292021613775696130)), ((nat_lit 16777216), (nat_lit
  18590860508132421890)), ((nat_lit 16777216), (nat_lit 1297037939029647378)), ((nat_lit
  16777216), (nat_lit 295152408847987053057)), ((nat_lit 16777216), (nat_lit
  590300315200152281857)), ((nat_lit 16777216), (nat_lit 18451247742343778817)), ((nat_lit
  16777216), (nat_lit 313599154094509007617)), ((nat_lit 16777216), (nat_lit
  36897992988865733377)), ((nat_lit 16777216), (nat_lit 1157425173241004305)), ((nat_lit
  16777216), (nat_lit 296305331525406233105)), ((nat_lit 16777216), (nat_lit
  19604170419762958865)), ((nat_lit 16777216), (nat_lit 2310347850660184353)), ((nat_lit
  16777216), (nat_lit 76561262654329090)), ((nat_lit 16777216), (nat_lit 295224467614819557890)),
  ((nat_lit 16777216), (nat_lit 18523306509176283650)), ((nat_lit 16777216), (nat_lit
  1229483940073509138)), ((nat_lit 16777216), (nat_lit 148620029486833923)), ((nat_lit 16777216),
  (nat_lit 295156913615863419650)), ((nat_lit 16777216), (nat_lit 18455752510220145410)),
  ((nat_lit 16777216), (nat_lit 1161929941117370898)), ((nat_lit 16777216), (nat_lit
  81066030530695683)), ((nat_lit 16777216), (nat_lit 295148186658910839312)), ((nat_lit 16777216),
  (nat_lit 590296093011076068112)), ((nat_lit 16777216), (nat_lit 18447025553267565072)),
  ((nat_lit 16777216), (nat_lit 313594931905432793872)), ((nat_lit 16777216), (nat_lit
  36893770799789519632)), ((nat_lit 16777216), (nat_lit 1153202984164790560)), ((nat_lit
  16777216), (nat_lit 296301109336330019360)), ((nat_lit 16777216), (nat_lit
  19599948230686745120)), ((nat_lit 16777216), (nat_lit 2306125661583970608)), ((nat_lit
  16777216), (nat_lit 72339073578115345)), ((nat_lit 16777216), (nat_lit 295220245425743344145)),
  ((nat_lit 16777216), (nat_lit 18519084320100069905)), ((nat_lit 16777216), (nat_lit
  1225261750997295393)), ((nat_lit 16777216), (nat_lit 144397840410620178)), ((nat_lit 16777216),
  (nat_lit 4785074621977105)), ((nat_lit 16777216), (nat_lit 295152691426787205905)), ((nat_lit
  16777216), (nat_lit 18451530321143931665)), ((nat_lit 16777216), (nat_lit 1157707752041157153)),
  ((nat_lit 16777216), (nat_lit 76843841454481938)), ((nat_lit 16777216), (nat_lit
  9289842498343698)), ((nat_lit 16777216), (nat_lit 295148469237710992160)), ((nat_lit 16777216),
  (nat_lit 18447308132067717920)), ((nat_lit 16777216), (nat_lit 1153485562964943408)), ((nat_lit
  16777216), (nat_lit 72621652378268193)), ((nat_lit 16777216), (nat_lit 5067653422129953)),
  ((nat_lit 33554432), (nat_lit 295147905252923089425)), ((nat_lit 33554432), (nat_lit
  590295811605088318225)), ((nat_lit 33554432), (nat_lit 18446744147279815185)), ((nat_lit
  33554432), (nat_lit 313594650499445043985)), ((nat_lit 33554432), (nat_lit
  36893489393801769745)), ((nat_lit 33554432), (nat_lit 1152921578177040673)), ((nat_lit
  33554432), (nat_lit 296300827930342269473)), ((nat_lit 33554432), (nat_lit
  19599666824698995233)), ((nat_lit 33554432), (nat_lit 2305844255596220721)), ((nat_lit
  33554432), (nat_lit 72057667590365458)), ((nat_lit 33554432), (nat_lit 295219964019755594258)),
  ((nat_lit 33554432), (nat_lit 18518802914112320018)), ((nat_lit 33554432), (nat_lit
  1224980345009545506)), ((nat_lit 33554432), (nat_lit 144116434422870291)), ((nat_lit 33554432),
  (nat_lit 281479558013473)), ((nat_lit 33554432), (nat_lit 295148187831723242273)), ((nat_lit
  33554432), (nat_lit 18447026726079968033)), ((nat_lit 33554432), (nat_lit 72340246390518306)),
  ((nat_lit 33554432), (nat_lit 564058358166321))]
/-- The packed raises of the exponents of numerators. -/
def Et57 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 296300826757529866512)), ((nat_lit
  16777216), (nat_lit
  591448733109695095312)), ((nat_lit 16777216), (nat_lit 19599665651886592272)), ((nat_lit
  16777216), (nat_lit 314747572004051821072)), ((nat_lit 16777216), (nat_lit
  38046410898408546832)), ((nat_lit 16777216), (nat_lit 297453749434949046560)), ((nat_lit
  16777216), (nat_lit 20752588329305772320)), ((nat_lit 16777216), (nat_lit
  295219962846943191297)), ((nat_lit 16777216), (nat_lit 590367869199108420097)), ((nat_lit
  16777216), (nat_lit 18518801741299917057)), ((nat_lit 16777216), (nat_lit
  313666708093465145857)), ((nat_lit 16777216), (nat_lit 36965546987821871617)), ((nat_lit
  16777216), (nat_lit 1224979172197142545)), ((nat_lit 16777216), (nat_lit
  296372885524362371345)), ((nat_lit 16777216), (nat_lit 19671724418719097105)), ((nat_lit
  16777216), (nat_lit 2377901849616322593)), ((nat_lit 16777216), (nat_lit
  295292021613775696130)), ((nat_lit 16777216), (nat_lit 18590860508132421890)), ((nat_lit
  16777216), (nat_lit 1297037939029647378)), ((nat_lit 16777216), (nat_lit
  295152408847987053057)), ((nat_lit 16777216), (nat_lit 590300315200152281857)), ((nat_lit
  16777216), (nat_lit 18451247742343778817)), ((nat_lit 16777216), (nat_lit
  313599154094509007617)), ((nat_lit 16777216), (nat_lit 36897992988865733377)), ((nat_lit
  16777216), (nat_lit 1157425173241004305)), ((nat_lit 16777216), (nat_lit
  296305331525406233105)), ((nat_lit 16777216), (nat_lit 19604170419762958865)), ((nat_lit
  16777216), (nat_lit 2310347850660184353)), ((nat_lit 16777216), (nat_lit 76561262654329090)),
  ((nat_lit 16777216), (nat_lit 295224467614819557890)), ((nat_lit 16777216), (nat_lit
  18523306509176283650)), ((nat_lit 16777216), (nat_lit 1229483940073509138)), ((nat_lit
  16777216), (nat_lit 148620029486833923)), ((nat_lit 16777216), (nat_lit 295156913615863419650)),
  ((nat_lit 16777216), (nat_lit 18455752510220145410)), ((nat_lit 16777216), (nat_lit
  1161929941117370898)), ((nat_lit 16777216), (nat_lit 81066030530695683)), ((nat_lit 16777216),
  (nat_lit 295148186658910839312)), ((nat_lit 16777216), (nat_lit 590296093011076068112)),
  ((nat_lit 16777216), (nat_lit 18447025553267565072)), ((nat_lit 16777216), (nat_lit
  313594931905432793872)), ((nat_lit 16777216), (nat_lit 36893770799789519632)), ((nat_lit
  16777216), (nat_lit 1153202984164790560)), ((nat_lit 16777216), (nat_lit
  296301109336330019360)), ((nat_lit 16777216), (nat_lit 19599948230686745120)), ((nat_lit
  16777216), (nat_lit 2306125661583970608)), ((nat_lit 16777216), (nat_lit 72339073578115345)),
  ((nat_lit 16777216), (nat_lit 295220245425743344145)), ((nat_lit 16777216), (nat_lit
  18519084320100069905)), ((nat_lit 16777216), (nat_lit 1225261750997295393)), ((nat_lit
  16777216), (nat_lit 144397840410620178)), ((nat_lit 16777216), (nat_lit 4785074621977105)),
  ((nat_lit 16777216), (nat_lit 295152691426787205905)), ((nat_lit 16777216), (nat_lit
  18451530321143931665)), ((nat_lit 16777216), (nat_lit 1157707752041157153)), ((nat_lit
  16777216), (nat_lit 76843841454481938)), ((nat_lit 16777216), (nat_lit 9289842498343698)),
  ((nat_lit 16777216), (nat_lit 295148469237710992160)), ((nat_lit 16777216), (nat_lit
  18447308132067717920)), ((nat_lit 16777216), (nat_lit 1153485562964943408)), ((nat_lit
  16777216), (nat_lit 72621652378268193)), ((nat_lit 16777216), (nat_lit 5067653422129953)),
  ((nat_lit 33554432), (nat_lit 295147905252923089425)), ((nat_lit 33554432), (nat_lit
  590295811605088318225)), ((nat_lit 33554432), (nat_lit 18446744147279815185)), ((nat_lit
  33554432), (nat_lit 313594650499445043985)), ((nat_lit 33554432), (nat_lit
  36893489393801769745)), ((nat_lit 33554432), (nat_lit 1152921578177040673)), ((nat_lit
  33554432), (nat_lit 296300827930342269473)), ((nat_lit 33554432), (nat_lit
  19599666824698995233)), ((nat_lit 33554432), (nat_lit 2305844255596220721)), ((nat_lit
  33554432), (nat_lit 72057667590365458)), ((nat_lit 33554432), (nat_lit 295219964019755594258)),
  ((nat_lit 33554432), (nat_lit 18518802914112320018)), ((nat_lit 33554432), (nat_lit
  1224980345009545506)), ((nat_lit 33554432), (nat_lit 144116434422870291)), ((nat_lit 33554432),
  (nat_lit 281479558013473)), ((nat_lit 33554432), (nat_lit 295148187831723242273)), ((nat_lit
  33554432), (nat_lit 18447026726079968033)), ((nat_lit 33554432), (nat_lit 72340246390518306)),
  ((nat_lit 33554432), (nat_lit 564058358166321))]
/-- The rows as pairs of natural numbers. -/
def V57 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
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
def C57 : Cols := ⟨[(nat_lit 1496577676626844586943767943818141985060674130149376), (nat_lit
  1461501637330901621398359949384455952655138684928), (nat_lit
  1427247692704663075733402637622427035002471424), (nat_lit
  1393796573611358621462649410926117285527553), (nat_lit
  1361128170878427760415260127378619236353), (nat_lit 1327931189222091321198613167269217280),
  (nat_lit 5188491428435029831744371442056191), (nat_lit 1268889750375080065623288448001)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 295147906352165228800), (nat_lit 18446745246521954560), (nat_lit
  1152922677419180048), (nat_lit 72058766832504833), (nat_lit 4504767876366593), (nat_lit
  282578800152848), (nat_lit 0), (nat_lit 1172812402961)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3444866945297), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
