/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 38 to 39 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-! ### The class 38: 6 lines -/

/-- The exponents of the class 38. -/
noncomputable def A38 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65808), (nat_lit 65824),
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
/-- The exponents of the class 38 with the total power of the variables off the face, packed. -/
def tE38 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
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
  0) .leaf)))) (nat_lit 1114369) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  1114384) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) (.node .leaf (nat_lit 1118209)
  (nat_lit 0) .leaf)) (nat_lit 1118224) (nat_lit 0) (.node (.node .leaf (nat_lit 1118464) (nat_lit
  0) .leaf) (nat_lit 1179649) (nat_lit 0) (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf)))
  (nat_lit 1183744) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2097409) (nat_lit 0) .leaf)
  (nat_lit 2097424) (nat_lit 0) (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf)) (nat_lit
  2101264) (nat_lit 0) (.node (.node .leaf (nat_lit 2101504) (nat_lit 0) .leaf) (nat_lit 2162689)
  (nat_lit 0) .leaf))) (nat_lit 2162704) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  2166784) (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) (.node .leaf (nat_lit 16777488)
  (nat_lit 0) .leaf)) (nat_lit 16777504) (nat_lit 0) (.node (.node .leaf (nat_lit 16777729)
  (nat_lit 0) .leaf) (nat_lit 16777744) (nat_lit 0) (.node .leaf (nat_lit 16781313) (nat_lit 0)
  .leaf))) (nat_lit 16781328) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16781344) (nat_lit
  0) .leaf) (nat_lit 16781568) (nat_lit 0) (.node .leaf (nat_lit 16781584) (nat_lit 0) .leaf))
  (nat_lit 16781824) (nat_lit 0) (.node (.node .leaf (nat_lit 16842753) (nat_lit 0) .leaf)
  (nat_lit 16842768) (nat_lit 0) .leaf))))) (nat_lit 16842784) (nat_lit 0) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16843008) (nat_lit 0) .leaf) (nat_lit 16843009) (nat_lit 0)
  (.node .leaf (nat_lit 16843024) (nat_lit 0) .leaf)) (nat_lit 16843264) (nat_lit 0) (.node (.node
  .leaf (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit 16846849) (nat_lit 0) (.node .leaf (nat_lit
  16846864) (nat_lit 0) .leaf))) (nat_lit 16847104) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 16908289) (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0) (.node .leaf (nat_lit
  16908544) (nat_lit 0) .leaf)) (nat_lit 16912384) (nat_lit 0) (.node (.node .leaf (nat_lit
  17825793) (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0) (.node .leaf (nat_lit 17825824)
  (nat_lit 0) .leaf)))) (nat_lit 17826048) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  17826049) (nat_lit 0) .leaf) (nat_lit 17826064) (nat_lit 0) (.node .leaf (nat_lit 17826304)
  (nat_lit 0) .leaf)) (nat_lit 17829888) (nat_lit 0) (.node (.node .leaf (nat_lit 17829904)
  (nat_lit 0) .leaf) (nat_lit 17830144) (nat_lit 0) (.node .leaf (nat_lit 17891328) (nat_lit 0)
  .leaf))) (nat_lit 17891329) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17891344) (nat_lit
  0) .leaf) (nat_lit 17891584) (nat_lit 0) (.node .leaf (nat_lit 17895424) (nat_lit 0) .leaf))
  (nat_lit 17956864) (nat_lit 0) (.node (.node .leaf (nat_lit 18874369) (nat_lit 0) .leaf)
  (nat_lit 18874384) (nat_lit 0) .leaf)))) (nat_lit 18874624) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit 0) (.node
  .leaf (nat_lit 33554433) (nat_lit 0) .leaf)) (nat_lit 33554448) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33554464) (nat_lit 0) .leaf) (nat_lit 33554688) (nat_lit 0) (.node .leaf (nat_lit
  33554689) (nat_lit 0) .leaf))) (nat_lit 33554704) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33554944) (nat_lit 0) .leaf) (nat_lit 33558528) (nat_lit 0) (.node .leaf (nat_lit
  33619968) (nat_lit 0) .leaf)) (nat_lit 33619969) (nat_lit 0) (.node (.node .leaf (nat_lit
  33619984) (nat_lit 0) .leaf) (nat_lit 33620224) (nat_lit 0) .leaf))) (nat_lit 33624064) (nat_lit
  0) (.node (.node (.node (.node .leaf (nat_lit 33685504) (nat_lit 0) .leaf) (nat_lit 34603008)
  (nat_lit 0) (.node .leaf (nat_lit 34603009) (nat_lit 0) .leaf)) (nat_lit 34603024) (nat_lit 0)
  (.node (.node .leaf (nat_lit 34603264) (nat_lit 0) .leaf) (nat_lit 34668544) (nat_lit 0) (.node
  .leaf (nat_lit 35651584) (nat_lit 0) .leaf))) (nat_lit 50331648) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit 50331664) (nat_lit 0) (.node .leaf
  (nat_lit 50331904) (nat_lit 0) .leaf)) (nat_lit 50397184) (nat_lit 0) (.node (.node .leaf
  (nat_lit 51380224) (nat_lit 0) .leaf) (nat_lit 67108864) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E38 : List (List ℕ) := (keysK tE38).map (digsK 7)
/-- The rows of the class 38, with the losses. -/
def U38 : List (List ℤ) := [[-2, -1, -1, -2, 0, 0, 4], [-2, -1, 0, 0, 0, 0, 2], [0, 0, 0, -1, 0,
  0, 1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 0, 1, 1, 0, 1, -1, 1], [0, 0, 1, 1, 1, 0, -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1,
  0, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3,
  1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0,
  0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 38. -/
def S38 : List (List ℤ × List (List ℤ)) := [([-2, -1, -1, -2, 0, 0, 4], [[0, 0, 0, 2, 0, 0, 1],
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
theorem ok38 : FacetFamily.Ok 6 (A38.map fun a => (a, 1)) U38 ![15, 27, 31, 24, 39, 39] 47 4 S38 :=
  by decide +kernel
/-- The facet family of the class 38. -/
noncomputable def F38 : FacetFamily 6 := FacetFamily.ofCheck (A38.map fun a => (a, 1)) U38 _ _ 4
  S38 ok38
/-- The packed raises of the exponents. -/
def As38 : List ℕ := [(nat_lit 296305330352307568897), (nat_lit 19604169246664294674), (nat_lit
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
def Es38 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 296305330352307568897)), ((nat_lit 0), (nat_lit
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
  16777216), (nat_lit 72339073596002338)), ((nat_lit 16777216), (nat_lit 18519084320100061201)),
  ((nat_lit 16777216), (nat_lit 1225261750746812449)), ((nat_lit 16777216), (nat_lit
  4785074621980964)), ((nat_lit 16777216), (nat_lit 295152691426769314050)), ((nat_lit 16777216),
  (nat_lit 18451530321126039827)), ((nat_lit 16777216), (nat_lit 1157707751772791075)), ((nat_lit
  16777216), (nat_lit 76843841472307234)), ((nat_lit 16777216), (nat_lit 9289842498285860)),
  ((nat_lit 16777216), (nat_lit 295148469237693161730)), ((nat_lit 16777216), (nat_lit
  18447308132049887507)), ((nat_lit 16777216), (nat_lit 1153485562696638755)), ((nat_lit
  16777216), (nat_lit 72621652396154914)), ((nat_lit 16777216), (nat_lit 5067653422133540)),
  ((nat_lit 33554432), (nat_lit 295147905252905259266)), ((nat_lit 33554432), (nat_lit
  18446744147261985043)), ((nat_lit 33554432), (nat_lit 36893489393766043906)), ((nat_lit
  33554432), (nat_lit 1152921577908736291)), ((nat_lit 33554432), (nat_lit
  296300827930056069377)), ((nat_lit 33554432), (nat_lit 19599666824412795154)), ((nat_lit
  33554432), (nat_lit 2305844255059546402)), ((nat_lit 33554432), (nat_lit 72057667608252450)),
  ((nat_lit 33554432), (nat_lit 4503668634231076)), ((nat_lit 33554432), (nat_lit
  295152410020781564162)), ((nat_lit 33554432), (nat_lit 18451248915138289939)), ((nat_lit
  33554432), (nat_lit 1157426345785041187)), ((nat_lit 33554432), (nat_lit 76562435484557346)),
  ((nat_lit 33554432), (nat_lit 9008436510535972)), ((nat_lit 33554432), (nat_lit
  281479558078756)), ((nat_lit 33554432), (nat_lit 295148187831705411842)), ((nat_lit 33554432),
  (nat_lit 18447026726062137619)), ((nat_lit 33554432), (nat_lit 1153204156708888867)), ((nat_lit
  33554432), (nat_lit 4786247434383652)), ((nat_lit 33554432), (nat_lit 564058358231332)),
  ((nat_lit 50331648), (nat_lit 73570328868)), ((nat_lit 50331648), (nat_lit
  295147906425717661954)), ((nat_lit 50331648), (nat_lit 18446745320074387731)), ((nat_lit
  50331648), (nat_lit 1152922750721138979)), ((nat_lit 50331648), (nat_lit 4504841446633764)),
  ((nat_lit 50331648), (nat_lit 282652370481444)), ((nat_lit 67108864), (nat_lit 1246382731556))]
/-- The packed raises of the exponents of numerators. -/
def Et38 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 296300826757243666689)), ((nat_lit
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
  16777216), (nat_lit 72339073596002338)), ((nat_lit 16777216), (nat_lit 18519084320100061201)),
  ((nat_lit 16777216), (nat_lit 1225261750746812449)), ((nat_lit 16777216), (nat_lit
  4785074621980964)), ((nat_lit 16777216), (nat_lit 295152691426769314050)), ((nat_lit 16777216),
  (nat_lit 18451530321126039827)), ((nat_lit 16777216), (nat_lit 1157707751772791075)), ((nat_lit
  16777216), (nat_lit 76843841472307234)), ((nat_lit 16777216), (nat_lit 9289842498285860)),
  ((nat_lit 16777216), (nat_lit 295148469237693161730)), ((nat_lit 16777216), (nat_lit
  18447308132049887507)), ((nat_lit 16777216), (nat_lit 1153485562696638755)), ((nat_lit
  16777216), (nat_lit 72621652396154914)), ((nat_lit 16777216), (nat_lit 5067653422133540)),
  ((nat_lit 33554432), (nat_lit 295147905252905259266)), ((nat_lit 33554432), (nat_lit
  18446744147261985043)), ((nat_lit 33554432), (nat_lit 36893489393766043906)), ((nat_lit
  33554432), (nat_lit 1152921577908736291)), ((nat_lit 33554432), (nat_lit
  296300827930056069377)), ((nat_lit 33554432), (nat_lit 19599666824412795154)), ((nat_lit
  33554432), (nat_lit 2305844255059546402)), ((nat_lit 33554432), (nat_lit 72057667608252450)),
  ((nat_lit 33554432), (nat_lit 4503668634231076)), ((nat_lit 33554432), (nat_lit
  295152410020781564162)), ((nat_lit 33554432), (nat_lit 18451248915138289939)), ((nat_lit
  33554432), (nat_lit 1157426345785041187)), ((nat_lit 33554432), (nat_lit 76562435484557346)),
  ((nat_lit 33554432), (nat_lit 9008436510535972)), ((nat_lit 33554432), (nat_lit
  281479558078756)), ((nat_lit 33554432), (nat_lit 295148187831705411842)), ((nat_lit 33554432),
  (nat_lit 18447026726062137619)), ((nat_lit 33554432), (nat_lit 1153204156708888867)), ((nat_lit
  33554432), (nat_lit 4786247434383652)), ((nat_lit 33554432), (nat_lit 564058358231332)),
  ((nat_lit 50331648), (nat_lit 73570328868)), ((nat_lit 50331648), (nat_lit
  295147906425717661954)), ((nat_lit 50331648), (nat_lit 18446745320074387731)), ((nat_lit
  50331648), (nat_lit 1152922750721138979)), ((nat_lit 50331648), (nat_lit 4504841446633764)),
  ((nat_lit 50331648), (nat_lit 282652370481444)), ((nat_lit 67108864), (nat_lit 1246382731556))]
/-- The rows as pairs of natural numbers. -/
def V38 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
def C38 : Cols := ⟨[(nat_lit 1496577676626844586943767943818140831012169030039550), (nat_lit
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
/-! ### The class 39: 6 lines -/

/-- The exponents of the class 39. -/
noncomputable def A39 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65808), (nat_lit 65824),
  (nat_lit 66049), (nat_lit 66064), (nat_lit
  69633), (nat_lit 69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904),
  (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 1048833), (nat_lit
  1048848), (nat_lit 1048864), (nat_lit 1049089), (nat_lit 1049104), (nat_lit 1052673), (nat_lit
  1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit
  1053184), (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit
  1114128), (nat_lit 1114144), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1118208), (nat_lit
  1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 2097409), (nat_lit
  2097424), (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit
  2162704), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 39 with the total power of the variables off the face, packed. -/
def tE39 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) (.node .leaf (nat_lit 66049)
  (nat_lit 0) .leaf)) (nat_lit 66064) (nat_lit 0) (.node (.node .leaf (nat_lit 69633) (nat_lit 0)
  .leaf) (nat_lit 69648) (nat_lit 0) (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf))) (nat_lit
  69888) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904)
  (nat_lit 0) (.node .leaf (nat_lit 70144) (nat_lit 0) .leaf)) (nat_lit 73729) (nat_lit 0) (.node
  (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) (.node .leaf
  (nat_lit 1048833) (nat_lit 0) .leaf)))) (nat_lit 1048848) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1048864) (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) (.node .leaf
  (nat_lit 1049104) (nat_lit 0) .leaf)) (nat_lit 1052673) (nat_lit 0) (.node (.node .leaf (nat_lit
  1052688) (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) (.node .leaf (nat_lit 1052928)
  (nat_lit 0) .leaf))) (nat_lit 1052929) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052944)
  (nat_lit 0) .leaf) (nat_lit 1053184) (nat_lit 0) (.node .leaf (nat_lit 1056769) (nat_lit 0)
  .leaf)) (nat_lit 1056784) (nat_lit 0) (.node (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf)
  (nat_lit 1114113) (nat_lit 0) (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf))))) (nat_lit
  1114144) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1114369) (nat_lit 0)
  .leaf) (nat_lit 1114384) (nat_lit 0) (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf)) (nat_lit
  1118209) (nat_lit 0) (.node (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464)
  (nat_lit 0) (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf))) (nat_lit 2097409) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 2097424) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0)
  (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf)) (nat_lit 2101504) (nat_lit 0) (.node (.node
  .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) (.node .leaf (nat_lit
  2166784) (nat_lit 0) .leaf)))) (nat_lit 16777473) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 16777488) (nat_lit 0) .leaf) (nat_lit 16777504) (nat_lit 0) (.node .leaf (nat_lit
  16777729) (nat_lit 0) .leaf)) (nat_lit 16777744) (nat_lit 0) (.node (.node .leaf (nat_lit
  16781313) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) (.node .leaf (nat_lit 16781344)
  (nat_lit 0) .leaf))) (nat_lit 16781568) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  16781569) (nat_lit 0) .leaf) (nat_lit 16781584) (nat_lit 0) (.node .leaf (nat_lit 16781824)
  (nat_lit 0) .leaf)) (nat_lit 16785409) (nat_lit 0) (.node (.node .leaf (nat_lit 16785424)
  (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) (.node .leaf (nat_lit 16842753) (nat_lit 0)
  .leaf)))))) (nat_lit 16842768) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0) .leaf) (nat_lit
  16843009) (nat_lit 0) (.node .leaf (nat_lit 16843024) (nat_lit 0) .leaf)) (nat_lit 16843264)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit 16846849)
  (nat_lit 0) (.node .leaf (nat_lit 16846864) (nat_lit 0) .leaf))) (nat_lit 16847104) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 16850944) (nat_lit 0) .leaf) (nat_lit 17825793) (nat_lit 0)
  (.node .leaf (nat_lit 17825808) (nat_lit 0) .leaf)) (nat_lit 17825824) (nat_lit 0) (.node (.node
  .leaf (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0) (.node .leaf (nat_lit
  17826064) (nat_lit 0) .leaf)))) (nat_lit 17826304) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829889) (nat_lit 0) (.node .leaf (nat_lit
  17829904) (nat_lit 0) .leaf)) (nat_lit 17830144) (nat_lit 0) (.node (.node .leaf (nat_lit
  17833984) (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) (.node .leaf (nat_lit 17891329)
  (nat_lit 0) .leaf))) (nat_lit 17891344) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  17891584) (nat_lit 0) .leaf) (nat_lit 17895424) (nat_lit 0) (.node .leaf (nat_lit 18874369)
  (nat_lit 0) .leaf)) (nat_lit 18874384) (nat_lit 0) (.node (.node .leaf (nat_lit 18874624)
  (nat_lit 0) .leaf) (nat_lit 18878464) (nat_lit 0) (.node .leaf (nat_lit 18939904) (nat_lit 0)
  .leaf))))) (nat_lit 33554433) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  33554448) (nat_lit 0) .leaf) (nat_lit 33554464) (nat_lit 0) (.node .leaf (nat_lit 33554688)
  (nat_lit 0) .leaf)) (nat_lit 33554689) (nat_lit 0) (.node (.node .leaf (nat_lit 33554704)
  (nat_lit 0) .leaf) (nat_lit 33554944) (nat_lit 0) (.node .leaf (nat_lit 33558528) (nat_lit 0)
  .leaf))) (nat_lit 33558529) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33558544) (nat_lit
  0) .leaf) (nat_lit 33558784) (nat_lit 0) (.node .leaf (nat_lit 33562624) (nat_lit 0) .leaf))
  (nat_lit 33619968) (nat_lit 0) (.node (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf)
  (nat_lit 33619984) (nat_lit 0) (.node .leaf (nat_lit 33620224) (nat_lit 0) .leaf)))) (nat_lit
  33624064) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 34603008) (nat_lit 0) .leaf)
  (nat_lit 34603009) (nat_lit 0) (.node .leaf (nat_lit 34603024) (nat_lit 0) .leaf)) (nat_lit
  34603264) (nat_lit 0) (.node (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf) (nat_lit
  34668544) (nat_lit 0) (.node .leaf (nat_lit 35651584) (nat_lit 0) .leaf))) (nat_lit 50331648)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit 50331664)
  (nat_lit 0) (.node .leaf (nat_lit 50331904) (nat_lit 0) .leaf)) (nat_lit 50335744) (nat_lit 0)
  (.node (.node .leaf (nat_lit 50397184) (nat_lit 0) .leaf) (nat_lit 51380224) (nat_lit 0) (.node
  .leaf (nat_lit 67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E39 : List (List ℕ) := (keysK tE39).map (digsK 7)
/-- The rows of the class 39, with the losses. -/
def U39 : List (List ℤ) := [[-2, -1, 0, 0, 0, 0, 2], [0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 0, 1, 1, 1, 0,
  -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, 0, -1, 1], [1, 1,
  1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1,
  -1, 4], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0,
  0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 39. -/
def S39 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 1, 0, 1], [0,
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
  [0, 1, 1, 0, 0, 2, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 1, 0, 0, 2, 1]]), ([-2, -1, 0, 0, 0, 0, 2],
  [[1, 0, 2, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 1]]), ([1, 1, 0, 1, 0, 0, -1, 1], [[0, 0, 2, 1, 0, 1,
  1], [0, 0, 2, 1, 1, 0, 1], [0, 1, 2, 0, 0, 1, 1], [0, 1, 2, 0, 1, 0, 1]])]
theorem ok39 : FacetFamily.Ok 6 (A39.map fun a => (a, 1)) U39 ![16, 26, 32, 36, 28, 41] 48 4 S39 :=
  by decide +kernel
/-- The facet family of the class 39. -/
noncomputable def F39 : FacetFamily 6 := FacetFamily.ofCheck (A39.map fun a => (a, 1)) U39 _ _ 4
  S39 ok39
/-- The packed raises of the exponents. -/
def As39 : List ℕ := [(nat_lit 1157442701017223168), (nat_lit 76578790448304129), (nat_lit
  148636457786937344),
  (nat_lit 1161946373944320000), (nat_lit 81082463375400961), (nat_lit 1153220576082399232),
  (nat_lit 72356665513480193), (nat_lit 144414332852113408), (nat_lit 4802671101943810), (nat_lit
  1157724249009496064), (nat_lit 76860338440577025), (nat_lit 9306344029040642), (nat_lit
  1153502124074672128), (nat_lit 72638213505753089), (nat_lit 5084219094216706), (nat_lit
  19604169178228981776), (nat_lit 18523305267660062737), (nat_lit 18595362934998695952), (nat_lit
  19608672851156078608), (nat_lit 18527808940587159569), (nat_lit 19599947053294157840), (nat_lit
  18519083142725238801), (nat_lit 18591140810063872016), (nat_lit 18451529148313702418), (nat_lit
  19604450726221254672), (nat_lit 18523586815652335633), (nat_lit 18456032821240799250), (nat_lit
  19600228601286430736), (nat_lit 18519364690717511697), (nat_lit 18451810696305975314), (nat_lit
  19599683170787655936), (nat_lit 18518819260218736897), (nat_lit 18590876927557370112), (nat_lit
  19604186843714752768), (nat_lit 18523322933145833729), (nat_lit 18447043140872376578), (nat_lit
  19599964718779928832), (nat_lit 18519100808211009793), (nat_lit 18451546813799473410), (nat_lit
  18447324688864649474), (nat_lit 38050913320926511376), (nat_lit 36970049410357592337), (nat_lit
  38046691195991687440), (nat_lit 36965827285422768401), (nat_lit 36898273291011232018), (nat_lit
  38046427313485185536), (nat_lit 36965563402916266497), (nat_lit 36893787283569906178)]
/-- The packed raises of all exponents. -/
def Es39 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1157442701017223168)), ((nat_lit 0), (nat_lit
  76578790448304129)),
  ((nat_lit 0), (nat_lit 148636457786937344)), ((nat_lit 0), (nat_lit 1161946373944320000)),
  ((nat_lit 0), (nat_lit 81082463375400961)), ((nat_lit 0), (nat_lit 1153220576082399232)),
  ((nat_lit 0), (nat_lit 72356665513480193)), ((nat_lit 0), (nat_lit 144414332852113408)),
  ((nat_lit 0), (nat_lit 4802671101943810)), ((nat_lit 0), (nat_lit 1157724249009496064)),
  ((nat_lit 0), (nat_lit 76860338440577025)), ((nat_lit 0), (nat_lit 9306344029040642)), ((nat_lit
  0), (nat_lit 1153502124074672128)), ((nat_lit 0), (nat_lit 72638213505753089)), ((nat_lit 0),
  (nat_lit 5084219094216706)), ((nat_lit 0), (nat_lit 19604169178228981776)), ((nat_lit 0),
  (nat_lit 18523305267660062737)), ((nat_lit 0), (nat_lit 18595362934998695952)), ((nat_lit 0),
  (nat_lit 19608672851156078608)), ((nat_lit 0), (nat_lit 18527808940587159569)), ((nat_lit 0),
  (nat_lit 19599947053294157840)), ((nat_lit 0), (nat_lit 18519083142725238801)), ((nat_lit 0),
  (nat_lit 18591140810063872016)), ((nat_lit 0), (nat_lit 18451529148313702418)), ((nat_lit 0),
  (nat_lit 19604450726221254672)), ((nat_lit 0), (nat_lit 18523586815652335633)), ((nat_lit 0),
  (nat_lit 18456032821240799250)), ((nat_lit 0), (nat_lit 19600228601286430736)), ((nat_lit 0),
  (nat_lit 18519364690717511697)), ((nat_lit 0), (nat_lit 18451810696305975314)), ((nat_lit 0),
  (nat_lit 19599683170787655936)), ((nat_lit 0), (nat_lit 18518819260218736897)), ((nat_lit 0),
  (nat_lit 18590876927557370112)), ((nat_lit 0), (nat_lit 19604186843714752768)), ((nat_lit 0),
  (nat_lit 18523322933145833729)), ((nat_lit 0), (nat_lit 18447043140872376578)), ((nat_lit 0),
  (nat_lit 19599964718779928832)), ((nat_lit 0), (nat_lit 18519100808211009793)), ((nat_lit 0),
  (nat_lit 18451546813799473410)), ((nat_lit 0), (nat_lit 18447324688864649474)), ((nat_lit 0),
  (nat_lit 38050913320926511376)), ((nat_lit 0), (nat_lit 36970049410357592337)), ((nat_lit 0),
  (nat_lit 38046691195991687440)), ((nat_lit 0), (nat_lit 36965827285422768401)), ((nat_lit 0),
  (nat_lit 36898273291011232018)), ((nat_lit 0), (nat_lit 38046427313485185536)), ((nat_lit 0),
  (nat_lit 36965563402916266497)), ((nat_lit 0), (nat_lit 36893787283569906178)), ((nat_lit
  16777216), (nat_lit 1157425108832227344)), ((nat_lit 16777216), (nat_lit 76561198263308305)),
  ((nat_lit 16777216), (nat_lit 148618865601941520)), ((nat_lit 16777216), (nat_lit
  1161928781759324176)), ((nat_lit 16777216), (nat_lit 81064871190405137)), ((nat_lit 16777216),
  (nat_lit 1153202983897403408)), ((nat_lit 16777216), (nat_lit 72339073328484369)), ((nat_lit
  16777216), (nat_lit 144396740667117584)), ((nat_lit 16777216), (nat_lit 4785078916947986)),
  ((nat_lit 16777216), (nat_lit 1157706656824500240)), ((nat_lit 16777216), (nat_lit
  76842746255581201)), ((nat_lit 16777216), (nat_lit 9288751844044818)), ((nat_lit 16777216),
  (nat_lit 1153484531889676304)), ((nat_lit 16777216), (nat_lit 72620621320757265)), ((nat_lit
  16777216), (nat_lit 5066626909220882)), ((nat_lit 16777216), (nat_lit 1152939101390901504)),
  ((nat_lit 16777216), (nat_lit 72075190821982465)), ((nat_lit 16777216), (nat_lit
  144132858160615680)), ((nat_lit 16777216), (nat_lit 4521196410446082)), ((nat_lit 16777216),
  (nat_lit 1157442774317998336)), ((nat_lit 16777216), (nat_lit 76578863749079297)), ((nat_lit
  16777216), (nat_lit 9024869337542914)), ((nat_lit 16777216), (nat_lit 299071475622146)),
  ((nat_lit 16777216), (nat_lit 1153220649383174400)), ((nat_lit 16777216), (nat_lit
  72356738814255361)), ((nat_lit 16777216), (nat_lit 4802744402718978)), ((nat_lit 16777216),
  (nat_lit 580619467895042)), ((nat_lit 16777216), (nat_lit 19599665578602660112)), ((nat_lit
  16777216), (nat_lit 18518801668033741073)), ((nat_lit 16777216), (nat_lit
  18590859335372374288)), ((nat_lit 16777216), (nat_lit 18451247673622204690)), ((nat_lit
  16777216), (nat_lit 19604169251529756944)), ((nat_lit 16777216), (nat_lit
  18523305340960837905)), ((nat_lit 16777216), (nat_lit 18455751346549301522)), ((nat_lit
  16777216), (nat_lit 18447025548687380754)), ((nat_lit 16777216), (nat_lit
  19599947126594933008)), ((nat_lit 16777216), (nat_lit 18519083216026013969)), ((nat_lit
  16777216), (nat_lit 18451529221614477586)), ((nat_lit 16777216), (nat_lit
  18447307096679653650)), ((nat_lit 16777216), (nat_lit 18446761666180878850)), ((nat_lit
  16777216), (nat_lit 19599683244088431104)), ((nat_lit 16777216), (nat_lit
  18518819333519512065)), ((nat_lit 16777216), (nat_lit 18451265339107975682)), ((nat_lit
  16777216), (nat_lit 18447043214173151746)), ((nat_lit 16777216), (nat_lit
  38046409721300189712)), ((nat_lit 16777216), (nat_lit 36965545810731270673)), ((nat_lit
  16777216), (nat_lit 36897991816319734290)), ((nat_lit 16777216), (nat_lit
  36893769691384910354)), ((nat_lit 16777216), (nat_lit 36893505808878408450)), ((nat_lit
  33554432), (nat_lit 1152921509205905680)), ((nat_lit 33554432), (nat_lit 72057598636986641)),
  ((nat_lit 33554432), (nat_lit 144115265975619856)), ((nat_lit 33554432), (nat_lit
  4503604225450258)), ((nat_lit 33554432), (nat_lit 1157425182133002512)), ((nat_lit 33554432),
  (nat_lit 76561271564083473)), ((nat_lit 33554432), (nat_lit 9007277152547090)), ((nat_lit
  33554432), (nat_lit 281479290626322)), ((nat_lit 33554432), (nat_lit 1153203057198178576)),
  ((nat_lit 33554432), (nat_lit 72339146629259537)), ((nat_lit 33554432), (nat_lit
  4785152217723154)), ((nat_lit 33554432), (nat_lit 563027282899218)), ((nat_lit 33554432),
  (nat_lit 17596784124418)), ((nat_lit 33554432), (nat_lit 1152939174691676672)), ((nat_lit
  33554432), (nat_lit 72075264122757633)), ((nat_lit 33554432), (nat_lit 4521269711221250)),
  ((nat_lit 33554432), (nat_lit 299144776397314)), ((nat_lit 33554432), (nat_lit
  18446744073995883026)), ((nat_lit 33554432), (nat_lit 19599665651903435280)), ((nat_lit
  33554432), (nat_lit 18518801741334516241)), ((nat_lit 33554432), (nat_lit
  18451247746922979858)), ((nat_lit 33554432), (nat_lit 18447025621988155922)), ((nat_lit
  33554432), (nat_lit 18446761739481654018)), ((nat_lit 33554432), (nat_lit
  36893488216693412626)), ((nat_lit 50331648), (nat_lit 4599128594)), ((nat_lit 50331648),
  (nat_lit 1152921582506680848)), ((nat_lit 50331648), (nat_lit 72057671937761809)), ((nat_lit
  50331648), (nat_lit 4503677526225426)), ((nat_lit 50331648), (nat_lit 281552591401490)),
  ((nat_lit 50331648), (nat_lit 17670084899586)), ((nat_lit 50331648), (nat_lit
  18446744147296658194)), ((nat_lit 67108864), (nat_lit 77899903762))]
/-- The packed raises of the exponents of numerators. -/
def Et39 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 1157425108832227344)), ((nat_lit
  16777216), (nat_lit
  76561198263308305)), ((nat_lit 16777216), (nat_lit 148618865601941520)), ((nat_lit 16777216),
  (nat_lit 1161928781759324176)), ((nat_lit 16777216), (nat_lit 81064871190405137)), ((nat_lit
  16777216), (nat_lit 1153202983897403408)), ((nat_lit 16777216), (nat_lit 72339073328484369)),
  ((nat_lit 16777216), (nat_lit 144396740667117584)), ((nat_lit 16777216), (nat_lit
  4785078916947986)), ((nat_lit 16777216), (nat_lit 1157706656824500240)), ((nat_lit 16777216),
  (nat_lit 76842746255581201)), ((nat_lit 16777216), (nat_lit 9288751844044818)), ((nat_lit
  16777216), (nat_lit 1153484531889676304)), ((nat_lit 16777216), (nat_lit 72620621320757265)),
  ((nat_lit 16777216), (nat_lit 5066626909220882)), ((nat_lit 16777216), (nat_lit
  1152939101390901504)), ((nat_lit 16777216), (nat_lit 72075190821982465)), ((nat_lit 16777216),
  (nat_lit 144132858160615680)), ((nat_lit 16777216), (nat_lit 4521196410446082)), ((nat_lit
  16777216), (nat_lit 1157442774317998336)), ((nat_lit 16777216), (nat_lit 76578863749079297)),
  ((nat_lit 16777216), (nat_lit 9024869337542914)), ((nat_lit 16777216), (nat_lit
  299071475622146)), ((nat_lit 16777216), (nat_lit 1153220649383174400)), ((nat_lit 16777216),
  (nat_lit 72356738814255361)), ((nat_lit 16777216), (nat_lit 4802744402718978)), ((nat_lit
  16777216), (nat_lit 580619467895042)), ((nat_lit 16777216), (nat_lit 19599665578602660112)),
  ((nat_lit 16777216), (nat_lit 18518801668033741073)), ((nat_lit 16777216), (nat_lit
  18590859335372374288)), ((nat_lit 16777216), (nat_lit 18451247673622204690)), ((nat_lit
  16777216), (nat_lit 19604169251529756944)), ((nat_lit 16777216), (nat_lit
  18523305340960837905)), ((nat_lit 16777216), (nat_lit 18455751346549301522)), ((nat_lit
  16777216), (nat_lit 18447025548687380754)), ((nat_lit 16777216), (nat_lit
  19599947126594933008)), ((nat_lit 16777216), (nat_lit 18519083216026013969)), ((nat_lit
  16777216), (nat_lit 18451529221614477586)), ((nat_lit 16777216), (nat_lit
  18447307096679653650)), ((nat_lit 16777216), (nat_lit 18446761666180878850)), ((nat_lit
  16777216), (nat_lit 19599683244088431104)), ((nat_lit 16777216), (nat_lit
  18518819333519512065)), ((nat_lit 16777216), (nat_lit 18451265339107975682)), ((nat_lit
  16777216), (nat_lit 18447043214173151746)), ((nat_lit 16777216), (nat_lit
  38046409721300189712)), ((nat_lit 16777216), (nat_lit 36965545810731270673)), ((nat_lit
  16777216), (nat_lit 36897991816319734290)), ((nat_lit 16777216), (nat_lit
  36893769691384910354)), ((nat_lit 16777216), (nat_lit 36893505808878408450)), ((nat_lit
  33554432), (nat_lit 1152921509205905680)), ((nat_lit 33554432), (nat_lit 72057598636986641)),
  ((nat_lit 33554432), (nat_lit 144115265975619856)), ((nat_lit 33554432), (nat_lit
  4503604225450258)), ((nat_lit 33554432), (nat_lit 1157425182133002512)), ((nat_lit 33554432),
  (nat_lit 76561271564083473)), ((nat_lit 33554432), (nat_lit 9007277152547090)), ((nat_lit
  33554432), (nat_lit 281479290626322)), ((nat_lit 33554432), (nat_lit 1153203057198178576)),
  ((nat_lit 33554432), (nat_lit 72339146629259537)), ((nat_lit 33554432), (nat_lit
  4785152217723154)), ((nat_lit 33554432), (nat_lit 563027282899218)), ((nat_lit 33554432),
  (nat_lit 17596784124418)), ((nat_lit 33554432), (nat_lit 1152939174691676672)), ((nat_lit
  33554432), (nat_lit 72075264122757633)), ((nat_lit 33554432), (nat_lit 4521269711221250)),
  ((nat_lit 33554432), (nat_lit 299144776397314)), ((nat_lit 33554432), (nat_lit
  18446744073995883026)), ((nat_lit 33554432), (nat_lit 19599665651903435280)), ((nat_lit
  33554432), (nat_lit 18518801741334516241)), ((nat_lit 33554432), (nat_lit
  18451247746922979858)), ((nat_lit 33554432), (nat_lit 18447025621988155922)), ((nat_lit
  33554432), (nat_lit 18446761739481654018)), ((nat_lit 33554432), (nat_lit
  36893488216693412626)), ((nat_lit 50331648), (nat_lit 4599128594)), ((nat_lit 50331648),
  (nat_lit 1152921582506680848)), ((nat_lit 50331648), (nat_lit 72057671937761809)), ((nat_lit
  50331648), (nat_lit 4503677526225426)), ((nat_lit 50331648), (nat_lit 281552591401490)),
  ((nat_lit 50331648), (nat_lit 17670084899586)), ((nat_lit 50331648), (nat_lit
  18446744147296658194)), ((nat_lit 67108864), (nat_lit 77899903762))]
/-- The rows as pairs of natural numbers. -/
def V39 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C39 : Cols := ⟨[(nat_lit 1427247692705958614646835888070756665678364670), (nat_lit
  1393796574906897534895901013302051889741823), (nat_lit
  1361129466417342403772118566457046990848), (nat_lit 1329226729373464609780527468143181824),
  (nat_lit 1296807803183625527269354057497600), (nat_lit
  1461501637330902916937272173707930620251052441600), (nat_lit 5066886160581084944864331695106),
  (nat_lit 1239150146850664126585241600)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 1152921577907552254), (nat_lit
  72057667338633215), (nat_lit 4503672927096832), (nat_lit 281547992272896), (nat_lit
  17665485770992), (nat_lit 18446744142697529600), (nat_lit 0), (nat_lit 73300775168)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 215303196910),
  (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
