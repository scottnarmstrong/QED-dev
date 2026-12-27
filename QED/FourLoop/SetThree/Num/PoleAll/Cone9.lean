/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 29 to 30 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 29: 5 lines -/

/-- The exponents of the class 29. -/
noncomputable def A29 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit 4609),
  (nat_lit 4624), (nat_lit 8449), (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit
  65808), (nat_lit 65809), (nat_lit 65824), (nat_lit 66049), (nat_lit 66064), (nat_lit 69633),
  (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 69888), (nat_lit
  69889), (nat_lit 69904), (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984),
  (nat_lit 131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map
  (digsK 5)
/-- The exponents of the class 29 with the total power of the variables off the face, packed. -/
def tE29 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) (.node .leaf (nat_lit 4368) (nat_lit 0) .leaf)) (nat_lit 4369)
  (nat_lit 0) (.node (.node .leaf (nat_lit 4384) (nat_lit 0) .leaf) (nat_lit 4609) (nat_lit 0)
  .leaf)) (nat_lit 4624) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 8449) (nat_lit 0) .leaf)
  (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) (.node (.node .leaf (nat_lit
  65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) .leaf))) (nat_lit 65809) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 66049) (nat_lit 0)
  .leaf) (nat_lit 66064) (nat_lit 0) (.node (.node .leaf (nat_lit 69633) (nat_lit 0) .leaf)
  (nat_lit 69634) (nat_lit 0) .leaf)) (nat_lit 69648) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 69649) (nat_lit 0) .leaf) (nat_lit 69664) (nat_lit 0) .leaf) (nat_lit 69888) (nat_lit
  0) (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) .leaf))))
  (nat_lit 70144) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 73729) (nat_lit 0)
  .leaf) (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) (.node (.node .leaf
  (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) .leaf)) (nat_lit 135169)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit 135424)
  (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) (.node (.node .leaf (nat_lit 1048834) (nat_lit
  0) .leaf) (nat_lit 1048848) (nat_lit 0) .leaf))) (nat_lit 1048849) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 1048864) (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) .leaf)
  (nat_lit 1049104) (nat_lit 0) (.node (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf) (nat_lit
  1052674) (nat_lit 0) .leaf)) (nat_lit 1052688) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1052689) (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) .leaf) (nat_lit 1052928) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit 1052944) (nat_lit 0)
  .leaf))))) (nat_lit 1053184) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1056769) (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) (.node .leaf (nat_lit
  1057024) (nat_lit 0) .leaf)) (nat_lit 1114113) (nat_lit 0) (.node (.node .leaf (nat_lit 1114114)
  (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) .leaf)) (nat_lit 1114129) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1114368) (nat_lit 0) .leaf)
  (nat_lit 1114369) (nat_lit 0) (.node (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit
  1114624) (nat_lit 0) .leaf))) (nat_lit 1118208) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit
  0) .leaf)) (nat_lit 1179664) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1179904) (nat_lit
  0) .leaf) (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 2097153) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2097154) (nat_lit 0) .leaf) (nat_lit 2097168) (nat_lit 0) .leaf)))) (nat_lit 2097169)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 2097184) (nat_lit 0) .leaf)
  (nat_lit 2097408) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) (.node (.node .leaf (nat_lit
  2097424) (nat_lit 0) .leaf) (nat_lit 2097664) (nat_lit 0) .leaf)) (nat_lit 2101248) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0)
  .leaf) (nat_lit 2101504) (nat_lit 0) (.node (.node .leaf (nat_lit 2105344) (nat_lit 0) .leaf)
  (nat_lit 2162688) (nat_lit 0) .leaf))) (nat_lit 2162689) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) .leaf) (nat_lit
  2166784) (nat_lit 0) (.node (.node .leaf (nat_lit 2228224) (nat_lit 0) .leaf) (nat_lit 3145728)
  (nat_lit 0) .leaf)) (nat_lit 3145729) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 3145744)
  (nat_lit 0) .leaf) (nat_lit 3145984) (nat_lit 0) .leaf) (nat_lit 3149824) (nat_lit 0) (.node
  (.node .leaf (nat_lit 3211264) (nat_lit 0) .leaf) (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E29 : List (List ℕ) := (keysK tE29).map (digsK 6)
/-- The rows of the class 29, with the losses. -/
def U29 : List (List ℤ) := [[0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 0, 1, -1, 1], [0, 0, 1, 1, 0, -1,
  1], [0, 0, 1, 1, 1, -2, 1],
  [1, 1, 0, 0, 1, -1, 1], [1, 1, 0, 1, 0, -1, 1], [1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 0, 0, -1, 1],
  [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, 4],
  [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0,
  0]]
/-- The completeness of the rows of the class 29. -/
def S29 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 3, 1], [0, 0,
  0, 3, 0, 1], [0, 0, 3, 0, 0, 1], [0, 3, 0,
  0, 0, 1], [3, 0, 0, 0, 0, 1]]), ([1, 1, 0, 1, 1, -2, 1], [[0, 0, 1, 0, 2, 1], [0, 0, 1, 2, 0,
  1], [0, 0, 2, 0, 2, 1], [0, 0, 2, 2, 0, 1], [0, 2, 1, 0, 0, 1], [0, 2, 2, 0, 0, 1], [2, 0, 1, 0,
  0, 1], [2, 0, 2, 0, 0, 1]]), ([1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 1, 2, 1], [0, 0, 0, 2, 2, 1],
  [0, 0, 1, 1, 1, 1], [0, 1, 1, 1, 0, 1], [0, 2, 0, 1, 0, 1], [0, 2, 0, 2, 0, 1], [1, 0, 1, 1, 0,
  1], [2, 0, 0, 1, 0, 1], [2, 0, 0, 2, 0, 1]]), ([1, 1, 0, 0, 1, -1, 1], [[0, 0, 1, 2, 1, 1], [0,
  0, 2, 1, 1, 1], [0, 1, 1, 2, 0, 1], [0, 1, 2, 1, 0, 1], [1, 0, 1, 2, 0, 1], [1, 0, 2, 1, 0,
  1]]), ([1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 3, 1], [0, 1, 0, 0, 2, 1], [0, 1, 0, 0, 3, 1], [0,
  1, 1, 0, 1, 1], [0, 1, 2, 0, 1, 1], [1, 0, 0, 0, 2, 1], [1, 0, 0, 0, 3, 1], [1, 0, 1, 0, 1, 1],
  [1, 0, 2, 0, 1, 1]]), ([1, 1, 1, 0, 0, -1, 1], [[0, 0, 1, 1, 2, 1], [0, 1, 0, 1, 1, 1], [0, 1,
  0, 2, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 2, 1, 1]]), ([1, 1, 1, 1, 0, -2, 1], [[0, 1, 0, 1, 2,
  1], [0, 1, 1, 0, 2, 1], [0, 2, 0, 0, 1, 1], [0, 2, 0, 0, 2, 1], [1, 0, 0, 1, 2, 1], [1, 0, 1, 0,
  2, 1], [2, 0, 0, 0, 1, 1], [2, 0, 0, 0, 2, 1]]), ([0, 0, 0, 1, 1, -1, 1], [[0, 3, 0, 0, 1, 1],
  [0, 3, 0, 1, 0, 1], [3, 0, 0, 0, 1, 1], [3, 0, 0, 1, 0, 1]]), ([0, 0, 1, 0, 1, -1, 1], [[0, 2,
  1, 1, 0, 1], [2, 0, 1, 1, 0, 1]]), ([0, 0, 1, 1, 1, -2, 1], [[0, 2, 0, 1, 1, 1], [0, 2, 1, 0, 1,
  1], [2, 0, 0, 1, 1, 1], [2, 0, 1, 0, 1, 1]]), ([0, 0, 1, 1, 0, -1, 1], [])]
theorem ok29 : FacetFamily.Ok 5 (A29.map fun a => (a, 1)) U29 ![19, 19, 29, 29, 29] 33 4 S29 :=
  by decide +kernel
/-- The facet family of the class 29. -/
noncomputable def F29 : FacetFamily 5 := FacetFamily.ofCheck (A29.map fun a => (a, 1)) U29 _ _ 4
  S29 ok29
/-- The packed raises of the exponents. -/
def As29 : List ℕ := [(nat_lit 18523305336363811072), (nat_lit 36970050582885761280), (nat_lit
  1229482767261106432),
  (nat_lit 19676228013783056640), (nat_lit 2382405444680352000), (nat_lit 18595364103196250640),
  (nat_lit 1301541534093546000), (nat_lit 18527810104240116225), (nat_lit 1233987535137411585),
  (nat_lit 18519083147287658512), (nat_lit 36965828393809608720), (nat_lit 1225260578184953872),
  (nat_lit 19672005824706904080), (nat_lit 2378183255604199440), (nat_lit 18591141914120098080),
  (nat_lit 1297319345017393440), (nat_lit 18451529148331524097), (nat_lit 36898274394853474305),
  (nat_lit 1157706579228819457), (nat_lit 19604451825750769665), (nat_lit 2310629256648065025),
  (nat_lit 76842668642013457), (nat_lit 18523587915163963665), (nat_lit 1229765346061259025),
  (nat_lit 148901435474453025), (nat_lit 18456033916207829250), (nat_lit 1162211347105124610),
  (nat_lit 81347436518318610), (nat_lit 18519365726087811105), (nat_lit 1225543156985106465),
  (nat_lit 18451811727131676690), (nat_lit 1157989158028972050), (nat_lit 77125247442166050)]
/-- The packed raises of all exponents. -/
def Es29 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 18523305336363811072)), ((nat_lit 0), (nat_lit
  36970050582885761280)),
  ((nat_lit 0), (nat_lit 1229482767261106432)), ((nat_lit 0), (nat_lit 19676228013783056640)),
  ((nat_lit 0), (nat_lit 2382405444680352000)), ((nat_lit 0), (nat_lit 18595364103196250640)),
  ((nat_lit 0), (nat_lit 1301541534093546000)), ((nat_lit 0), (nat_lit 18527810104240116225)),
  ((nat_lit 0), (nat_lit 1233987535137411585)), ((nat_lit 0), (nat_lit 18519083147287658512)),
  ((nat_lit 0), (nat_lit 36965828393809608720)), ((nat_lit 0), (nat_lit 1225260578184953872)),
  ((nat_lit 0), (nat_lit 19672005824706904080)), ((nat_lit 0), (nat_lit 2378183255604199440)),
  ((nat_lit 0), (nat_lit 18591141914120098080)), ((nat_lit 0), (nat_lit 1297319345017393440)),
  ((nat_lit 0), (nat_lit 18451529148331524097)), ((nat_lit 0), (nat_lit 36898274394853474305)),
  ((nat_lit 0), (nat_lit 1157706579228819457)), ((nat_lit 0), (nat_lit 19604451825750769665)),
  ((nat_lit 0), (nat_lit 2310629256648065025)), ((nat_lit 0), (nat_lit 76842668642013457)),
  ((nat_lit 0), (nat_lit 18523587915163963665)), ((nat_lit 0), (nat_lit 1229765346061259025)),
  ((nat_lit 0), (nat_lit 148901435474453025)), ((nat_lit 0), (nat_lit 18456033916207829250)),
  ((nat_lit 0), (nat_lit 1162211347105124610)), ((nat_lit 0), (nat_lit 81347436518318610)),
  ((nat_lit 0), (nat_lit 18519365726087811105)), ((nat_lit 0), (nat_lit 1225543156985106465)),
  ((nat_lit 0), (nat_lit 18451811727131676690)), ((nat_lit 0), (nat_lit 1157989158028972050)),
  ((nat_lit 0), (nat_lit 77125247442166050)), ((nat_lit 1048576), (nat_lit 18518801741299908880)),
  ((nat_lit 1048576), (nat_lit 36965546987821859088)), ((nat_lit 1048576), (nat_lit
  1224979172197204240)), ((nat_lit 1048576), (nat_lit 19671724418719154448)), ((nat_lit 1048576),
  (nat_lit 2377901849616449808)), ((nat_lit 1048576), (nat_lit 18590860508132348448)), ((nat_lit
  1048576), (nat_lit 1297037939029643808)), ((nat_lit 1048576), (nat_lit 18451247742343774465)),
  ((nat_lit 1048576), (nat_lit 36897992988865724673)), ((nat_lit 1048576), (nat_lit
  1157425173241069825)), ((nat_lit 1048576), (nat_lit 19604170419763020033)), ((nat_lit 1048576),
  (nat_lit 2310347850660315393)), ((nat_lit 1048576), (nat_lit 76561262654263825)), ((nat_lit
  1048576), (nat_lit 18523306509176214033)), ((nat_lit 1048576), (nat_lit 1229483940073509393)),
  ((nat_lit 1048576), (nat_lit 148620029486703393)), ((nat_lit 1048576), (nat_lit
  18455752510220079618)), ((nat_lit 1048576), (nat_lit 1161929941117374978)), ((nat_lit 1048576),
  (nat_lit 81066030530568978)), ((nat_lit 1048576), (nat_lit 18447025553267621905)), ((nat_lit
  1048576), (nat_lit 36893770799789572113)), ((nat_lit 1048576), (nat_lit 1153202984164917265)),
  ((nat_lit 1048576), (nat_lit 19599948230686867473)), ((nat_lit 1048576), (nat_lit
  2306125661584162833)), ((nat_lit 1048576), (nat_lit 72339073578111265)), ((nat_lit 1048576),
  (nat_lit 18519084320100061473)), ((nat_lit 1048576), (nat_lit 1225261750997356833)), ((nat_lit
  1048576), (nat_lit 144397840410550833)), ((nat_lit 1048576), (nat_lit 4785074621976850)),
  ((nat_lit 1048576), (nat_lit 18451530321143927058)), ((nat_lit 1048576), (nat_lit
  1157707752041222418)), ((nat_lit 1048576), (nat_lit 76843841454416418)), ((nat_lit 1048576),
  (nat_lit 9289842498282003)), ((nat_lit 1048576), (nat_lit 18447308132067774498)), ((nat_lit
  1048576), (nat_lit 1153485562965069858)), ((nat_lit 1048576), (nat_lit 72621652378263858)),
  ((nat_lit 1048576), (nat_lit 5067653422129443)), ((nat_lit 2097152), (nat_lit
  18446744147279872273)), ((nat_lit 2097152), (nat_lit 36893489393801822481)), ((nat_lit 2097152),
  (nat_lit 1152921578177167633)), ((nat_lit 2097152), (nat_lit 19599666824699117841)), ((nat_lit
  2097152), (nat_lit 2305844255596413201)), ((nat_lit 2097152), (nat_lit 72057667590361633)),
  ((nat_lit 2097152), (nat_lit 18518802914112311841)), ((nat_lit 2097152), (nat_lit
  1224980345009607201)), ((nat_lit 2097152), (nat_lit 144116434422801201)), ((nat_lit 2097152),
  (nat_lit 4503668634227218)), ((nat_lit 2097152), (nat_lit 18451248915156177426)), ((nat_lit
  2097152), (nat_lit 1157426346053472786)), ((nat_lit 2097152), (nat_lit 76562435466666786)),
  ((nat_lit 2097152), (nat_lit 9008436510532371)), ((nat_lit 2097152), (nat_lit 281479558074658)),
  ((nat_lit 2097152), (nat_lit 18447026726080024866)), ((nat_lit 2097152), (nat_lit
  1153204156977320226)), ((nat_lit 2097152), (nat_lit 72340246390514226)), ((nat_lit 2097152),
  (nat_lit 4786247434379811)), ((nat_lit 2097152), (nat_lit 564058358227251)), ((nat_lit 3145728),
  (nat_lit 73570325026)), ((nat_lit 3145728), (nat_lit 18446745320092275234)), ((nat_lit 3145728),
  (nat_lit 1152922750989570594)), ((nat_lit 3145728), (nat_lit 72058840402764594)), ((nat_lit
  3145728), (nat_lit 4504841446630179)), ((nat_lit 3145728), (nat_lit 282652370477619)), ((nat_lit
  4194304), (nat_lit 1246382727987))]
/-- The packed raises of the exponents of numerators. -/
def Et29 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 18518801741299908880)), ((nat_lit
  1048576), (nat_lit
  36965546987821859088)), ((nat_lit 1048576), (nat_lit 1224979172197204240)), ((nat_lit 1048576),
  (nat_lit 19671724418719154448)), ((nat_lit 1048576), (nat_lit 2377901849616449808)), ((nat_lit
  1048576), (nat_lit 18590860508132348448)), ((nat_lit 1048576), (nat_lit 1297037939029643808)),
  ((nat_lit 1048576), (nat_lit 18451247742343774465)), ((nat_lit 1048576), (nat_lit
  36897992988865724673)), ((nat_lit 1048576), (nat_lit 1157425173241069825)), ((nat_lit 1048576),
  (nat_lit 19604170419763020033)), ((nat_lit 1048576), (nat_lit 2310347850660315393)), ((nat_lit
  1048576), (nat_lit 76561262654263825)), ((nat_lit 1048576), (nat_lit 18523306509176214033)),
  ((nat_lit 1048576), (nat_lit 1229483940073509393)), ((nat_lit 1048576), (nat_lit
  148620029486703393)), ((nat_lit 1048576), (nat_lit 18455752510220079618)), ((nat_lit 1048576),
  (nat_lit 1161929941117374978)), ((nat_lit 1048576), (nat_lit 81066030530568978)), ((nat_lit
  1048576), (nat_lit 18447025553267621905)), ((nat_lit 1048576), (nat_lit 36893770799789572113)),
  ((nat_lit 1048576), (nat_lit 1153202984164917265)), ((nat_lit 1048576), (nat_lit
  19599948230686867473)), ((nat_lit 1048576), (nat_lit 2306125661584162833)), ((nat_lit 1048576),
  (nat_lit 72339073578111265)), ((nat_lit 1048576), (nat_lit 18519084320100061473)), ((nat_lit
  1048576), (nat_lit 1225261750997356833)), ((nat_lit 1048576), (nat_lit 144397840410550833)),
  ((nat_lit 1048576), (nat_lit 4785074621976850)), ((nat_lit 1048576), (nat_lit
  18451530321143927058)), ((nat_lit 1048576), (nat_lit 1157707752041222418)), ((nat_lit 1048576),
  (nat_lit 76843841454416418)), ((nat_lit 1048576), (nat_lit 9289842498282003)), ((nat_lit
  1048576), (nat_lit 18447308132067774498)), ((nat_lit 1048576), (nat_lit 1153485562965069858)),
  ((nat_lit 1048576), (nat_lit 72621652378263858)), ((nat_lit 1048576), (nat_lit
  5067653422129443)), ((nat_lit 2097152), (nat_lit 18446744147279872273)), ((nat_lit 2097152),
  (nat_lit 36893489393801822481)), ((nat_lit 2097152), (nat_lit 1152921578177167633)), ((nat_lit
  2097152), (nat_lit 19599666824699117841)), ((nat_lit 2097152), (nat_lit 2305844255596413201)),
  ((nat_lit 2097152), (nat_lit 72057667590361633)), ((nat_lit 2097152), (nat_lit
  18518802914112311841)), ((nat_lit 2097152), (nat_lit 1224980345009607201)), ((nat_lit 2097152),
  (nat_lit 144116434422801201)), ((nat_lit 2097152), (nat_lit 4503668634227218)), ((nat_lit
  2097152), (nat_lit 18451248915156177426)), ((nat_lit 2097152), (nat_lit 1157426346053472786)),
  ((nat_lit 2097152), (nat_lit 76562435466666786)), ((nat_lit 2097152), (nat_lit
  9008436510532371)), ((nat_lit 2097152), (nat_lit 281479558074658)), ((nat_lit 2097152), (nat_lit
  18447026726080024866)), ((nat_lit 2097152), (nat_lit 1153204156977320226)), ((nat_lit 2097152),
  (nat_lit 72340246390514226)), ((nat_lit 2097152), (nat_lit 4786247434379811)), ((nat_lit
  2097152), (nat_lit 564058358227251)), ((nat_lit 3145728), (nat_lit 73570325026)), ((nat_lit
  3145728), (nat_lit 18446745320092275234)), ((nat_lit 3145728), (nat_lit 1152922750989570594)),
  ((nat_lit 3145728), (nat_lit 72058840402764594)), ((nat_lit 3145728), (nat_lit
  4504841446630179)), ((nat_lit 3145728), (nat_lit 282652370477619)), ((nat_lit 4194304), (nat_lit
  1246382727987))]
/-- The rows as pairs of natural numbers. -/
def V29 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C29 : Cols := ⟨[(nat_lit 1461501637330901621398359949384455952654063894528), (nat_lit
  1427247692704663075733402637622428134514098176), (nat_lit
  1393796573611358621462649410925017774949376), (nat_lit
  1361128170878427760415260126280181350401), (nat_lit 1327931189222091321198613167268168705),
  (nat_lit 5188491428435029831745469879942143), (nat_lit 1268889750375080065623288448001)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 18446745246521950208), (nat_lit 1152922677419245568), (nat_lit 72058766832439568),
  (nat_lit 4504767876305153), (nat_lit 282578800152593), (nat_lit 0), (nat_lit 1172812402961)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3444866883857),
  (nat_lit 0)]⟩
/-! ### The class 30: 5 lines -/

/-- The exponents of the class 30. -/
noncomputable def A30 : List (List ℕ) := [(nat_lit 273), (nat_lit 274), (nat_lit 289), (nat_lit
  529), (nat_lit 4113), (nat_lit 4114),
  (nat_lit 4129), (nat_lit 4368), (nat_lit 4369), (nat_lit 4384), (nat_lit 4624), (nat_lit 8209),
  (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit 65808), (nat_lit 65809), (nat_lit
  65824), (nat_lit 66049), (nat_lit 66064), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648),
  (nat_lit 69649), (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit
  70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 131329), (nat_lit 131344),
  (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 30 with the total power of the variables off the face, packed. -/
def tE30 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  273) (nat_lit 0) .leaf) (nat_lit
  274) (nat_lit 0) (.node .leaf (nat_lit 289) (nat_lit 0) .leaf)) (nat_lit 529) (nat_lit 0) (.node
  (.node .leaf (nat_lit 4113) (nat_lit 0) .leaf) (nat_lit 4114) (nat_lit 0) .leaf)) (nat_lit 4129)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 4368) (nat_lit 0) .leaf) (nat_lit 4369) (nat_lit
  0) (.node .leaf (nat_lit 4384) (nat_lit 0) .leaf)) (nat_lit 4624) (nat_lit 0) (.node (.node
  .leaf (nat_lit 8209) (nat_lit 0) .leaf) (nat_lit 8464) (nat_lit 0) .leaf))) (nat_lit 65793)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808)
  (nat_lit 0) (.node .leaf (nat_lit 65809) (nat_lit 0) .leaf)) (nat_lit 65824) (nat_lit 0) (.node
  (.node .leaf (nat_lit 66049) (nat_lit 0) .leaf) (nat_lit 66064) (nat_lit 0) .leaf)) (nat_lit
  69633) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69634) (nat_lit 0) .leaf) (nat_lit 69648)
  (nat_lit 0) .leaf) (nat_lit 69649) (nat_lit 0) (.node (.node .leaf (nat_lit 69664) (nat_lit 0)
  .leaf) (nat_lit 69888) (nat_lit 0) .leaf)))) (nat_lit 69889) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0) (.node .leaf
  (nat_lit 73729) (nat_lit 0) .leaf)) (nat_lit 73744) (nat_lit 0) (.node (.node .leaf (nat_lit
  73984) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) .leaf)) (nat_lit 131344) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 135169) (nat_lit 0) .leaf) (nat_lit 135184) (nat_lit 0)
  .leaf) (nat_lit 135424) (nat_lit 0) (.node (.node .leaf (nat_lit 1048593) (nat_lit 0) .leaf)
  (nat_lit 1048594) (nat_lit 0) .leaf))) (nat_lit 1048609) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit 1048834) (nat_lit 0) (.node .leaf (nat_lit
  1048848) (nat_lit 0) .leaf)) (nat_lit 1048849) (nat_lit 0) (.node (.node .leaf (nat_lit 1048864)
  (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) .leaf)) (nat_lit 1049104) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf) (nat_lit 1052674) (nat_lit 0) .leaf)
  (nat_lit 1052688) (nat_lit 0) (.node (.node .leaf (nat_lit 1052689) (nat_lit 0) .leaf) (nat_lit
  1052704) (nat_lit 0) .leaf))))) (nat_lit 1052928) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit 1052944) (nat_lit 0) (.node .leaf
  (nat_lit 1053184) (nat_lit 0) .leaf)) (nat_lit 1056769) (nat_lit 0) (.node (.node .leaf (nat_lit
  1056784) (nat_lit 0) .leaf) (nat_lit 1057024) (nat_lit 0) .leaf)) (nat_lit 1114113) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 1114114) (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0)
  .leaf) (nat_lit 1114129) (nat_lit 0) (.node (.node .leaf (nat_lit 1114144) (nat_lit 0) .leaf)
  (nat_lit 1114368) (nat_lit 0) .leaf))) (nat_lit 1114369) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit 1114624) (nat_lit 0) (.node .leaf (nat_lit
  1118208) (nat_lit 0) .leaf)) (nat_lit 1118209) (nat_lit 0) (.node (.node .leaf (nat_lit 1118224)
  (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) .leaf)) (nat_lit 1122304) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) .leaf)
  (nat_lit 1179904) (nat_lit 0) (.node (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit
  2097153) (nat_lit 0) .leaf)))) (nat_lit 2097154) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 2097168) (nat_lit 0) .leaf) (nat_lit 2097169) (nat_lit 0) (.node .leaf (nat_lit
  2097184) (nat_lit 0) .leaf)) (nat_lit 2097408) (nat_lit 0) (.node (.node .leaf (nat_lit 2097409)
  (nat_lit 0) .leaf) (nat_lit 2097424) (nat_lit 0) .leaf)) (nat_lit 2097664) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 2101248) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0) .leaf)
  (nat_lit 2101264) (nat_lit 0) (.node (.node .leaf (nat_lit 2101504) (nat_lit 0) .leaf) (nat_lit
  2105344) (nat_lit 0) .leaf))) (nat_lit 2162688) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) (.node .leaf (nat_lit
  2162944) (nat_lit 0) .leaf)) (nat_lit 2166784) (nat_lit 0) (.node (.node .leaf (nat_lit 2228224)
  (nat_lit 0) .leaf) (nat_lit 3145728) (nat_lit 0) .leaf)) (nat_lit 3145729) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 3145744) (nat_lit 0) .leaf) (nat_lit 3145984) (nat_lit 0) .leaf)
  (nat_lit 3149824) (nat_lit 0) (.node (.node .leaf (nat_lit 3211264) (nat_lit 0) .leaf) (nat_lit
  4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E30 : List (List ℕ) := (keysK tE30).map (digsK 6)
/-- The rows of the class 30, with the losses. -/
def U30 : List (List ℤ) := [[0, 0, 1, 1, 0, -1, 1], [0, 1, 0, 0, 1, -1, 1], [1, 0, 0, 1, 1, -1,
  1], [1, 0, 1, 0, 1, -1, 1],
  [1, 0, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, -1, 1], [1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 0, 0, -1, 1],
  [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, 4],
  [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0,
  0]]
/-- The completeness of the rows of the class 30. -/
def S30 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 3, 1], [0, 0,
  0, 3, 0, 1], [0, 0, 3, 0, 0, 1], [0, 3, 0,
  0, 0, 1], [3, 0, 0, 0, 0, 1]]), ([1, 0, 1, 1, 1, -2, 1], [[0, 1, 0, 0, 2, 1], [0, 1, 0, 2, 0,
  1], [0, 1, 2, 0, 0, 1], [0, 2, 0, 0, 2, 1], [0, 2, 0, 2, 0, 1], [0, 2, 2, 0, 0, 1], [2, 1, 0, 0,
  0, 1], [2, 2, 0, 0, 0, 1]]), ([1, 1, 0, 1, 1, -2, 1], [[0, 0, 1, 0, 2, 1], [0, 0, 1, 2, 0, 1],
  [0, 0, 2, 0, 2, 1], [0, 0, 2, 2, 0, 1], [0, 1, 1, 0, 1, 1], [0, 1, 1, 1, 0, 1], [1, 1, 1, 0, 0,
  1], [2, 0, 1, 0, 0, 1], [2, 0, 2, 0, 0, 1]]), ([1, 0, 0, 1, 1, -1, 1], [[0, 1, 2, 0, 1, 1], [0,
  1, 2, 1, 0, 1], [0, 2, 1, 0, 1, 1], [0, 2, 1, 1, 0, 1], [1, 1, 2, 0, 0, 1], [1, 2, 1, 0, 0,
  1]]), ([1, 1, 1, 0, 0, -1, 1], [[0, 0, 1, 0, 3, 1], [0, 0, 1, 3, 0, 1], [0, 1, 0, 0, 3, 1], [0,
  1, 0, 3, 0, 1], [1, 0, 0, 0, 2, 1], [1, 0, 0, 0, 3, 1], [1, 0, 0, 2, 0, 1], [1, 0, 0, 3, 0,
  1]]), ([1, 0, 1, 0, 1, -1, 1], [[0, 1, 0, 1, 1, 1], [0, 1, 0, 2, 1, 1], [0, 2, 0, 1, 1, 1], [1,
  1, 0, 1, 0, 1], [1, 2, 0, 1, 0, 1]]), ([1, 1, 0, 1, 0, -1, 1], [[0, 0, 1, 1, 1, 1], [0, 0, 1, 1,
  2, 1], [0, 0, 2, 1, 1, 1], [1, 0, 1, 0, 1, 1], [1, 0, 2, 0, 1, 1]]), ([1, 1, 1, 0, 1, -2, 1],
  [[0, 0, 1, 2, 1, 1], [0, 1, 1, 2, 0, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 2, 1, 1], [1, 0, 1, 1, 0,
  1], [1, 1, 0, 2, 0, 1], [2, 0, 0, 1, 0, 1], [2, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 0, -2, 1], [[0,
  1, 0, 1, 2, 1], [0, 1, 1, 0, 2, 1], [1, 0, 0, 1, 2, 1], [1, 0, 1, 0, 2, 1], [1, 1, 0, 0, 1, 1],
  [2, 0, 0, 0, 1, 1], [2, 0, 0, 0, 2, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[3, 0, 0, 1, 0, 1], [3, 0,
  1, 0, 0, 1]]), ([0, 1, 0, 0, 1, -1, 1], [[2, 0, 0, 1, 1, 1], [2, 0, 1, 0, 1, 1], [2, 1, 0, 1, 0,
  1], [2, 1, 1, 0, 0, 1]])]
theorem ok30 : FacetFamily.Ok 5 (A30.map fun a => (a, 1)) U30 ![24, 29, 29, 29, 29] 37 4 S30 :=
  by decide +kernel
/-- The facet family of the class 30. -/
noncomputable def F30 : FacetFamily 5 := FacetFamily.ofCheck (A30.map fun a => (a, 1)) U30 _ _ 4
  S30 ok30
/-- The packed raises of the exponents. -/
def As30 : List ℕ := [(nat_lit 19671723245906694144), (nat_lit 38118468492428648704), (nat_lit
  20824645923325874192),
  (nat_lit 19743782012739198977), (nat_lit 19604169246950555904), (nat_lit 38050914493472510464),
  (nat_lit 20757091924369735952), (nat_lit 1229482767261106177), (nat_lit 19676228013783060737),
  (nat_lit 2382405444680286225), (nat_lit 1301541534093611010), (nat_lit 19608674014826922497),
  (nat_lit 1233987535137472770), (nat_lit 18519083147287666944), (nat_lit 36965828393809621504),
  (nat_lit 1225260578184892432), (nat_lit 19672005824706846992), (nat_lit 2378183255604072480),
  (nat_lit 18591141914120171777), (nat_lit 1297319345017397265), (nat_lit 18451529148331528704),
  (nat_lit 36898274394853483264), (nat_lit 1157706579228754192), (nat_lit 19604451825750708752),
  (nat_lit 2310629256647934240), (nat_lit 76842668642078977), (nat_lit 18523587915164033537),
  (nat_lit 1229765346061259025), (nat_lit 148901435474583810), (nat_lit 18456033916207895297),
  (nat_lit 1162211347105120785), (nat_lit 81347436518445570), (nat_lit 18519365726087819792),
  (nat_lit 1225543156985045280), (nat_lit 18451811727131681552), (nat_lit 1157989158028907040),
  (nat_lit 77125247442231825)]
/-- The packed raises of all exponents. -/
def Es30 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 19671723245906694144)), ((nat_lit 0), (nat_lit
  38118468492428648704)),
  ((nat_lit 0), (nat_lit 20824645923325874192)), ((nat_lit 0), (nat_lit 19743782012739198977)),
  ((nat_lit 0), (nat_lit 19604169246950555904)), ((nat_lit 0), (nat_lit 38050914493472510464)),
  ((nat_lit 0), (nat_lit 20757091924369735952)), ((nat_lit 0), (nat_lit 1229482767261106177)),
  ((nat_lit 0), (nat_lit 19676228013783060737)), ((nat_lit 0), (nat_lit 2382405444680286225)),
  ((nat_lit 0), (nat_lit 1301541534093611010)), ((nat_lit 0), (nat_lit 19608674014826922497)),
  ((nat_lit 0), (nat_lit 1233987535137472770)), ((nat_lit 0), (nat_lit 18519083147287666944)),
  ((nat_lit 0), (nat_lit 36965828393809621504)), ((nat_lit 0), (nat_lit 1225260578184892432)),
  ((nat_lit 0), (nat_lit 19672005824706846992)), ((nat_lit 0), (nat_lit 2378183255604072480)),
  ((nat_lit 0), (nat_lit 18591141914120171777)), ((nat_lit 0), (nat_lit 1297319345017397265)),
  ((nat_lit 0), (nat_lit 18451529148331528704)), ((nat_lit 0), (nat_lit 36898274394853483264)),
  ((nat_lit 0), (nat_lit 1157706579228754192)), ((nat_lit 0), (nat_lit 19604451825750708752)),
  ((nat_lit 0), (nat_lit 2310629256647934240)), ((nat_lit 0), (nat_lit 76842668642078977)),
  ((nat_lit 0), (nat_lit 18523587915164033537)), ((nat_lit 0), (nat_lit 1229765346061259025)),
  ((nat_lit 0), (nat_lit 148901435474583810)), ((nat_lit 0), (nat_lit 18456033916207895297)),
  ((nat_lit 0), (nat_lit 1162211347105120785)), ((nat_lit 0), (nat_lit 81347436518445570)),
  ((nat_lit 0), (nat_lit 18519365726087819792)), ((nat_lit 0), (nat_lit 1225543156985045280)),
  ((nat_lit 0), (nat_lit 18451811727131681552)), ((nat_lit 0), (nat_lit 1157989158028907040)),
  ((nat_lit 0), (nat_lit 77125247442231825)), ((nat_lit 1048576), (nat_lit 19599665651886592272)),
  ((nat_lit 1048576), (nat_lit 38046410898408546832)), ((nat_lit 1048576), (nat_lit
  20752588329305772320)), ((nat_lit 1048576), (nat_lit 18518801741299917057)), ((nat_lit 1048576),
  (nat_lit 36965546987821871617)), ((nat_lit 1048576), (nat_lit 1224979172197142545)), ((nat_lit
  1048576), (nat_lit 19671724418719097105)), ((nat_lit 1048576), (nat_lit 2377901849616322593)),
  ((nat_lit 1048576), (nat_lit 18590860508132421890)), ((nat_lit 1048576), (nat_lit
  1297037939029647378)), ((nat_lit 1048576), (nat_lit 18451247742343778817)), ((nat_lit 1048576),
  (nat_lit 36897992988865733377)), ((nat_lit 1048576), (nat_lit 1157425173241004305)), ((nat_lit
  1048576), (nat_lit 19604170419762958865)), ((nat_lit 1048576), (nat_lit 2310347850660184353)),
  ((nat_lit 1048576), (nat_lit 76561262654329090)), ((nat_lit 1048576), (nat_lit
  18523306509176283650)), ((nat_lit 1048576), (nat_lit 1229483940073509138)), ((nat_lit 1048576),
  (nat_lit 148620029486833923)), ((nat_lit 1048576), (nat_lit 18455752510220145410)), ((nat_lit
  1048576), (nat_lit 1161929941117370898)), ((nat_lit 1048576), (nat_lit 81066030530695683)),
  ((nat_lit 1048576), (nat_lit 18447025553267565072)), ((nat_lit 1048576), (nat_lit
  36893770799789519632)), ((nat_lit 1048576), (nat_lit 1153202984164790560)), ((nat_lit 1048576),
  (nat_lit 19599948230686745120)), ((nat_lit 1048576), (nat_lit 2306125661583970608)), ((nat_lit
  1048576), (nat_lit 72339073578115345)), ((nat_lit 1048576), (nat_lit 18519084320100069905)),
  ((nat_lit 1048576), (nat_lit 1225261750997295393)), ((nat_lit 1048576), (nat_lit
  144397840410620178)), ((nat_lit 1048576), (nat_lit 4785074621977105)), ((nat_lit 1048576),
  (nat_lit 18451530321143931665)), ((nat_lit 1048576), (nat_lit 1157707752041157153)), ((nat_lit
  1048576), (nat_lit 76843841454481938)), ((nat_lit 1048576), (nat_lit 9289842498343698)),
  ((nat_lit 1048576), (nat_lit 18447308132067717920)), ((nat_lit 1048576), (nat_lit
  1153485562964943408)), ((nat_lit 1048576), (nat_lit 72621652378268193)), ((nat_lit 1048576),
  (nat_lit 5067653422129953)), ((nat_lit 2097152), (nat_lit 18446744147279815185)), ((nat_lit
  2097152), (nat_lit 36893489393801769745)), ((nat_lit 2097152), (nat_lit 1152921578177040673)),
  ((nat_lit 2097152), (nat_lit 19599666824698995233)), ((nat_lit 2097152), (nat_lit
  2305844255596220721)), ((nat_lit 2097152), (nat_lit 72057667590365458)), ((nat_lit 2097152),
  (nat_lit 18518802914112320018)), ((nat_lit 2097152), (nat_lit 1224980345009545506)), ((nat_lit
  2097152), (nat_lit 144116434422870291)), ((nat_lit 2097152), (nat_lit 4503668634227218)),
  ((nat_lit 2097152), (nat_lit 18451248915156181778)), ((nat_lit 2097152), (nat_lit
  1157426346053407266)), ((nat_lit 2097152), (nat_lit 76562435466732051)), ((nat_lit 2097152),
  (nat_lit 9008436510593811)), ((nat_lit 2097152), (nat_lit 281479558013473)), ((nat_lit 2097152),
  (nat_lit 18447026726079968033)), ((nat_lit 2097152), (nat_lit 1153204156977193521)), ((nat_lit
  2097152), (nat_lit 72340246390518306)), ((nat_lit 2097152), (nat_lit 4786247434380066)),
  ((nat_lit 2097152), (nat_lit 564058358166321)), ((nat_lit 3145728), (nat_lit 73570263586)),
  ((nat_lit 3145728), (nat_lit 18446745320092218146)), ((nat_lit 3145728), (nat_lit
  1152922750989443634)), ((nat_lit 3145728), (nat_lit 72058840402768419)), ((nat_lit 3145728),
  (nat_lit 4504841446630179)), ((nat_lit 3145728), (nat_lit 282652370416434)), ((nat_lit 4194304),
  (nat_lit 1246382666547))]
/-- The packed raises of the exponents of numerators. -/
def Et30 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 19599665651886592272)), ((nat_lit
  1048576), (nat_lit
  38046410898408546832)), ((nat_lit 1048576), (nat_lit 20752588329305772320)), ((nat_lit 1048576),
  (nat_lit 18518801741299917057)), ((nat_lit 1048576), (nat_lit 36965546987821871617)), ((nat_lit
  1048576), (nat_lit 1224979172197142545)), ((nat_lit 1048576), (nat_lit 19671724418719097105)),
  ((nat_lit 1048576), (nat_lit 2377901849616322593)), ((nat_lit 1048576), (nat_lit
  18590860508132421890)), ((nat_lit 1048576), (nat_lit 1297037939029647378)), ((nat_lit 1048576),
  (nat_lit 18451247742343778817)), ((nat_lit 1048576), (nat_lit 36897992988865733377)), ((nat_lit
  1048576), (nat_lit 1157425173241004305)), ((nat_lit 1048576), (nat_lit 19604170419762958865)),
  ((nat_lit 1048576), (nat_lit 2310347850660184353)), ((nat_lit 1048576), (nat_lit
  76561262654329090)), ((nat_lit 1048576), (nat_lit 18523306509176283650)), ((nat_lit 1048576),
  (nat_lit 1229483940073509138)), ((nat_lit 1048576), (nat_lit 148620029486833923)), ((nat_lit
  1048576), (nat_lit 18455752510220145410)), ((nat_lit 1048576), (nat_lit 1161929941117370898)),
  ((nat_lit 1048576), (nat_lit 81066030530695683)), ((nat_lit 1048576), (nat_lit
  18447025553267565072)), ((nat_lit 1048576), (nat_lit 36893770799789519632)), ((nat_lit 1048576),
  (nat_lit 1153202984164790560)), ((nat_lit 1048576), (nat_lit 19599948230686745120)), ((nat_lit
  1048576), (nat_lit 2306125661583970608)), ((nat_lit 1048576), (nat_lit 72339073578115345)),
  ((nat_lit 1048576), (nat_lit 18519084320100069905)), ((nat_lit 1048576), (nat_lit
  1225261750997295393)), ((nat_lit 1048576), (nat_lit 144397840410620178)), ((nat_lit 1048576),
  (nat_lit 4785074621977105)), ((nat_lit 1048576), (nat_lit 18451530321143931665)), ((nat_lit
  1048576), (nat_lit 1157707752041157153)), ((nat_lit 1048576), (nat_lit 76843841454481938)),
  ((nat_lit 1048576), (nat_lit 9289842498343698)), ((nat_lit 1048576), (nat_lit
  18447308132067717920)), ((nat_lit 1048576), (nat_lit 1153485562964943408)), ((nat_lit 1048576),
  (nat_lit 72621652378268193)), ((nat_lit 1048576), (nat_lit 5067653422129953)), ((nat_lit
  2097152), (nat_lit 18446744147279815185)), ((nat_lit 2097152), (nat_lit 36893489393801769745)),
  ((nat_lit 2097152), (nat_lit 1152921578177040673)), ((nat_lit 2097152), (nat_lit
  19599666824698995233)), ((nat_lit 2097152), (nat_lit 2305844255596220721)), ((nat_lit 2097152),
  (nat_lit 72057667590365458)), ((nat_lit 2097152), (nat_lit 18518802914112320018)), ((nat_lit
  2097152), (nat_lit 1224980345009545506)), ((nat_lit 2097152), (nat_lit 144116434422870291)),
  ((nat_lit 2097152), (nat_lit 4503668634227218)), ((nat_lit 2097152), (nat_lit
  18451248915156181778)), ((nat_lit 2097152), (nat_lit 1157426346053407266)), ((nat_lit 2097152),
  (nat_lit 76562435466732051)), ((nat_lit 2097152), (nat_lit 9008436510593811)), ((nat_lit
  2097152), (nat_lit 281479558013473)), ((nat_lit 2097152), (nat_lit 18447026726079968033)),
  ((nat_lit 2097152), (nat_lit 1153204156977193521)), ((nat_lit 2097152), (nat_lit
  72340246390518306)), ((nat_lit 2097152), (nat_lit 4786247434380066)), ((nat_lit 2097152),
  (nat_lit 564058358166321)), ((nat_lit 3145728), (nat_lit 73570263586)), ((nat_lit 3145728),
  (nat_lit 18446745320092218146)), ((nat_lit 3145728), (nat_lit 1152922750989443634)), ((nat_lit
  3145728), (nat_lit 72058840402768419)), ((nat_lit 3145728), (nat_lit 4504841446630179)),
  ((nat_lit 3145728), (nat_lit 282652370416434)), ((nat_lit 4194304), (nat_lit 1246382666547))]
/-- The rows as pairs of natural numbers. -/
def V30 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C30 : Cols := ⟨[(nat_lit 1461501637330901621398359949384455952655138684928), (nat_lit
  1427247692704663075733402637622427035002471424), (nat_lit
  1393796573611358621462649410926117285527553), (nat_lit
  1361128170878427760415260127378619236353), (nat_lit 1327931189222091321198613167269217280),
  (nat_lit 5188491428435029831744371442056191), (nat_lit 1268889750375080065623288448001)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 18446745246521954560), (nat_lit 1152922677419180048), (nat_lit 72058766832504833),
  (nat_lit 4504767876366593), (nat_lit 282578800152848), (nat_lit 0), (nat_lit 1172812402961)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3444866945297),
  (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
