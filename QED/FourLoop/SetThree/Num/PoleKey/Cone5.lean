/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 15 to 16 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleKey

/-! ### The class 15: 5 lines -/

/-- The exponents of the class 15. -/
noncomputable def A15 : List (List ℕ) := [(nat_lit 273), (nat_lit 274), (nat_lit 289), (nat_lit
  529), (nat_lit 4113), (nat_lit 4114),
  (nat_lit 4129), (nat_lit 4368), (nat_lit 4369), (nat_lit 4384), (nat_lit 4624), (nat_lit 8209),
  (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit 65808), (nat_lit 65809), (nat_lit
  65824), (nat_lit 66049), (nat_lit 66064), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648),
  (nat_lit 69649), (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit
  70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 131329), (nat_lit 131344),
  (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 15 with the total power of the variables off the face, packed. -/
def tE15 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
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
noncomputable def E15 : List (List ℕ) := (keysK tE15).map (digsK 6)
/-- The rows of the class 15, with the losses. -/
def U15 : List (List ℤ) := [[0, 0, 1, 1, 0, -1, 1], [0, 1, 0, 0, 1, -1, 1], [1, 0, 0, 1, 1, -1,
  1], [1, 0, 1, 0, 1, -1, 1],
  [1, 0, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, -1, 1], [1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 0, 0, -1, 1],
  [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, 4],
  [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0,
  0]]
/-- The completeness of the rows of the class 15. -/
def S15 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 3, 1], [0, 0,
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
theorem ok15 : FacetFamily.Ok 5 (A15.map fun a => (a, 1)) U15 ![24, 29, 29, 29, 29] 37 4 S15 :=
  by decide +kernel
/-- The facet family of the class 15. -/
noncomputable def F15 : FacetFamily 5 := FacetFamily.ofCheck (A15.map fun a => (a, 1)) U15 _ _ 4
  S15 ok15
/-- The packed raises of the exponents. -/
def As15 : List ℕ := [(nat_lit 19671723245906694144), (nat_lit 38118468492428648704), (nat_lit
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
def Es15 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 19671723245906694144)), ((nat_lit 0), (nat_lit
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
def Et15 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 19599665651886592272)), ((nat_lit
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
def V15 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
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
def C15 : Cols := ⟨[(nat_lit 1461501637330901621398359949384455952655138684928), (nat_lit
  1427247692704663075733402637622427035002471424), (nat_lit
  1393796573611358621462649410926117285527553), (nat_lit
  1361128170878427760415260127378619236353), (nat_lit 1327931189222091321198613167269217280),
  (nat_lit 5188491428435029831744371442056191), (nat_lit 1268889750375080065623288448001)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 18446745246521954560), (nat_lit 1152922677419180048), (nat_lit 72058766832504833),
  (nat_lit 4504767876366593), (nat_lit 282578800152848), (nat_lit 0), (nat_lit 1172812402961)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3444866945297),
  (nat_lit 0)]⟩
/-! ### The class 16: 6 lines -/

/-- The exponents of the class 16. -/
noncomputable def A16 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65793), (nat_lit 66049),
  (nat_lit 69648), (nat_lit 69888), (nat_lit
  70144), (nat_lit 73744), (nat_lit 73984), (nat_lit 131089), (nat_lit 131329), (nat_lit 135184),
  (nat_lit 135424), (nat_lit 1048593), (nat_lit 1048833), (nat_lit 1049089), (nat_lit 1052688),
  (nat_lit 1052928), (nat_lit 1053184), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113),
  (nat_lit 1114128), (nat_lit 1114129), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114624),
  (nat_lit 1118208), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649),
  (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097169), (nat_lit 2097409),
  (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944),
  (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 16 with the total power of the variables off the face, packed. -/
def tE16 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65553) (nat_lit 0) .leaf)
  (nat_lit 65793) (nat_lit 0) (.node .leaf (nat_lit 66049) (nat_lit 0) .leaf)) (nat_lit 69648)
  (nat_lit 0) (.node (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0)
  (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf))) (nat_lit 73984) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 131089) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) (.node .leaf
  (nat_lit 135184) (nat_lit 0) .leaf)) (nat_lit 135424) (nat_lit 0) (.node (.node .leaf (nat_lit
  1048593) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) .leaf))) (nat_lit 1049089) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052928)
  (nat_lit 0) (.node .leaf (nat_lit 1053184) (nat_lit 0) .leaf)) (nat_lit 1056784) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf) (nat_lit 1114113) (nat_lit 0) .leaf))
  (nat_lit 1114128) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf)
  (nat_lit 1114368) (nat_lit 0) (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf)) (nat_lit
  1114624) (nat_lit 0) (.node (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118224)
  (nat_lit 0) .leaf)))) (nat_lit 1118464) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0) (.node .leaf (nat_lit
  1179664) (nat_lit 0) .leaf)) (nat_lit 1179904) (nat_lit 0) (.node (.node .leaf (nat_lit 1183744)
  (nat_lit 0) .leaf) (nat_lit 2097169) (nat_lit 0) (.node .leaf (nat_lit 2097409) (nat_lit 0)
  .leaf))) (nat_lit 2101264) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2101504) (nat_lit 0)
  .leaf) (nat_lit 2162689) (nat_lit 0) (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf)) (nat_lit
  2162944) (nat_lit 0) (.node (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 16777233)
  (nat_lit 0) .leaf))) (nat_lit 16777473) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16777729) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) (.node .leaf (nat_lit 16781568)
  (nat_lit 0) .leaf)) (nat_lit 16781824) (nat_lit 0) (.node (.node .leaf (nat_lit 16785424)
  (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) .leaf)) (nat_lit 16842753) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf) (nat_lit 16842769) (nat_lit 0) (.node
  .leaf (nat_lit 16843008) (nat_lit 0) .leaf)) (nat_lit 16843009) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16843264) (nat_lit 0) .leaf) (nat_lit 16846848) (nat_lit 0) .leaf))))) (nat_lit
  16846864) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16847104)
  (nat_lit 0) .leaf) (nat_lit 16850944) (nat_lit 0) (.node .leaf (nat_lit 16908289) (nat_lit 0)
  .leaf)) (nat_lit 16908304) (nat_lit 0) (.node (.node .leaf (nat_lit 16908544) (nat_lit 0) .leaf)
  (nat_lit 16912384) (nat_lit 0) (.node .leaf (nat_lit 17825793) (nat_lit 0) .leaf))) (nat_lit
  17825808) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17825809) (nat_lit 0) .leaf) (nat_lit
  17826048) (nat_lit 0) (.node .leaf (nat_lit 17826049) (nat_lit 0) .leaf)) (nat_lit 17826304)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829904)
  (nat_lit 0) .leaf))) (nat_lit 17830144) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  17833984) (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) (.node .leaf (nat_lit 17891329)
  (nat_lit 0) .leaf)) (nat_lit 17891344) (nat_lit 0) (.node (.node .leaf (nat_lit 17891584)
  (nat_lit 0) .leaf) (nat_lit 17895424) (nat_lit 0) .leaf)) (nat_lit 17956864) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 18874369) (nat_lit 0) .leaf) (nat_lit 18874384) (nat_lit 0) (.node
  .leaf (nat_lit 18874624) (nat_lit 0) .leaf)) (nat_lit 18878464) (nat_lit 0) (.node (.node .leaf
  (nat_lit 18939904) (nat_lit 0) .leaf) (nat_lit 33554433) (nat_lit 0) .leaf)))) (nat_lit
  33554448) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 33554449) (nat_lit 0)
  .leaf) (nat_lit 33554688) (nat_lit 0) (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf))
  (nat_lit 33554944) (nat_lit 0) (.node (.node .leaf (nat_lit 33558528) (nat_lit 0) .leaf)
  (nat_lit 33558544) (nat_lit 0) .leaf)) (nat_lit 33558784) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33562624) (nat_lit 0) .leaf) (nat_lit 33619968) (nat_lit 0) (.node .leaf (nat_lit
  33619969) (nat_lit 0) .leaf)) (nat_lit 33619984) (nat_lit 0) (.node (.node .leaf (nat_lit
  33620224) (nat_lit 0) .leaf) (nat_lit 33624064) (nat_lit 0) .leaf))) (nat_lit 33685504) (nat_lit
  0) (.node (.node (.node (.node .leaf (nat_lit 34603008) (nat_lit 0) .leaf) (nat_lit 34603009)
  (nat_lit 0) (.node .leaf (nat_lit 34603024) (nat_lit 0) .leaf)) (nat_lit 34603264) (nat_lit 0)
  (.node (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf) (nat_lit 34668544) (nat_lit 0) .leaf))
  (nat_lit 35651584) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331649) (nat_lit 0) .leaf)
  (nat_lit 50331664) (nat_lit 0) (.node .leaf (nat_lit 50331904) (nat_lit 0) .leaf)) (nat_lit
  50335744) (nat_lit 0) (.node (.node .leaf (nat_lit 50397184) (nat_lit 0) .leaf) (nat_lit
  51380224) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E16 : List (List ℕ) := (keysK tE16).map (digsK 7)
/-- The rows of the class 16, with the losses. -/
def U16 : List (List ℤ) := [[-2, 0, 0, -1, 0, 0, 2], [0, -2, -1, 0, 0, 0, 2], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 1, 1, 0, 0, 1,
  -1, 1], [0, 1, 1, 0, 1, 0, -1, 1], [0, 1, 1, 0, 1, 1, -2, 1], [1, 0, 0, 1, 0, 1, -1, 1], [1, 0,
  0, 1, 1, 0, -1, 1], [1, 0, 0, 1, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2,
  1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0,
  0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0,
  0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 16. -/
def S16 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 3, 1],
  [0, 0, 0, 0, 3, 0, 1], [0, 0, 0, 3, 0, 0,
  1], [0, 0, 3, 0, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1], [3, 0, 0, 0, 0, 0, 1]]), ([1, 1, 1, 1, 0, 1,
  -2, 1], [[0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 2, 1, 0, 1], [0, 0, 0, 2, 2, 0,
  1], [0, 0, 2, 0, 1, 0, 1], [0, 0, 2, 0, 2, 0, 1], [0, 2, 0, 0, 1, 0, 1], [0, 2, 0, 0, 2, 0, 1],
  [2, 0, 0, 0, 1, 0, 1], [2, 0, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 1, 1, 1,
  1], [0, 0, 0, 2, 0, 1, 1], [0, 0, 0, 2, 0, 2, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 2, 0, 0, 1, 1],
  [0, 0, 2, 0, 0, 2, 1], [0, 1, 0, 0, 1, 1, 1], [0, 2, 0, 0, 0, 1, 1], [0, 2, 0, 0, 0, 2, 1], [1,
  0, 0, 0, 1, 1, 1], [2, 0, 0, 0, 0, 1, 1], [2, 0, 0, 0, 0, 2, 1]]), ([1, 1, 1, 1, 0, 0, -1, 1],
  [[0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 2, 1, 1], [0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 2, 1, 1], [0,
  1, 0, 0, 1, 2, 1], [0, 1, 0, 0, 2, 1, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 0, 0, 2, 1, 1]]), ([0,
  0, 0, 0, 1, 1, -1, 1], [[0, 0, 0, 3, 0, 1, 1], [0, 0, 0, 3, 1, 0, 1], [0, 0, 3, 0, 0, 1, 1], [0,
  0, 3, 0, 1, 0, 1], [0, 3, 0, 0, 0, 1, 1], [0, 3, 0, 0, 1, 0, 1], [3, 0, 0, 0, 0, 1, 1], [3, 0,
  0, 0, 1, 0, 1]]), ([0, 1, 1, 0, 0, 1, -1, 1], [[0, 0, 1, 1, 1, 0, 1], [0, 0, 1, 1, 2, 0, 1], [0,
  0, 1, 2, 1, 0, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 0, 1, 2, 0, 1], [0, 1, 0, 2, 1, 0, 1], [1, 0,
  1, 0, 1, 0, 1], [1, 0, 1, 0, 2, 0, 1], [1, 1, 0, 0, 1, 0, 1], [1, 1, 0, 0, 2, 0, 1], [2, 0, 1,
  0, 1, 0, 1], [2, 1, 0, 0, 1, 0, 1]]), ([0, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 2, 1, 1, 1], [0, 0,
  1, 1, 0, 1, 1], [0, 0, 1, 2, 0, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 2, 0, 1, 1], [1, 0, 1,
  0, 0, 1, 1], [1, 1, 0, 0, 0, 1, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 1, 0, 0, 1, 1], [2, 1, 0, 0,
  0, 1, 1]]), ([0, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 1, 0, 2, 1], [1, 0, 1,
  0, 0, 2, 1], [1, 1, 0, 0, 0, 2, 1]]), ([-2, 0, 0, -1, 0, 0, 2], [[1, 0, 2, 0, 0, 1, 1], [1, 0,
  2, 0, 1, 0, 1], [1, 2, 0, 0, 0, 1, 1], [1, 2, 0, 0, 1, 0, 1]]), ([1, 0, 0, 1, 0, 1, -1, 1], [[0,
  0, 2, 1, 1, 0, 1], [0, 2, 0, 1, 1, 0, 1]]), ([1, 0, 0, 1, 1, 1, -2, 1], [[0, 0, 2, 0, 1, 1, 1],
  [0, 0, 2, 1, 0, 1, 1], [0, 2, 0, 0, 1, 1, 1], [0, 2, 0, 1, 0, 1, 1]]), ([1, 0, 0, 1, 1, 0, -1,
  1], []), ([0, -2, -1, 0, 0, 0, 2], [])]
theorem ok16 : FacetFamily.Ok 6 (A16.map fun a => (a, 1)) U16 ![15, 15, 25, 25, 38, 38] 42 4 S16 :=
  by decide +kernel
/-- The facet family of the class 16. -/
noncomputable def F16 : FacetFamily 6 := FacetFamily.ofCheck (A16.map fun a => (a, 1)) U16 _ _ 4
  S16 ok16
/-- The packed raises of the exponents. -/
def As16 : List ℕ := [(nat_lit 80281383147949749501952), (nat_lit 75854164570259457114128),
  (nat_lit
  76149312775674204917760), (nat_lit 4741966166109135634433), (nat_lit 314747588418843246609),
  (nat_lit 609895793833591050241), (nat_lit 4760413210422819225600), (nat_lit
  333194632732526837776), (nat_lit 80282536368526083621120), (nat_lit 75855317790835791233296),
  (nat_lit 4743119386685469753601), (nat_lit 315900808995177365777), (nat_lit
  80280302267546254446592), (nat_lit 75853083689855962058768), (nat_lit 76148231895270709862400),
  (nat_lit 4740885285705640579073), (nat_lit 313666708015348191249), (nat_lit
  608814913430095994881), (nat_lit 4759332330019324170240), (nat_lit 332113752329031782416),
  (nat_lit 75559088705017548374304), (nat_lit 4723591461968291107074), (nat_lit
  80281455488122588565760), (nat_lit 296372884277998719250), (nat_lit 75854236910432296177936),
  (nat_lit 591521089692746522882), (nat_lit 19671723176934506785), (nat_lit
  4742038506281974698241), (nat_lit 314819928591682310417), (nat_lit 38118767490618097952),
  (nat_lit 75560241925593882493472), (nat_lit 4724744682544625226242), (nat_lit
  297526104854332838418), (nat_lit 20824943753268625953), (nat_lit 80280374607719093510400),
  (nat_lit 75853156030028801122576), (nat_lit 4740957625878479642881), (nat_lit
  313739048188187255057), (nat_lit 75559161045190387438112), (nat_lit 4723663802141130170882),
  (nat_lit 296445224450837783058), (nat_lit 19744063349773570593)]
/-- The packed raises of all exponents. -/
def Es16 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 80281383147949749501952)), ((nat_lit 0),
  (nat_lit
  75854164570259457114128)), ((nat_lit 0), (nat_lit 76149312775674204917760)), ((nat_lit 0),
  (nat_lit 4741966166109135634433)), ((nat_lit 0), (nat_lit 314747588418843246609)), ((nat_lit 0),
  (nat_lit 609895793833591050241)), ((nat_lit 0), (nat_lit 4760413210422819225600)), ((nat_lit 0),
  (nat_lit 333194632732526837776)), ((nat_lit 0), (nat_lit 80282536368526083621120)), ((nat_lit
  0), (nat_lit 75855317790835791233296)), ((nat_lit 0), (nat_lit 4743119386685469753601)),
  ((nat_lit 0), (nat_lit 315900808995177365777)), ((nat_lit 0), (nat_lit
  80280302267546254446592)), ((nat_lit 0), (nat_lit 75853083689855962058768)), ((nat_lit 0),
  (nat_lit 76148231895270709862400)), ((nat_lit 0), (nat_lit 4740885285705640579073)), ((nat_lit
  0), (nat_lit 313666708015348191249)), ((nat_lit 0), (nat_lit 608814913430095994881)), ((nat_lit
  0), (nat_lit 4759332330019324170240)), ((nat_lit 0), (nat_lit 332113752329031782416)), ((nat_lit
  0), (nat_lit 75559088705017548374304)), ((nat_lit 0), (nat_lit 4723591461968291107074)),
  ((nat_lit 0), (nat_lit 80281455488122588565760)), ((nat_lit 0), (nat_lit
  296372884277998719250)), ((nat_lit 0), (nat_lit 75854236910432296177936)), ((nat_lit 0),
  (nat_lit 591521089692746522882)), ((nat_lit 0), (nat_lit 19671723176934506785)), ((nat_lit 0),
  (nat_lit 4742038506281974698241)), ((nat_lit 0), (nat_lit 314819928591682310417)), ((nat_lit 0),
  (nat_lit 38118767490618097952)), ((nat_lit 0), (nat_lit 75560241925593882493472)), ((nat_lit 0),
  (nat_lit 4724744682544625226242)), ((nat_lit 0), (nat_lit 297526104854332838418)), ((nat_lit 0),
  (nat_lit 20824943753268625953)), ((nat_lit 0), (nat_lit 80280374607719093510400)), ((nat_lit 0),
  (nat_lit 75853156030028801122576)), ((nat_lit 0), (nat_lit 4740957625878479642881)), ((nat_lit
  0), (nat_lit 313739048188187255057)), ((nat_lit 0), (nat_lit 75559161045190387438112)),
  ((nat_lit 0), (nat_lit 4723663802141130170882)), ((nat_lit 0), (nat_lit 296445224450837783058)),
  ((nat_lit 0), (nat_lit 19744063349773570593)), ((nat_lit 16777216), (nat_lit
  80280230227613390540800)), ((nat_lit 16777216), (nat_lit 75853011649923098152976)), ((nat_lit
  16777216), (nat_lit 76148159855337845956608)), ((nat_lit 16777216), (nat_lit
  4740813245772776673281)), ((nat_lit 16777216), (nat_lit 313594668082484285457)), ((nat_lit
  16777216), (nat_lit 608742873497232089089)), ((nat_lit 16777216), (nat_lit
  4759260290086460264448)), ((nat_lit 16777216), (nat_lit 332041712396167876624)), ((nat_lit
  16777216), (nat_lit 75559016665084684468512)), ((nat_lit 16777216), (nat_lit
  4723519422035427201282)), ((nat_lit 16777216), (nat_lit 80281383448189724659968)), ((nat_lit
  16777216), (nat_lit 296300844345134813458)), ((nat_lit 16777216), (nat_lit
  75854164870499432272144)), ((nat_lit 16777216), (nat_lit 591449049759882617090)), ((nat_lit
  16777216), (nat_lit 19599683244070600993)), ((nat_lit 16777216), (nat_lit
  4741966466349110792449)), ((nat_lit 16777216), (nat_lit 314747888658818404625)), ((nat_lit
  16777216), (nat_lit 38046727557754192160)), ((nat_lit 16777216), (nat_lit
  75560169885661018587680)), ((nat_lit 16777216), (nat_lit 4724672642611761320450)), ((nat_lit
  16777216), (nat_lit 297454064921468932626)), ((nat_lit 16777216), (nat_lit
  20752903820404720161)), ((nat_lit 16777216), (nat_lit 75557935784681189413152)), ((nat_lit
  16777216), (nat_lit 4722438541631932145922)), ((nat_lit 16777216), (nat_lit
  80280302567786229604608)), ((nat_lit 16777216), (nat_lit 295219963941639758098)), ((nat_lit
  16777216), (nat_lit 75853083990095937216784)), ((nat_lit 16777216), (nat_lit
  590368169356387561730)), ((nat_lit 16777216), (nat_lit 18518802840575545633)), ((nat_lit
  16777216), (nat_lit 4740885585945615737089)), ((nat_lit 16777216), (nat_lit
  313667008255323349265)), ((nat_lit 16777216), (nat_lit 36965847154259136800)), ((nat_lit
  16777216), (nat_lit 1224979103226073634)), ((nat_lit 16777216), (nat_lit
  75559089005257523532320)), ((nat_lit 16777216), (nat_lit 4723591762208266265090)), ((nat_lit
  16777216), (nat_lit 296373184517973877266)), ((nat_lit 16777216), (nat_lit
  19672023416909664801)), ((nat_lit 16777216), (nat_lit 2378199679560192802)), ((nat_lit
  16777216), (nat_lit 75558008124854028476960)), ((nat_lit 16777216), (nat_lit
  4722510881804771209730)), ((nat_lit 16777216), (nat_lit 295292304114478821906)), ((nat_lit
  16777216), (nat_lit 18591143013414609441)), ((nat_lit 16777216), (nat_lit 1297319276065137442)),
  ((nat_lit 33554432), (nat_lit 75557863744748325507360)), ((nat_lit 33554432), (nat_lit
  4722366501699068240130)), ((nat_lit 33554432), (nat_lit 80280230527853365698816)), ((nat_lit
  33554432), (nat_lit 295147924008775852306)), ((nat_lit 33554432), (nat_lit
  75853011950163073310992)), ((nat_lit 33554432), (nat_lit 590296129423523655938)), ((nat_lit
  33554432), (nat_lit 18446762907711639841)), ((nat_lit 33554432), (nat_lit
  4740813546012751831297)), ((nat_lit 33554432), (nat_lit 313594968322459443473)), ((nat_lit
  33554432), (nat_lit 36893807221395231008)), ((nat_lit 33554432), (nat_lit 1152939170362167842)),
  ((nat_lit 33554432), (nat_lit 75559016965324659626528)), ((nat_lit 33554432), (nat_lit
  4723519722275402359298)), ((nat_lit 33554432), (nat_lit 296301144585109971474)), ((nat_lit
  33554432), (nat_lit 19599983484045759009)), ((nat_lit 33554432), (nat_lit 2306159746696287010)),
  ((nat_lit 33554432), (nat_lit 72058766867112482)), ((nat_lit 33554432), (nat_lit
  75557936084921164571168)), ((nat_lit 33554432), (nat_lit 4722438841871907303938)), ((nat_lit
  33554432), (nat_lit 295220264181614916114)), ((nat_lit 33554432), (nat_lit
  18519103080550703649)), ((nat_lit 33554432), (nat_lit 1225279343201231650)), ((nat_lit
  33554432), (nat_lit 144398939706176290)), ((nat_lit 50331648), (nat_lit
  75557864044988300665376)), ((nat_lit 50331648), (nat_lit 4722366801939043398146)), ((nat_lit
  50331648), (nat_lit 295148224248751010322)), ((nat_lit 50331648), (nat_lit
  18447063147686797857)), ((nat_lit 50331648), (nat_lit 1153239410337325858)), ((nat_lit
  50331648), (nat_lit 72359006842270498))]
/-- The packed raises of the exponents of numerators. -/
def Et16 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 80280230227613390540800)), ((nat_lit
  16777216), (nat_lit
  75853011649923098152976)), ((nat_lit 16777216), (nat_lit 76148159855337845956608)), ((nat_lit
  16777216), (nat_lit 4740813245772776673281)), ((nat_lit 16777216), (nat_lit
  313594668082484285457)), ((nat_lit 16777216), (nat_lit 608742873497232089089)), ((nat_lit
  16777216), (nat_lit 4759260290086460264448)), ((nat_lit 16777216), (nat_lit
  332041712396167876624)), ((nat_lit 16777216), (nat_lit 75559016665084684468512)), ((nat_lit
  16777216), (nat_lit 4723519422035427201282)), ((nat_lit 16777216), (nat_lit
  80281383448189724659968)), ((nat_lit 16777216), (nat_lit 296300844345134813458)), ((nat_lit
  16777216), (nat_lit 75854164870499432272144)), ((nat_lit 16777216), (nat_lit
  591449049759882617090)), ((nat_lit 16777216), (nat_lit 19599683244070600993)), ((nat_lit
  16777216), (nat_lit 4741966466349110792449)), ((nat_lit 16777216), (nat_lit
  314747888658818404625)), ((nat_lit 16777216), (nat_lit 38046727557754192160)), ((nat_lit
  16777216), (nat_lit 75560169885661018587680)), ((nat_lit 16777216), (nat_lit
  4724672642611761320450)), ((nat_lit 16777216), (nat_lit 297454064921468932626)), ((nat_lit
  16777216), (nat_lit 20752903820404720161)), ((nat_lit 16777216), (nat_lit
  75557935784681189413152)), ((nat_lit 16777216), (nat_lit 4722438541631932145922)), ((nat_lit
  16777216), (nat_lit 80280302567786229604608)), ((nat_lit 16777216), (nat_lit
  295219963941639758098)), ((nat_lit 16777216), (nat_lit 75853083990095937216784)), ((nat_lit
  16777216), (nat_lit 590368169356387561730)), ((nat_lit 16777216), (nat_lit
  18518802840575545633)), ((nat_lit 16777216), (nat_lit 4740885585945615737089)), ((nat_lit
  16777216), (nat_lit 313667008255323349265)), ((nat_lit 16777216), (nat_lit
  36965847154259136800)), ((nat_lit 16777216), (nat_lit 1224979103226073634)), ((nat_lit
  16777216), (nat_lit 75559089005257523532320)), ((nat_lit 16777216), (nat_lit
  4723591762208266265090)), ((nat_lit 16777216), (nat_lit 296373184517973877266)), ((nat_lit
  16777216), (nat_lit 19672023416909664801)), ((nat_lit 16777216), (nat_lit 2378199679560192802)),
  ((nat_lit 16777216), (nat_lit 75558008124854028476960)), ((nat_lit 16777216), (nat_lit
  4722510881804771209730)), ((nat_lit 16777216), (nat_lit 295292304114478821906)), ((nat_lit
  16777216), (nat_lit 18591143013414609441)), ((nat_lit 16777216), (nat_lit 1297319276065137442)),
  ((nat_lit 33554432), (nat_lit 75557863744748325507360)), ((nat_lit 33554432), (nat_lit
  4722366501699068240130)), ((nat_lit 33554432), (nat_lit 80280230527853365698816)), ((nat_lit
  33554432), (nat_lit 295147924008775852306)), ((nat_lit 33554432), (nat_lit
  75853011950163073310992)), ((nat_lit 33554432), (nat_lit 590296129423523655938)), ((nat_lit
  33554432), (nat_lit 18446762907711639841)), ((nat_lit 33554432), (nat_lit
  4740813546012751831297)), ((nat_lit 33554432), (nat_lit 313594968322459443473)), ((nat_lit
  33554432), (nat_lit 36893807221395231008)), ((nat_lit 33554432), (nat_lit 1152939170362167842)),
  ((nat_lit 33554432), (nat_lit 75559016965324659626528)), ((nat_lit 33554432), (nat_lit
  4723519722275402359298)), ((nat_lit 33554432), (nat_lit 296301144585109971474)), ((nat_lit
  33554432), (nat_lit 19599983484045759009)), ((nat_lit 33554432), (nat_lit 2306159746696287010)),
  ((nat_lit 33554432), (nat_lit 72058766867112482)), ((nat_lit 33554432), (nat_lit
  75557936084921164571168)), ((nat_lit 33554432), (nat_lit 4722438841871907303938)), ((nat_lit
  33554432), (nat_lit 295220264181614916114)), ((nat_lit 33554432), (nat_lit
  18519103080550703649)), ((nat_lit 33554432), (nat_lit 1225279343201231650)), ((nat_lit
  33554432), (nat_lit 144398939706176290)), ((nat_lit 50331648), (nat_lit
  75557864044988300665376)), ((nat_lit 50331648), (nat_lit 4722366801939043398146)), ((nat_lit
  50331648), (nat_lit 295148224248751010322)), ((nat_lit 50331648), (nat_lit
  18447063147686797857)), ((nat_lit 50331648), (nat_lit 1153239410337325858)), ((nat_lit
  50331648), (nat_lit 72359006842270498))]
/-- The rows as pairs of natural numbers. -/
def V16 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C16 : Cols := ⟨[(nat_lit 1569275433846670189599148415457052050126980309696093618174), (nat_lit
  1532495540865887498559406682284545177447157851567945728), (nat_lit
  1496577676625484789300228402937467640546404308352000), (nat_lit
  1461501635971103977858820278817674468236017532927), (nat_lit
  1427246332907018267305191802174367439678078976), (nat_lit
  1392436774669743629217157000481387268014080), (nat_lit
  5440527588062689840852337824830212540418), (nat_lit 1330527338889299954891005307651096576)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 75557864026154297458686), (nat_lit 4722366783105040191456), (nat_lit
  295148205414747803632), (nat_lit 18447044313683591167), (nat_lit 1153220576334119168), (nat_lit
  72340172839063808), (nat_lit 0), (nat_lit 300239975158016)], [(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 881885922267358), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleKey
