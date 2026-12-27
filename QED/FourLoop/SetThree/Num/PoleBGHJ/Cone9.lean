/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 28 to 29 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-! ### The class 28: 5 lines -/

/-- The exponents of the class 28. -/
noncomputable def A28 : List (List ℕ) := [(nat_lit 273), (nat_lit 274), (nat_lit 289), (nat_lit
  529), (nat_lit 4113), (nat_lit 4114),
  (nat_lit 4129), (nat_lit 4368), (nat_lit 4369), (nat_lit 4384), (nat_lit 4624), (nat_lit 8209),
  (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit 65808), (nat_lit 65809), (nat_lit
  65824), (nat_lit 66049), (nat_lit 66064), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648),
  (nat_lit 69649), (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit
  70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 131329), (nat_lit 131344),
  (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 28 with the total power of the variables off the face, packed. -/
def tE28 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  273) (nat_lit 0) .leaf) (nat_lit
  274) (nat_lit 0) (.node .leaf (nat_lit 289) (nat_lit 0) .leaf)) (nat_lit 529) (nat_lit 0) (.node
  (.node .leaf (nat_lit 4113) (nat_lit 0) .leaf) (nat_lit 4114) (nat_lit 0) .leaf)) (nat_lit 4129)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 4368) (nat_lit 0) .leaf) (nat_lit 4369) (nat_lit
  0) .leaf) (nat_lit 4384) (nat_lit 0) (.node (.node .leaf (nat_lit 4624) (nat_lit 0) .leaf)
  (nat_lit 8209) (nat_lit 0) .leaf))) (nat_lit 8464) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf) (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit
  0) (.node (.node .leaf (nat_lit 65809) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) .leaf))
  (nat_lit 66049) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 66064) (nat_lit 0) .leaf)
  (nat_lit 69633) (nat_lit 0) .leaf) (nat_lit 69634) (nat_lit 0) (.node (.node .leaf (nat_lit
  69648) (nat_lit 0) .leaf) (nat_lit 69649) (nat_lit 0) .leaf)))) (nat_lit 69664) (nat_lit 0)
  (.node (.node (.node (.node (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 69889)
  (nat_lit 0) (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf)) (nat_lit 70144) (nat_lit 0) (.node
  (.node .leaf (nat_lit 73729) (nat_lit 0) .leaf) (nat_lit 73744) (nat_lit 0) .leaf)) (nat_lit
  73984) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit
  131344) (nat_lit 0) .leaf) (nat_lit 135169) (nat_lit 0) (.node (.node .leaf (nat_lit 135184)
  (nat_lit 0) .leaf) (nat_lit 135424) (nat_lit 0) .leaf))) (nat_lit 1048593) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 1048594) (nat_lit 0) .leaf) (nat_lit 1048609) (nat_lit 0)
  .leaf) (nat_lit 1048833) (nat_lit 0) (.node (.node .leaf (nat_lit 1048834) (nat_lit 0) .leaf)
  (nat_lit 1048848) (nat_lit 0) .leaf)) (nat_lit 1048849) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 1048864) (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) .leaf) (nat_lit 1049104)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf) (nat_lit 1052674) (nat_lit
  0) .leaf))))) (nat_lit 1052688) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1052689) (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) (.node .leaf (nat_lit
  1052928) (nat_lit 0) .leaf)) (nat_lit 1052929) (nat_lit 0) (.node (.node .leaf (nat_lit 1052944)
  (nat_lit 0) .leaf) (nat_lit 1053184) (nat_lit 0) .leaf)) (nat_lit 1056769) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf) (nat_lit 1057024) (nat_lit 0) .leaf)
  (nat_lit 1114113) (nat_lit 0) (.node (.node .leaf (nat_lit 1114114) (nat_lit 0) .leaf) (nat_lit
  1114128) (nat_lit 0) .leaf))) (nat_lit 1114129) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit 1114624) (nat_lit
  0) .leaf)) (nat_lit 1118208) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1118209) (nat_lit
  0) .leaf) (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0) .leaf)))) (nat_lit 1179664)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf)
  (nat_lit 1183744) (nat_lit 0) (.node .leaf (nat_lit 2097153) (nat_lit 0) .leaf)) (nat_lit
  2097154) (nat_lit 0) (.node (.node .leaf (nat_lit 2097168) (nat_lit 0) .leaf) (nat_lit 2097169)
  (nat_lit 0) .leaf)) (nat_lit 2097184) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2097408)
  (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) .leaf) (nat_lit 2097424) (nat_lit 0) (.node
  (.node .leaf (nat_lit 2097664) (nat_lit 0) .leaf) (nat_lit 2101248) (nat_lit 0) .leaf)))
  (nat_lit 2101249) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2101264) (nat_lit 0)
  .leaf) (nat_lit 2101504) (nat_lit 0) .leaf) (nat_lit 2105344) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2162688) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) .leaf)) (nat_lit 2162704)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2162944) (nat_lit 0) .leaf) (nat_lit 2166784)
  (nat_lit 0) .leaf) (nat_lit 2228224) (nat_lit 0) (.node (.node .leaf (nat_lit 3145728) (nat_lit
  0) .leaf) (nat_lit 3145744) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E28 : List (List ℕ) := (keysK tE28).map (digsK 6)
/-- The rows of the class 28, with the losses. -/
def U28 : List (List ℤ) := [[0, 0, 1, 1, 0, -1, 1], [0, 1, 0, 0, 1, -1, 1], [1, 0, 0, 1, 1, -1,
  1], [1, 0, 1, 0, 1, -1, 1],
  [1, 0, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, -1, 1], [1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 0, 0, -1, 1],
  [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, 4],
  [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0,
  0]]
/-- The completeness of the rows of the class 28. -/
def S28 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 3, 1], [0, 0,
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
theorem ok28 : FacetFamily.Ok 5 (A28.map fun a => (a, 1)) U28 ![24, 29, 29, 29, 29] 37 4 S28 :=
  by decide +kernel
/-- The facet family of the class 28. -/
noncomputable def F28 : FacetFamily 5 := FacetFamily.ofCheck (A28.map fun a => (a, 1)) U28 _ _ 4
  S28 ok28
/-- The packed raises of the exponents. -/
def As28 : List ℕ := [(nat_lit 19671723245906694144), (nat_lit 38118468492428648704), (nat_lit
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
def Es28 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 19671723245906694144)), ((nat_lit 0), (nat_lit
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
  ((nat_lit 3145728), (nat_lit 1152922750989443634))]
/-- The packed raises of the exponents of numerators. -/
def Et28 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 19599665651886592272)), ((nat_lit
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
  (nat_lit 1152922750989443634))]
/-- The rows as pairs of natural numbers. -/
def V28 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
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
def C28 : Cols := ⟨[(nat_lit 1461501637330901621398359949384455952655138684928), (nat_lit
  1427247692704663075733402637622427035002471424), (nat_lit
  1393796573611358621462649410926117285527553), (nat_lit
  1361128170878427760415260127378619236353), (nat_lit 1327931189222091321198613167269217280),
  (nat_lit 5188491428435029831744371442056191), (nat_lit 1268889750375080065623288448001)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 18446745246521954560), (nat_lit 1152922677419180048), (nat_lit 72058766832504833),
  (nat_lit 4504767876366593), (nat_lit 282578800152848), (nat_lit 0), (nat_lit 1172812402961)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3444866945297),
  (nat_lit 0)]⟩
/-! ### The class 29: 6 lines -/

/-- The exponents of the class 29. -/
noncomputable def A29 : List (List ℕ) := [(nat_lit 1048593), (nat_lit 1048833), (nat_lit 1049089),
  (nat_lit 1052688), (nat_lit 1052928),
  (nat_lit 1053184), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128),
  (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114624), (nat_lit 1118208), (nat_lit 1118224),
  (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1179904),
  (nat_lit 1183744), (nat_lit 2097169), (nat_lit 2097409), (nat_lit 2101264), (nat_lit 2101504),
  (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 29 with the total power of the variables off the face, packed. -/
def tE29 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1048593) (nat_lit 0) .leaf)
  (nat_lit 1048833) (nat_lit 0) (.node .leaf (nat_lit 1049089) (nat_lit 0) .leaf)) (nat_lit
  1052688) (nat_lit 0) (.node (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf) (nat_lit 1053184)
  (nat_lit 0) .leaf)) (nat_lit 1056784) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1057024)
  (nat_lit 0) .leaf) (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) (.node
  (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369) (nat_lit 0) .leaf)))
  (nat_lit 1114624) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1118208) (nat_lit 0)
  .leaf) (nat_lit 1118224) (nat_lit 0) (.node .leaf (nat_lit 1118464) (nat_lit 0) .leaf)) (nat_lit
  1122304) (nat_lit 0) (.node (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664)
  (nat_lit 0) .leaf)) (nat_lit 1179904) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1183744)
  (nat_lit 0) .leaf) (nat_lit 2097169) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) (.node
  (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf) (nat_lit 2101504) (nat_lit 0) .leaf))))
  (nat_lit 2162689) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 2162704)
  (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) (.node .leaf (nat_lit 2166784) (nat_lit 0)
  .leaf)) (nat_lit 16777233) (nat_lit 0) (.node (.node .leaf (nat_lit 16777473) (nat_lit 0) .leaf)
  (nat_lit 16777729) (nat_lit 0) .leaf)) (nat_lit 16781328) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 16781568) (nat_lit 0) .leaf) (nat_lit 16781824) (nat_lit 0) .leaf) (nat_lit 16785424)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16785664) (nat_lit 0) .leaf) (nat_lit 16842753)
  (nat_lit 0) .leaf))) (nat_lit 16842768) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16843008) (nat_lit 0) .leaf) (nat_lit 16843009) (nat_lit 0) (.node .leaf (nat_lit 16843264)
  (nat_lit 0) .leaf)) (nat_lit 16846848) (nat_lit 0) (.node (.node .leaf (nat_lit 16846864)
  (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit 0) .leaf)) (nat_lit 16850944) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 16908289) (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0) .leaf)
  (nat_lit 16908544) (nat_lit 0) (.node (.node .leaf (nat_lit 16912384) (nat_lit 0) .leaf)
  (nat_lit 17825793) (nat_lit 0) .leaf))))) (nat_lit 17825808) (nat_lit 0) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 17825809) (nat_lit 0) .leaf) (nat_lit 17826048) (nat_lit 0)
  (.node .leaf (nat_lit 17826049) (nat_lit 0) .leaf)) (nat_lit 17826304) (nat_lit 0) (.node (.node
  .leaf (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829904) (nat_lit 0) .leaf)) (nat_lit
  17830144) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17833984) (nat_lit 0) .leaf) (nat_lit
  17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0) (.node (.node .leaf (nat_lit
  17891344) (nat_lit 0) .leaf) (nat_lit 17891584) (nat_lit 0) .leaf))) (nat_lit 17895424) (nat_lit
  0) (.node (.node (.node (.node .leaf (nat_lit 17956864) (nat_lit 0) .leaf) (nat_lit 18874369)
  (nat_lit 0) (.node .leaf (nat_lit 18874384) (nat_lit 0) .leaf)) (nat_lit 18874624) (nat_lit 0)
  (.node (.node .leaf (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit 0) .leaf))
  (nat_lit 33554433) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33554448) (nat_lit 0) .leaf)
  (nat_lit 33554449) (nat_lit 0) .leaf) (nat_lit 33554688) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33554689) (nat_lit 0) .leaf) (nat_lit 33554944) (nat_lit 0) .leaf)))) (nat_lit
  33558528) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 33558544) (nat_lit 0)
  .leaf) (nat_lit 33558784) (nat_lit 0) (.node .leaf (nat_lit 33562624) (nat_lit 0) .leaf))
  (nat_lit 33619968) (nat_lit 0) (.node (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf)
  (nat_lit 33619984) (nat_lit 0) .leaf)) (nat_lit 33620224) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33624064) (nat_lit 0) .leaf) (nat_lit 33685504) (nat_lit 0) .leaf) (nat_lit 34603008)
  (nat_lit 0) (.node (.node .leaf (nat_lit 34603009) (nat_lit 0) .leaf) (nat_lit 34603024)
  (nat_lit 0) .leaf))) (nat_lit 34603264) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  34607104) (nat_lit 0) .leaf) (nat_lit 34668544) (nat_lit 0) .leaf) (nat_lit 35651584) (nat_lit
  0) (.node (.node .leaf (nat_lit 50331648) (nat_lit 0) .leaf) (nat_lit 50331649) (nat_lit 0)
  .leaf)) (nat_lit 50331664) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331904) (nat_lit 0)
  .leaf) (nat_lit 50335744) (nat_lit 0) .leaf) (nat_lit 50397184) (nat_lit 0) (.node (.node .leaf
  (nat_lit 51380224) (nat_lit 0) .leaf) (nat_lit 67108864) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E29 : List (List ℕ) := (keysK tE29).map (digsK 7)
/-- The rows of the class 29, with the losses. -/
def U29 : List (List ℤ) := [[-2, -2, -1, -1, -1, 0, 4], [-2, 0, 0, -1, 0, 0, 2], [0, -2, -1, 0, 0,
  0, 2], [0, 0, 0, 0, 0,
  1, -1, 1], [0, 1, 1, 0, 1, 0, -1, 1], [1, 0, 0, 1, 1, 0, -1, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1,
  1, 1, 1, 1, 0, -2, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0,
  0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 29. -/
def S29 : List (List ℤ × List (List ℤ)) := [([-2, -2, -1, -1, -1, 0, 4], [[0, 2, 0, 0, 0, 0, 1],
  [0, 2, 0, 0, 0, 2, 1], [2, 0, 0, 0, 0, 0,
  1], [2, 0, 0, 0, 0, 2, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 0, 2, 0, 1], [0, 0, 0, 0, 2,
  2, 1], [0, 0, 0, 2, 0, 0, 1], [0, 0, 0, 2, 0, 2, 1], [0, 0, 2, 0, 0, 0, 1], [0, 0, 2, 0, 0, 2,
  1]]), ([-2, 0, 0, -1, 0, 0, 2], [[0, 0, 0, 2, 2, 0, 1], [0, 0, 2, 2, 0, 0, 1], [0, 1, 0, 2, 0,
  0, 1], [0, 1, 0, 2, 0, 1, 1], [1, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 0, 0, 2, 0,
  1], [1, 0, 0, 0, 2, 1, 1], [1, 0, 1, 0, 0, 0, 1], [1, 0, 1, 0, 0, 2, 1], [1, 0, 2, 0, 0, 0, 1],
  [1, 0, 2, 0, 0, 1, 1], [1, 1, 0, 0, 0, 0, 1], [1, 1, 0, 0, 0, 2, 1]]), ([0, 1, 1, 0, 1, 0, -1,
  1], [[0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 2, 1, 0, 1], [0, 0, 0, 2, 1, 1, 1],
  [0, 0, 1, 1, 0, 0, 1], [0, 0, 1, 1, 0, 2, 1], [0, 0, 1, 2, 0, 0, 1], [0, 0, 1, 2, 0, 1, 1], [0,
  1, 0, 1, 0, 0, 1], [0, 1, 0, 1, 0, 2, 1]]), ([0, -2, -1, 0, 0, 0, 2], [[0, 0, 2, 0, 2, 0, 1],
  [0, 1, 0, 0, 1, 0, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 0, 2, 0, 1], [0, 1, 0, 0, 2, 1, 1]]),
  ([1, 0, 0, 1, 1, 0, -1, 1], [[0, 0, 1, 0, 1, 0, 1], [0, 0, 1, 0, 1, 2, 1], [0, 0, 2, 0, 1, 0,
  1], [0, 0, 2, 0, 1, 1, 1], [0, 0, 2, 1, 0, 0, 1], [0, 0, 2, 1, 0, 1, 1]]), ([1, 1, 1, 1, 0, 0,
  -1, 1], [[0, 0, 0, 1, 3, 0, 1], [0, 0, 1, 0, 3, 0, 1]]), ([0, 0, 0, 0, 0, 1, -1, 1], [[0, 0, 0,
  1, 1, 1, 1], [0, 0, 0, 1, 2, 1, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 1,
  0, 1, 1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 1, 0, 0,
  1, 1], [1, 1, 0, 0, 0, 1, 1]])]
theorem ok29 : FacetFamily.Ok 6 (A29.map fun a => (a, 1)) U29 ![9, 9, 16, 16, 21, 37] 29 4 S29 :=
  by decide +kernel
/-- The facet family of the class 29. -/
noncomputable def F29 : FacetFamily 6 := FacetFamily.ofCheck (A29.map fun a => (a, 1)) U29 _ _ 4
  S29 ok29
/-- The packed raises of the exponents. -/
def As29 : List ℕ := [(nat_lit 76842668658786304), (nat_lit 76578785868120321), (nat_lit
  76596378339442688), (nat_lit
  72340168543043601), (nat_lit 72076285752377618), (nat_lit 72093878223699985), (nat_lit
  72341268340932608), (nat_lit 72077385550266625), (nat_lit 76561262385824257), (nat_lit
  72339137734180897), (nat_lit 72075254943514914), (nat_lit 76578854857146624), (nat_lit
  72092847414837281), (nat_lit 72058762270081554), (nat_lit 72340237532069904), (nat_lit
  72076354741403921), (nat_lit 72059862067970561), (nat_lit 76561331374850560), (nat_lit
  72339206723207200), (nat_lit 72075323932541217), (nat_lit 72058831259107857), (nat_lit
  148900262696718336), (nat_lit 148636379906052353), (nat_lit 144397762580975633), (nat_lit
  144133879790309650), (nat_lit 148618856423756289), (nat_lit 144396731772112929), (nat_lit
  144132848981446946), (nat_lit 144116356308013586)]
/-- The packed raises of all exponents. -/
def Es29 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 76842668658786304)), ((nat_lit 0), (nat_lit
  76578785868120321)),
  ((nat_lit 0), (nat_lit 76596378339442688)), ((nat_lit 0), (nat_lit 72340168543043601)),
  ((nat_lit 0), (nat_lit 72076285752377618)), ((nat_lit 0), (nat_lit 72093878223699985)),
  ((nat_lit 0), (nat_lit 72341268340932608)), ((nat_lit 0), (nat_lit 72077385550266625)),
  ((nat_lit 0), (nat_lit 76561262385824257)), ((nat_lit 0), (nat_lit 72339137734180897)),
  ((nat_lit 0), (nat_lit 72075254943514914)), ((nat_lit 0), (nat_lit 76578854857146624)),
  ((nat_lit 0), (nat_lit 72092847414837281)), ((nat_lit 0), (nat_lit 72058762270081554)),
  ((nat_lit 0), (nat_lit 72340237532069904)), ((nat_lit 0), (nat_lit 72076354741403921)),
  ((nat_lit 0), (nat_lit 72059862067970561)), ((nat_lit 0), (nat_lit 76561331374850560)),
  ((nat_lit 0), (nat_lit 72339206723207200)), ((nat_lit 0), (nat_lit 72075323932541217)),
  ((nat_lit 0), (nat_lit 72058831259107857)), ((nat_lit 0), (nat_lit 148900262696718336)),
  ((nat_lit 0), (nat_lit 148636379906052353)), ((nat_lit 0), (nat_lit 144397762580975633)),
  ((nat_lit 0), (nat_lit 144133879790309650)), ((nat_lit 0), (nat_lit 148618856423756289)),
  ((nat_lit 0), (nat_lit 144396731772112929)), ((nat_lit 0), (nat_lit 144132848981446946)),
  ((nat_lit 0), (nat_lit 144116356308013586)), ((nat_lit 16777216), (nat_lit 4785074907185152)),
  ((nat_lit 16777216), (nat_lit 4521192116519169)), ((nat_lit 16777216), (nat_lit
  4538784587841536)), ((nat_lit 16777216), (nat_lit 282574791442449)), ((nat_lit 16777216),
  (nat_lit 18692000776466)), ((nat_lit 16777216), (nat_lit 36284472098833)), ((nat_lit 16777216),
  (nat_lit 283674589331456)), ((nat_lit 16777216), (nat_lit 19791798665473)), ((nat_lit 16777216),
  (nat_lit 4503668634223105)), ((nat_lit 16777216), (nat_lit 281543982579745)), ((nat_lit
  16777216), (nat_lit 17661191913762)), ((nat_lit 16777216), (nat_lit 4521261105545472)),
  ((nat_lit 16777216), (nat_lit 35253663236129)), ((nat_lit 16777216), (nat_lit 1168518480402)),
  ((nat_lit 16777216), (nat_lit 282643780468752)), ((nat_lit 16777216), (nat_lit 18760989802769)),
  ((nat_lit 16777216), (nat_lit 2268316369409)), ((nat_lit 16777216), (nat_lit 4503737623249408)),
  ((nat_lit 16777216), (nat_lit 281612971606048)), ((nat_lit 16777216), (nat_lit 17730180940065)),
  ((nat_lit 16777216), (nat_lit 1237507506705)), ((nat_lit 16777216), (nat_lit
  76561193683128834)), ((nat_lit 16777216), (nat_lit 72339069031485474)), ((nat_lit 16777216),
  (nat_lit 76842668945117184)), ((nat_lit 16777216), (nat_lit 72075186240819491)), ((nat_lit
  16777216), (nat_lit 76578786154451201)), ((nat_lit 16777216), (nat_lit 72092778712141858)),
  ((nat_lit 16777216), (nat_lit 72058693567386131)), ((nat_lit 16777216), (nat_lit
  72340168829374481)), ((nat_lit 16777216), (nat_lit 72076286038708498)), ((nat_lit 16777216),
  (nat_lit 72059793365275138)), ((nat_lit 16777216), (nat_lit 72057662758523427)), ((nat_lit
  16777216), (nat_lit 76561262672155137)), ((nat_lit 16777216), (nat_lit 72339138020511777)),
  ((nat_lit 16777216), (nat_lit 72075255229845794)), ((nat_lit 16777216), (nat_lit
  72058762556412434)), ((nat_lit 16777216), (nat_lit 72057731747549730)), ((nat_lit 16777216),
  (nat_lit 148618787721060866)), ((nat_lit 16777216), (nat_lit 144396663069417506)), ((nat_lit
  16777216), (nat_lit 144132780278751523)), ((nat_lit 16777216), (nat_lit 144116287605318163)),
  ((nat_lit 16777216), (nat_lit 144115256796455459)), ((nat_lit 33554432), (nat_lit
  4503599931527682)), ((nat_lit 33554432), (nat_lit 281475279884322)), ((nat_lit 33554432),
  (nat_lit 4785075193516032)), ((nat_lit 33554432), (nat_lit 17592489218339)), ((nat_lit
  33554432), (nat_lit 4521192402850049)), ((nat_lit 33554432), (nat_lit 35184960540706)),
  ((nat_lit 33554432), (nat_lit 1099815784979)), ((nat_lit 33554432), (nat_lit 282575077773329)),
  ((nat_lit 33554432), (nat_lit 18692287107346)), ((nat_lit 33554432), (nat_lit 2199613673986)),
  ((nat_lit 33554432), (nat_lit 69006922275)), ((nat_lit 33554432), (nat_lit 4503668920553985)),
  ((nat_lit 33554432), (nat_lit 281544268910625)), ((nat_lit 33554432), (nat_lit 17661478244642)),
  ((nat_lit 33554432), (nat_lit 1168804811282)), ((nat_lit 33554432), (nat_lit 137995948578)),
  ((nat_lit 33554432), (nat_lit 72057594055828004)), ((nat_lit 33554432), (nat_lit
  76561193969459714)), ((nat_lit 33554432), (nat_lit 72339069317816354)), ((nat_lit 33554432),
  (nat_lit 72075186527150371)), ((nat_lit 33554432), (nat_lit 72058693853717011)), ((nat_lit
  33554432), (nat_lit 72057663044854307)), ((nat_lit 33554432), (nat_lit 144115188093760036)),
  ((nat_lit 50331648), (nat_lit 304226852)), ((nat_lit 50331648), (nat_lit 4503600217858562)),
  ((nat_lit 50331648), (nat_lit 281475566215202)), ((nat_lit 50331648), (nat_lit 17592775549219)),
  ((nat_lit 50331648), (nat_lit 1100102115859)), ((nat_lit 50331648), (nat_lit 69293253155)),
  ((nat_lit 50331648), (nat_lit 72057594342158884)), ((nat_lit 67108864), (nat_lit 590557732))]
/-- The packed raises of the exponents of numerators. -/
def Et29 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 4785074907185152)), ((nat_lit 16777216),
  (nat_lit
  4521192116519169)), ((nat_lit 16777216), (nat_lit 4538784587841536)), ((nat_lit 16777216),
  (nat_lit 282574791442449)), ((nat_lit 16777216), (nat_lit 18692000776466)), ((nat_lit 16777216),
  (nat_lit 36284472098833)), ((nat_lit 16777216), (nat_lit 283674589331456)), ((nat_lit 16777216),
  (nat_lit 19791798665473)), ((nat_lit 16777216), (nat_lit 4503668634223105)), ((nat_lit
  16777216), (nat_lit 281543982579745)), ((nat_lit 16777216), (nat_lit 17661191913762)), ((nat_lit
  16777216), (nat_lit 4521261105545472)), ((nat_lit 16777216), (nat_lit 35253663236129)),
  ((nat_lit 16777216), (nat_lit 1168518480402)), ((nat_lit 16777216), (nat_lit 282643780468752)),
  ((nat_lit 16777216), (nat_lit 18760989802769)), ((nat_lit 16777216), (nat_lit 2268316369409)),
  ((nat_lit 16777216), (nat_lit 4503737623249408)), ((nat_lit 16777216), (nat_lit
  281612971606048)), ((nat_lit 16777216), (nat_lit 17730180940065)), ((nat_lit 16777216), (nat_lit
  1237507506705)), ((nat_lit 16777216), (nat_lit 76561193683128834)), ((nat_lit 16777216),
  (nat_lit 72339069031485474)), ((nat_lit 16777216), (nat_lit 76842668945117184)), ((nat_lit
  16777216), (nat_lit 72075186240819491)), ((nat_lit 16777216), (nat_lit 76578786154451201)),
  ((nat_lit 16777216), (nat_lit 72092778712141858)), ((nat_lit 16777216), (nat_lit
  72058693567386131)), ((nat_lit 16777216), (nat_lit 72340168829374481)), ((nat_lit 16777216),
  (nat_lit 72076286038708498)), ((nat_lit 16777216), (nat_lit 72059793365275138)), ((nat_lit
  16777216), (nat_lit 72057662758523427)), ((nat_lit 16777216), (nat_lit 76561262672155137)),
  ((nat_lit 16777216), (nat_lit 72339138020511777)), ((nat_lit 16777216), (nat_lit
  72075255229845794)), ((nat_lit 16777216), (nat_lit 72058762556412434)), ((nat_lit 16777216),
  (nat_lit 72057731747549730)), ((nat_lit 16777216), (nat_lit 148618787721060866)), ((nat_lit
  16777216), (nat_lit 144396663069417506)), ((nat_lit 16777216), (nat_lit 144132780278751523)),
  ((nat_lit 16777216), (nat_lit 144116287605318163)), ((nat_lit 16777216), (nat_lit
  144115256796455459)), ((nat_lit 33554432), (nat_lit 4503599931527682)), ((nat_lit 33554432),
  (nat_lit 281475279884322)), ((nat_lit 33554432), (nat_lit 4785075193516032)), ((nat_lit
  33554432), (nat_lit 17592489218339)), ((nat_lit 33554432), (nat_lit 4521192402850049)),
  ((nat_lit 33554432), (nat_lit 35184960540706)), ((nat_lit 33554432), (nat_lit 1099815784979)),
  ((nat_lit 33554432), (nat_lit 282575077773329)), ((nat_lit 33554432), (nat_lit 18692287107346)),
  ((nat_lit 33554432), (nat_lit 2199613673986)), ((nat_lit 33554432), (nat_lit 69006922275)),
  ((nat_lit 33554432), (nat_lit 4503668920553985)), ((nat_lit 33554432), (nat_lit
  281544268910625)), ((nat_lit 33554432), (nat_lit 17661478244642)), ((nat_lit 33554432), (nat_lit
  1168804811282)), ((nat_lit 33554432), (nat_lit 137995948578)), ((nat_lit 33554432), (nat_lit
  72057594055828004)), ((nat_lit 33554432), (nat_lit 76561193969459714)), ((nat_lit 33554432),
  (nat_lit 72339069317816354)), ((nat_lit 33554432), (nat_lit 72075186527150371)), ((nat_lit
  33554432), (nat_lit 72058693853717011)), ((nat_lit 33554432), (nat_lit 72057663044854307)),
  ((nat_lit 33554432), (nat_lit 144115188093760036)), ((nat_lit 50331648), (nat_lit 304226852)),
  ((nat_lit 50331648), (nat_lit 4503600217858562)), ((nat_lit 50331648), (nat_lit
  281475566215202)), ((nat_lit 50331648), (nat_lit 17592775549219)), ((nat_lit 50331648), (nat_lit
  1100102115859)), ((nat_lit 50331648), (nat_lit 69293253155)), ((nat_lit 50331648), (nat_lit
  72057594342158884)), ((nat_lit 67108864), (nat_lit 590557732))]
/-- The rows as pairs of natural numbers. -/
def V29 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 4)],
  [(nat_lit 2), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], [(nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0))]
/-- The columns of the rows. -/
def C29 : Cols := ⟨[(nat_lit 1361129467683752646109424483219823130622), (nat_lit
  1329227995783708128828735752633319422), (nat_lit 1298074213425962832061316436328447), (nat_lit
  1267649392484155454989453491199), (nat_lit 1236732294058513362554191871), (nat_lit
  1393796574908163945137056572425894493159424), (nat_lit 4833340941168576779257860), (nat_lit
  1181745669222510362624)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 4503599913631710), (nat_lit 281475261988350),
  (nat_lit 17592471322367), (nat_lit 1099797889007), (nat_lit 68989026303), (nat_lit
  72057594037932032), (nat_lit 0), (nat_lit 286330880)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 554765788), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
