/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 31 to 32 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 31: 6 lines -/

/-- The exponents of the class 31. -/
noncomputable def A31 : List (List ℕ) := [(nat_lit 273), (nat_lit 529), (nat_lit 4113), (nat_lit
  4369), (nat_lit 8209), (nat_lit 65793),
  (nat_lit 66049), (nat_lit 69633), (nat_lit 69889), (nat_lit 73729), (nat_lit 131329), (nat_lit
  135169), (nat_lit 1048848), (nat_lit 1049104), (nat_lit 1052688), (nat_lit 1052944), (nat_lit
  1056784), (nat_lit 1114368), (nat_lit 1114624), (nat_lit 1118208), (nat_lit 1118464), (nat_lit
  1122304), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097424), (nat_lit 2101264), (nat_lit
  2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 31 with the total power of the variables off the face, packed. -/
def tE31 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  273) (nat_lit 0) .leaf) (nat_lit
  529) (nat_lit 0) (.node .leaf (nat_lit 4113) (nat_lit 0) .leaf)) (nat_lit 4369) (nat_lit 0)
  (.node (.node .leaf (nat_lit 8209) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) .leaf))
  (nat_lit 66049) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69633) (nat_lit 0) .leaf)
  (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit 0) (.node (.node .leaf (nat_lit
  131329) (nat_lit 0) .leaf) (nat_lit 135169) (nat_lit 0) .leaf))) (nat_lit 1048848) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 1049104) (nat_lit 0) .leaf) (nat_lit 1052688)
  (nat_lit 0) .leaf) (nat_lit 1052944) (nat_lit 0) (.node (.node .leaf (nat_lit 1056784) (nat_lit
  0) .leaf) (nat_lit 1114368) (nat_lit 0) .leaf)) (nat_lit 1114624) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) .leaf) (nat_lit
  1122304) (nat_lit 0) (.node (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf) (nat_lit 1183744)
  (nat_lit 0) .leaf)))) (nat_lit 2097424) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2101264) (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) (.node .leaf (nat_lit
  2166784) (nat_lit 0) .leaf)) (nat_lit 16777233) (nat_lit 0) (.node (.node .leaf (nat_lit
  16777473) (nat_lit 0) .leaf) (nat_lit 16777488) (nat_lit 0) .leaf)) (nat_lit 16777489) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 16777729) (nat_lit 0) .leaf) (nat_lit 16777744) (nat_lit
  0) .leaf) (nat_lit 16781313) (nat_lit 0) (.node (.node .leaf (nat_lit 16781328) (nat_lit 0)
  .leaf) (nat_lit 16781329) (nat_lit 0) .leaf))) (nat_lit 16781569) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 16781584) (nat_lit 0) .leaf) (nat_lit 16785409) (nat_lit 0) .leaf)
  (nat_lit 16785424) (nat_lit 0) (.node (.node .leaf (nat_lit 16842753) (nat_lit 0) .leaf)
  (nat_lit 16843008) (nat_lit 0) .leaf)) (nat_lit 16843009) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 16843264) (nat_lit 0) .leaf) (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit 16846849)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16847104) (nat_lit 0) .leaf) (nat_lit 16850944)
  (nat_lit 0) .leaf))))) (nat_lit 16908289) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 16908544) (nat_lit 0) .leaf) (nat_lit 16912384) (nat_lit 0) (.node .leaf (nat_lit
  17825808) (nat_lit 0) .leaf)) (nat_lit 17826048) (nat_lit 0) (.node (.node .leaf (nat_lit
  17826064) (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit 0) .leaf)) (nat_lit 17829888) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit 17830144) (nat_lit
  0) .leaf) (nat_lit 17833984) (nat_lit 0) (.node (.node .leaf (nat_lit 17891328) (nat_lit 0)
  .leaf) (nat_lit 17891584) (nat_lit 0) .leaf))) (nat_lit 17895424) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 17956864) (nat_lit 0) .leaf) (nat_lit 18874384) (nat_lit 0) .leaf)
  (nat_lit 18874624) (nat_lit 0) (.node (.node .leaf (nat_lit 18878464) (nat_lit 0) .leaf)
  (nat_lit 18939904) (nat_lit 0) .leaf)) (nat_lit 33554433) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33554448) (nat_lit 0) .leaf) (nat_lit 33554449) (nat_lit 0) .leaf) (nat_lit 33554688)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf) (nat_lit 33554704)
  (nat_lit 0) .leaf)))) (nat_lit 33554944) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 33558528) (nat_lit 0) .leaf) (nat_lit 33558529) (nat_lit 0) (.node .leaf (nat_lit
  33558544) (nat_lit 0) .leaf)) (nat_lit 33558784) (nat_lit 0) (.node (.node .leaf (nat_lit
  33562624) (nat_lit 0) .leaf) (nat_lit 33619968) (nat_lit 0) .leaf)) (nat_lit 33619969) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 33620224) (nat_lit 0) .leaf) (nat_lit 33624064) (nat_lit
  0) .leaf) (nat_lit 33685504) (nat_lit 0) (.node (.node .leaf (nat_lit 34603008) (nat_lit 0)
  .leaf) (nat_lit 34603024) (nat_lit 0) .leaf))) (nat_lit 34603264) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf) (nat_lit 34668544) (nat_lit 0) .leaf)
  (nat_lit 35651584) (nat_lit 0) (.node (.node .leaf (nat_lit 50331648) (nat_lit 0) .leaf)
  (nat_lit 50331649) (nat_lit 0) .leaf)) (nat_lit 50331664) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 50331904) (nat_lit 0) .leaf) (nat_lit 50335744) (nat_lit 0) .leaf) (nat_lit 50397184)
  (nat_lit 0) (.node (.node .leaf (nat_lit 51380224) (nat_lit 0) .leaf) (nat_lit 67108864)
  (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E31 : List (List ℕ) := (keysK tE31).map (digsK 7)
/-- The rows of the class 31, with the losses. -/
def U31 : List (List ℤ) := [[-2, 0, 0, 0, 0, -1, 2], [0, -2, 0, 0, -1, 0, 2], [0, 0, 1, 1, 0, 0,
  -1, 1], [0, 1, 0, 0, 1, 0,
  -1, 1], [1, 0, 0, 0, 0, 1, -1, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1,
  0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0,
  0, 1, 0]]
/-- The completeness of the rows of the class 31. -/
def S31 : List (List ℤ × List (List ℤ)) := [([-2, 0, 0, 0, 0, -1, 2], [[0, 0, 0, 0, 0, 2, 1], [0,
  0, 0, 0, 2, 2, 1], [0, 0, 0, 2, 0, 2, 1],
  [0, 0, 2, 0, 0, 2, 1], [0, 2, 0, 0, 0, 2, 1], [1, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 3, 0, 1], [1,
  0, 0, 3, 0, 0, 1], [1, 0, 3, 0, 0, 0, 1], [1, 3, 0, 0, 0, 0, 1]]), ([1, 0, 0, 0, 0, 1, -1, 1],
  [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 3, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 0, 3, 0, 0, 1, 1], [0,
  3, 0, 0, 0, 1, 1]]), ([0, -2, 0, 0, -1, 0, 2], [[0, 0, 0, 0, 2, 1, 1], [0, 0, 0, 1, 2, 1, 1],
  [0, 0, 1, 0, 2, 1, 1], [0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 2, 1], [0, 1, 0, 1, 0, 2, 1], [0,
  1, 0, 2, 0, 1, 1], [0, 1, 1, 0, 0, 2, 1], [0, 1, 2, 0, 0, 1, 1], [1, 0, 0, 0, 2, 0, 1], [1, 0,
  0, 1, 2, 0, 1], [1, 0, 1, 0, 2, 0, 1], [1, 1, 0, 0, 0, 0, 1], [1, 1, 0, 2, 0, 0, 1], [1, 1, 2,
  0, 0, 0, 1]]), ([0, 1, 0, 0, 1, 0, -1, 1], [[0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 2, 1], [0, 0,
  0, 1, 1, 2, 1], [0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 0, 1, 2, 1], [0, 0, 2, 0, 1, 1, 1], [1, 0, 0,
  0, 1, 0, 1], [1, 0, 0, 2, 1, 0, 1], [1, 0, 2, 0, 1, 0, 1]]), ([0, 0, 1, 1, 0, 0, -1, 1], [[0, 0,
  0, 1, 1, 1, 1], [0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 1, 0, 0, 1, 1], [1, 0, 0,
  1, 1, 0, 1], [1, 0, 1, 0, 1, 0, 1], [1, 1, 0, 1, 0, 0, 1], [1, 1, 1, 0, 0, 0, 1]])]
theorem ok31 : FacetFamily.Ok 6 (A31.map fun a => (a, 1)) U31 ![12, 12, 20, 20, 20, 20] 28 4 S31 :=
  by decide +kernel
/-- The facet family of the class 31. -/
noncomputable def F31 : FacetFamily 6 := FacetFamily.ofCheck (A31.map fun a => (a, 1)) U31 _ _ 4
  S31 ok31
/-- The packed raises of the exponents. -/
def As31 : List ℕ := [(nat_lit 73282879488), (nat_lit 73551315200), (nat_lit 73031221248),
  (nat_lit 73299656960),
  (nat_lit 73047998720), (nat_lit 1168499539984), (nat_lit 1168767975696), (nat_lit
  1168247881744), (nat_lit 1168516317456), (nat_lit 1168264659216), (nat_lit 2268011171840),
  (nat_lit 2267759513600), (nat_lit 17596749447169), (nat_lit 17597017882881), (nat_lit
  17596497788929), (nat_lit 17596766224641), (nat_lit 17596514566401), (nat_lit 18691966107665),
  (nat_lit 18692234543377), (nat_lit 18691714449425), (nat_lit 18691982885137), (nat_lit
  18691731226897), (nat_lit 19791477739521), (nat_lit 19791226081281), (nat_lit 35188935557120),
  (nat_lit 35188683898880), (nat_lit 36284152217616), (nat_lit 36283900559376)]
/-- The packed raises of all exponents. -/
def Es31 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 73282879488)), ((nat_lit 0), (nat_lit
  73551315200)), ((nat_lit 0),
  (nat_lit 73031221248)), ((nat_lit 0), (nat_lit 73299656960)), ((nat_lit 0), (nat_lit
  73047998720)), ((nat_lit 0), (nat_lit 1168499539984)), ((nat_lit 0), (nat_lit 1168767975696)),
  ((nat_lit 0), (nat_lit 1168247881744)), ((nat_lit 0), (nat_lit 1168516317456)), ((nat_lit 0),
  (nat_lit 1168264659216)), ((nat_lit 0), (nat_lit 2268011171840)), ((nat_lit 0), (nat_lit
  2267759513600)), ((nat_lit 0), (nat_lit 17596749447169)), ((nat_lit 0), (nat_lit
  17597017882881)), ((nat_lit 0), (nat_lit 17596497788929)), ((nat_lit 0), (nat_lit
  17596766224641)), ((nat_lit 0), (nat_lit 17596514566401)), ((nat_lit 0), (nat_lit
  18691966107665)), ((nat_lit 0), (nat_lit 18692234543377)), ((nat_lit 0), (nat_lit
  18691714449425)), ((nat_lit 0), (nat_lit 18691982885137)), ((nat_lit 0), (nat_lit
  18691731226897)), ((nat_lit 0), (nat_lit 19791477739521)), ((nat_lit 0), (nat_lit
  19791226081281)), ((nat_lit 0), (nat_lit 35188935557120)), ((nat_lit 0), (nat_lit
  35188683898880)), ((nat_lit 0), (nat_lit 36284152217616)), ((nat_lit 0), (nat_lit
  36283900559376)), ((nat_lit 16777216), (nat_lit 73014513664)), ((nat_lit 16777216), (nat_lit
  68987978016)), ((nat_lit 16777216), (nat_lit 4563407106)), ((nat_lit 16777216), (nat_lit
  73282949376)), ((nat_lit 16777216), (nat_lit 69256413728)), ((nat_lit 16777216), (nat_lit
  4831842818)), ((nat_lit 16777216), (nat_lit 68736319776)), ((nat_lit 16777216), (nat_lit
  4311748866)), ((nat_lit 16777216), (nat_lit 73031291136)), ((nat_lit 16777216), (nat_lit
  69004755488)), ((nat_lit 16777216), (nat_lit 4580184578)), ((nat_lit 16777216), (nat_lit
  68753097248)), ((nat_lit 16777216), (nat_lit 4328526338)), ((nat_lit 16777216), (nat_lit
  1168231174160)), ((nat_lit 16777216), (nat_lit 1099780067602)), ((nat_lit 16777216), (nat_lit
  1168499609872)), ((nat_lit 16777216), (nat_lit 1100048503314)), ((nat_lit 16777216), (nat_lit
  1099528409362)), ((nat_lit 16777216), (nat_lit 1168247951632)), ((nat_lit 16777216), (nat_lit
  1099796845074)), ((nat_lit 16777216), (nat_lit 1099545186834)), ((nat_lit 16777216), (nat_lit
  2267742806016)), ((nat_lit 16777216), (nat_lit 2199291699458)), ((nat_lit 16777216), (nat_lit
  2199040041218)), ((nat_lit 16777216), (nat_lit 17596481081345)), ((nat_lit 16777216), (nat_lit
  17592454545697)), ((nat_lit 16777216), (nat_lit 17596749517057)), ((nat_lit 16777216), (nat_lit
  17592722981409)), ((nat_lit 16777216), (nat_lit 17592202887457)), ((nat_lit 16777216), (nat_lit
  17596497858817)), ((nat_lit 16777216), (nat_lit 17592471323169)), ((nat_lit 16777216), (nat_lit
  17592219664929)), ((nat_lit 16777216), (nat_lit 18691697741841)), ((nat_lit 16777216), (nat_lit
  18691966177553)), ((nat_lit 16777216), (nat_lit 18691714519313)), ((nat_lit 16777216), (nat_lit
  19791209373697)), ((nat_lit 16777216), (nat_lit 35188667191296)), ((nat_lit 16777216), (nat_lit
  35184640655648)), ((nat_lit 16777216), (nat_lit 35184388997408)), ((nat_lit 16777216), (nat_lit
  36283883851792)), ((nat_lit 33554432), (nat_lit 68719612192)), ((nat_lit 33554432), (nat_lit
  4295041282)), ((nat_lit 33554432), (nat_lit 73014583552)), ((nat_lit 33554432), (nat_lit
  268505634)), ((nat_lit 33554432), (nat_lit 68988047904)), ((nat_lit 33554432), (nat_lit
  4563476994)), ((nat_lit 33554432), (nat_lit 536941346)), ((nat_lit 33554432), (nat_lit
  16847394)), ((nat_lit 33554432), (nat_lit 68736389664)), ((nat_lit 33554432), (nat_lit
  4311818754)), ((nat_lit 33554432), (nat_lit 285283106)), ((nat_lit 33554432), (nat_lit
  33624866)), ((nat_lit 33554432), (nat_lit 1099511701778)), ((nat_lit 33554432), (nat_lit
  1168231244048)), ((nat_lit 33554432), (nat_lit 1099780137490)), ((nat_lit 33554432), (nat_lit
  1099528479250)), ((nat_lit 33554432), (nat_lit 2199023333634)), ((nat_lit 33554432), (nat_lit
  17592186179873)), ((nat_lit 33554432), (nat_lit 17596481151233)), ((nat_lit 33554432), (nat_lit
  17592454615585)), ((nat_lit 33554432), (nat_lit 17592202957345)), ((nat_lit 33554432), (nat_lit
  18691697811729)), ((nat_lit 33554432), (nat_lit 35184372289824)), ((nat_lit 50331648), (nat_lit
  139810)), ((nat_lit 50331648), (nat_lit 68719682080)), ((nat_lit 50331648), (nat_lit
  4295111170)), ((nat_lit 50331648), (nat_lit 268575522)), ((nat_lit 50331648), (nat_lit
  16917282)), ((nat_lit 50331648), (nat_lit 1099511771666)), ((nat_lit 50331648), (nat_lit
  17592186249761)), ((nat_lit 67108864), (nat_lit 209698))]
/-- The packed raises of the exponents of numerators. -/
def Et31 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 73014513664)), ((nat_lit 16777216),
  (nat_lit 68987978016)),
  ((nat_lit 16777216), (nat_lit 4563407106)), ((nat_lit 16777216), (nat_lit 73282949376)),
  ((nat_lit 16777216), (nat_lit 69256413728)), ((nat_lit 16777216), (nat_lit 4831842818)),
  ((nat_lit 16777216), (nat_lit 68736319776)), ((nat_lit 16777216), (nat_lit 4311748866)),
  ((nat_lit 16777216), (nat_lit 73031291136)), ((nat_lit 16777216), (nat_lit 69004755488)),
  ((nat_lit 16777216), (nat_lit 4580184578)), ((nat_lit 16777216), (nat_lit 68753097248)),
  ((nat_lit 16777216), (nat_lit 4328526338)), ((nat_lit 16777216), (nat_lit 1168231174160)),
  ((nat_lit 16777216), (nat_lit 1099780067602)), ((nat_lit 16777216), (nat_lit 1168499609872)),
  ((nat_lit 16777216), (nat_lit 1100048503314)), ((nat_lit 16777216), (nat_lit 1099528409362)),
  ((nat_lit 16777216), (nat_lit 1168247951632)), ((nat_lit 16777216), (nat_lit 1099796845074)),
  ((nat_lit 16777216), (nat_lit 1099545186834)), ((nat_lit 16777216), (nat_lit 2267742806016)),
  ((nat_lit 16777216), (nat_lit 2199291699458)), ((nat_lit 16777216), (nat_lit 2199040041218)),
  ((nat_lit 16777216), (nat_lit 17596481081345)), ((nat_lit 16777216), (nat_lit 17592454545697)),
  ((nat_lit 16777216), (nat_lit 17596749517057)), ((nat_lit 16777216), (nat_lit 17592722981409)),
  ((nat_lit 16777216), (nat_lit 17592202887457)), ((nat_lit 16777216), (nat_lit 17596497858817)),
  ((nat_lit 16777216), (nat_lit 17592471323169)), ((nat_lit 16777216), (nat_lit 17592219664929)),
  ((nat_lit 16777216), (nat_lit 18691697741841)), ((nat_lit 16777216), (nat_lit 18691966177553)),
  ((nat_lit 16777216), (nat_lit 18691714519313)), ((nat_lit 16777216), (nat_lit 19791209373697)),
  ((nat_lit 16777216), (nat_lit 35188667191296)), ((nat_lit 16777216), (nat_lit 35184640655648)),
  ((nat_lit 16777216), (nat_lit 35184388997408)), ((nat_lit 16777216), (nat_lit 36283883851792)),
  ((nat_lit 33554432), (nat_lit 68719612192)), ((nat_lit 33554432), (nat_lit 4295041282)),
  ((nat_lit 33554432), (nat_lit 73014583552)), ((nat_lit 33554432), (nat_lit 268505634)),
  ((nat_lit 33554432), (nat_lit 68988047904)), ((nat_lit 33554432), (nat_lit 4563476994)),
  ((nat_lit 33554432), (nat_lit 536941346)), ((nat_lit 33554432), (nat_lit 16847394)), ((nat_lit
  33554432), (nat_lit 68736389664)), ((nat_lit 33554432), (nat_lit 4311818754)), ((nat_lit
  33554432), (nat_lit 285283106)), ((nat_lit 33554432), (nat_lit 33624866)), ((nat_lit 33554432),
  (nat_lit 1099511701778)), ((nat_lit 33554432), (nat_lit 1168231244048)), ((nat_lit 33554432),
  (nat_lit 1099780137490)), ((nat_lit 33554432), (nat_lit 1099528479250)), ((nat_lit 33554432),
  (nat_lit 2199023333634)), ((nat_lit 33554432), (nat_lit 17592186179873)), ((nat_lit 33554432),
  (nat_lit 17596481151233)), ((nat_lit 33554432), (nat_lit 17592454615585)), ((nat_lit 33554432),
  (nat_lit 17592202957345)), ((nat_lit 33554432), (nat_lit 18691697811729)), ((nat_lit 33554432),
  (nat_lit 35184372289824)), ((nat_lit 50331648), (nat_lit 139810)), ((nat_lit 50331648), (nat_lit
  68719682080)), ((nat_lit 50331648), (nat_lit 4295111170)), ((nat_lit 50331648), (nat_lit
  268575522)), ((nat_lit 50331648), (nat_lit 16917282)), ((nat_lit 50331648), (nat_lit
  1099511771666)), ((nat_lit 50331648), (nat_lit 17592186249761)), ((nat_lit 67108864), (nat_lit
  209698))]
/-- The rows as pairs of natural numbers. -/
def V31 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C31 : Cols := ⟨[(nat_lit 1237940039284255474503909374), (nat_lit 1208925818488730341603328),
  (nat_lit
  1180590494817505509376), (nat_lit 1151795604701052928), (nat_lit
  1267650600228228275597870103552), (nat_lit 1298074214633706906007823687090175), (nat_lit
  4502499040954370), (nat_lit 1100586418176)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 68719542270), (nat_lit
  4294971360), (nat_lit 268435712), (nat_lit 16777472), (nat_lit 1099511631856), (nat_lit
  17592186109951), (nat_lit 0), (nat_lit 69888)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 69854), (nat_lit 0)]⟩
/-! ### The class 32: 6 lines -/

/-- The exponents of the class 32. -/
noncomputable def A32 : List (List ℕ) := [(nat_lit 1048593), (nat_lit 1048833), (nat_lit 1049089),
  (nat_lit 1052688), (nat_lit 1052928),
  (nat_lit 1053184), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128),
  (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114624), (nat_lit 1118208), (nat_lit 1118224),
  (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1179904),
  (nat_lit 1183744), (nat_lit 2097169), (nat_lit 2097409), (nat_lit 2101264), (nat_lit 2101504),
  (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 32 with the total power of the variables off the face, packed. -/
def tE32 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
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
noncomputable def E32 : List (List ℕ) := (keysK tE32).map (digsK 7)
/-- The rows of the class 32, with the losses. -/
def U32 : List (List ℤ) := [[-2, -2, -1, -1, -1, 0, 4], [-2, 0, 0, -1, 0, 0, 2], [0, -2, -1, 0, 0,
  0, 2], [0, 0, 0, 0, 0,
  1, -1, 1], [0, 1, 1, 0, 1, 0, -1, 1], [1, 0, 0, 1, 1, 0, -1, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1,
  1, 1, 1, 1, 0, -2, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0,
  0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 32. -/
def S32 : List (List ℤ × List (List ℤ)) := [([-2, -2, -1, -1, -1, 0, 4], [[0, 2, 0, 0, 0, 0, 1],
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
theorem ok32 : FacetFamily.Ok 6 (A32.map fun a => (a, 1)) U32 ![9, 9, 16, 16, 21, 37] 29 4 S32 :=
  by decide +kernel
/-- The facet family of the class 32. -/
noncomputable def F32 : FacetFamily 6 := FacetFamily.ofCheck (A32.map fun a => (a, 1)) U32 _ _ 4
  S32 ok32
/-- The packed raises of the exponents. -/
def As32 : List ℕ := [(nat_lit 76842668658786304), (nat_lit 76578785868120321), (nat_lit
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
def Es32 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 76842668658786304)), ((nat_lit 0), (nat_lit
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
def Et32 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 4785074907185152)), ((nat_lit 16777216),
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
def V32 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
def C32 : Cols := ⟨[(nat_lit 1361129467683752646109424483219823130622), (nat_lit
  1329227995783708128828735752633319422), (nat_lit 1298074213425962832061316436328447), (nat_lit
  1267649392484155454989453491199), (nat_lit 1236732294058513362554191871), (nat_lit
  1393796574908163945137056572425894493159424), (nat_lit 4833340941168576779257860), (nat_lit
  1181745669222510362624)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 4503599913631710), (nat_lit 281475261988350),
  (nat_lit 17592471322367), (nat_lit 1099797889007), (nat_lit 68989026303), (nat_lit
  72057594037932032), (nat_lit 0), (nat_lit 286330880)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 554765788), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
