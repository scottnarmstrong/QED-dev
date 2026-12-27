/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 9 to 11 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleKey

/-! ### The class 9: 5 lines -/

/-- The exponents of the class 9. -/
noncomputable def A9 : List (List ℕ) := [(nat_lit 273), (nat_lit 529), (nat_lit 4113), (nat_lit
  4368), (nat_lit 4369), (nat_lit 4624),
  (nat_lit 8209), (nat_lit 8464), (nat_lit 65793), (nat_lit 65808), (nat_lit 66049), (nat_lit
  66064), (nat_lit 69633), (nat_lit 69648), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904),
  (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 131329), (nat_lit
  131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 9 with the total power of the variables off the face, packed. -/
def tE9 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  273) (nat_lit 0) .leaf) (nat_lit
  529) (nat_lit 0) .leaf) (nat_lit 4113) (nat_lit 0) (.node (.node .leaf (nat_lit 4368) (nat_lit
  0) .leaf) (nat_lit 4369) (nat_lit 0) .leaf)) (nat_lit 4624) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 8209) (nat_lit 0) .leaf) (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793)
  (nat_lit 0) (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf))) (nat_lit 66049) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 66064) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0) .leaf)
  (nat_lit 69648) (nat_lit 0) (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf)) (nat_lit 69889)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit 70144)
  (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit 0) (.node .leaf (nat_lit 73744) (nat_lit 0)
  .leaf)))) (nat_lit 73984) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 131329)
  (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) .leaf) (nat_lit 135169) (nat_lit 0) (.node
  (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit 135424) (nat_lit 0) .leaf)) (nat_lit
  1048593) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit
  1048848) (nat_lit 0) .leaf) (nat_lit 1048849) (nat_lit 0) (.node .leaf (nat_lit 1049089)
  (nat_lit 0) .leaf))) (nat_lit 1049104) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  1052673) (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0)
  (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf)) (nat_lit 1052929) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit 1053184) (nat_lit 0) .leaf) (nat_lit
  1056769) (nat_lit 0) (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf))))) (nat_lit 1057024)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf)
  (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114368) (nat_lit 0) (.node (.node .leaf (nat_lit
  1114369) (nat_lit 0) .leaf) (nat_lit 1114384) (nat_lit 0) .leaf)) (nat_lit 1114624) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0)
  .leaf) (nat_lit 1118224) (nat_lit 0) (.node .leaf (nat_lit 1118464) (nat_lit 0) .leaf)))
  (nat_lit 1122304) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1179649) (nat_lit 0)
  .leaf) (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit 0) (.node .leaf (nat_lit
  1183744) (nat_lit 0) .leaf)) (nat_lit 2097153) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  2097168) (nat_lit 0) .leaf) (nat_lit 2097169) (nat_lit 0) .leaf) (nat_lit 2097408) (nat_lit 0)
  (.node .leaf (nat_lit 2097409) (nat_lit 0) .leaf)))) (nat_lit 2097424) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 2097664) (nat_lit 0) .leaf) (nat_lit 2101248) (nat_lit 0)
  .leaf) (nat_lit 2101249) (nat_lit 0) (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf)) (nat_lit
  2101504) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2105344) (nat_lit 0) .leaf) (nat_lit
  2162688) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) (.node .leaf (nat_lit 2162704)
  (nat_lit 0) .leaf))) (nat_lit 2162944) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  2166784) (nat_lit 0) .leaf) (nat_lit 2228224) (nat_lit 0) .leaf) (nat_lit 3145728) (nat_lit 0)
  (.node .leaf (nat_lit 3145729) (nat_lit 0) .leaf)) (nat_lit 3145744) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 3145984) (nat_lit 0) .leaf) (nat_lit 3149824) (nat_lit 0) .leaf) (nat_lit
  3211264) (nat_lit 0) (.node .leaf (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E9 : List (List ℕ) := (keysK tE9).map (digsK 6)
/-- The rows of the class 9, with the losses. -/
def U9 : List (List ℤ) := [[-2, -2, 0, 0, -1, 4], [-1, 0, 0, 0, 0, 1], [0, -1, 0, 0, 0, 1], [0, 0,
  1, 1, 0, -1, 1], [0, 1,
  0, 0, 1, -1, 1], [1, 1, 0, 1, 0, -1, 1], [1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 0, 0, -1, 1], [1, 1,
  1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, 4], [0, 0,
  0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 9. -/
def S9 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 0, 1], [[1, 0, 0, 0, 0, 1], [1, 0, 0, 0,
  3, 1], [1, 0, 0, 3, 0, 1], [1, 0, 3, 0,
  0, 1], [1, 3, 0, 0, 0, 1]]), ([1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 0, 1], [0, 0, 0, 1, 3, 1],
  [0, 0, 3, 1, 0, 1], [0, 1, 0, 0, 0, 1], [0, 1, 0, 0, 3, 1], [0, 1, 3, 0, 0, 1]]), ([1, 1, 1, 0,
  0, -1, 1], [[0, 0, 1, 1, 0, 1], [0, 0, 1, 1, 2, 1], [0, 0, 1, 3, 0, 1], [0, 1, 0, 3, 0, 1]]),
  ([0, -1, 0, 0, 0, 1], [[1, 1, 0, 0, 0, 1], [1, 1, 0, 0, 2, 1], [1, 1, 0, 2, 0, 1], [1, 1, 2, 0,
  0, 1]]), ([0, 1, 0, 0, 1, -1, 1], [[0, 0, 1, 1, 1, 1], [0, 0, 1, 2, 1, 1], [0, 0, 2, 1, 1, 1],
  [1, 0, 0, 0, 1, 1], [1, 0, 0, 2, 1, 1], [1, 0, 2, 0, 1, 1]]), ([1, 1, 0, 1, 1, -2, 1], [[0, 1,
  0, 0, 1, 1], [0, 1, 0, 1, 0, 1], [0, 1, 2, 0, 1, 1], [0, 1, 2, 1, 0, 1]]), ([1, 1, 1, 0, 1, -2,
  1], [[0, 1, 0, 2, 1, 1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 2, 0, 1]]), ([-2, -2, 0, 0, -1, 4], [[0,
  1, 0, 0, 2, 1], [0, 1, 0, 1, 2, 1], [0, 1, 1, 0, 2, 1], [0, 2, 1, 1, 8, 3], [1, 0, 0, 0, 2, 1],
  [1, 0, 0, 1, 2, 1], [1, 0, 1, 0, 2, 1], [2, 0, 1, 1, 8, 3]]), ([1, 1, 1, 1, 1, -3, 1], [[0, 1,
  0, 1, 1, 1], [0, 1, 1, 0, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 1, 0, 1, 1], [1, 1, 0, 1, 0, 1], [1,
  1, 1, 0, 0, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0, 1, 1, 1, 3, 2], [0, 1, 1, 1, 5, 2], [1, 0, 1, 1,
  3, 2], [1, 0, 1, 1, 5, 2]]), ([1, 1, 1, 1, 0, -2, 1], [])]
theorem ok9 : FacetFamily.Ok 5 (A9.map fun a => (a, 1)) U9 ![12, 15, 23, 23, 23] 26 4 S9 :=
  by decide +kernel
/-- The facet family of the class 9. -/
noncomputable def F9 : FacetFamily 5 := FacetFamily.ofCheck (A9.map fun a => (a, 1)) U9 _ _ 4 S9
  ok9
/-- The packed raises of the exponents. -/
def As9 : List ℕ := [(nat_lit 1229482771824508928), (nat_lit 1233987544246390784), (nat_lit
  1225260642628272128),
  (nat_lit 76842737630973970), (nat_lit 1229765415050153984), (nat_lit 81347510052855826),
  (nat_lit 1225543285853917184), (nat_lit 77125380856619026), (nat_lit 19604169182507172097),
  (nat_lit 18523305271938318353), (nat_lit 19608673954929053953), (nat_lit 18527810044360200209),
  (nat_lit 19599947053310935297), (nat_lit 18519083142742081553), (nat_lit 18451529148313637139),
  (nat_lit 19604451825732817153), (nat_lit 18523587915163963409), (nat_lit 18456033920735518995),
  (nat_lit 19600229696536580353), (nat_lit 18519365785967726609), (nat_lit 18451811791539282195),
  (nat_lit 38050914360040161536), (nat_lit 36970050449471307792), (nat_lit 38046692230843924736),
  (nat_lit 36965828320275070992), (nat_lit 36898274325846626578)]
/-- The packed raises of all exponents. -/
def Es9 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1229482771824508928)), ((nat_lit 0), (nat_lit
  1233987544246390784)),
  ((nat_lit 0), (nat_lit 1225260642628272128)), ((nat_lit 0), (nat_lit 76842737630973970)),
  ((nat_lit 0), (nat_lit 1229765415050153984)), ((nat_lit 0), (nat_lit 81347510052855826)),
  ((nat_lit 0), (nat_lit 1225543285853917184)), ((nat_lit 0), (nat_lit 77125380856619026)),
  ((nat_lit 0), (nat_lit 19604169182507172097)), ((nat_lit 0), (nat_lit 18523305271938318353)),
  ((nat_lit 0), (nat_lit 19608673954929053953)), ((nat_lit 0), (nat_lit 18527810044360200209)),
  ((nat_lit 0), (nat_lit 19599947053310935297)), ((nat_lit 0), (nat_lit 18519083142742081553)),
  ((nat_lit 0), (nat_lit 18451529148313637139)), ((nat_lit 0), (nat_lit 19604451825732817153)),
  ((nat_lit 0), (nat_lit 18523587915163963409)), ((nat_lit 0), (nat_lit 18456033920735518995)),
  ((nat_lit 0), (nat_lit 19600229696536580353)), ((nat_lit 0), (nat_lit 18519365785967726609)),
  ((nat_lit 0), (nat_lit 18451811791539282195)), ((nat_lit 0), (nat_lit 38050914360040161536)),
  ((nat_lit 0), (nat_lit 36970050449471307792)), ((nat_lit 0), (nat_lit 38046692230843924736)),
  ((nat_lit 0), (nat_lit 36965828320275070992)), ((nat_lit 0), (nat_lit 36898274325846626578)),
  ((nat_lit 1048576), (nat_lit 1224979172215029760)), ((nat_lit 1048576), (nat_lit
  1157425177786585346)), ((nat_lit 1048576), (nat_lit 76561267217731602)), ((nat_lit 1048576),
  (nat_lit 1229483944636911616)), ((nat_lit 1048576), (nat_lit 1161929950208467202)), ((nat_lit
  1048576), (nat_lit 81066039639613458)), ((nat_lit 1048576), (nat_lit 1153203048590348546)),
  ((nat_lit 1048576), (nat_lit 72339138021494802)), ((nat_lit 1048576), (nat_lit
  1225261815440674816)), ((nat_lit 1048576), (nat_lit 4785143593050388)), ((nat_lit 1048576),
  (nat_lit 1157707821012230402)), ((nat_lit 1048576), (nat_lit 76843910443376658)), ((nat_lit
  1048576), (nat_lit 9289916014932244)), ((nat_lit 1048576), (nat_lit 1153485691815993602)),
  ((nat_lit 1048576), (nat_lit 72621781247139858)), ((nat_lit 1048576), (nat_lit
  5067786818695444)), ((nat_lit 1048576), (nat_lit 19599665582897692929)), ((nat_lit 1048576),
  (nat_lit 18518801672328839185)), ((nat_lit 1048576), (nat_lit 18451247677900394771)), ((nat_lit
  1048576), (nat_lit 19604170355319574785)), ((nat_lit 1048576), (nat_lit 18523306444750721041)),
  ((nat_lit 1048576), (nat_lit 18455752450322276627)), ((nat_lit 1048576), (nat_lit
  18447025548704157971)), ((nat_lit 1048576), (nat_lit 19599948226123337985)), ((nat_lit 1048576),
  (nat_lit 18519084315554484241)), ((nat_lit 1048576), (nat_lit 18451530321126039827)), ((nat_lit
  1048576), (nat_lit 18447308191929803027)), ((nat_lit 1048576), (nat_lit 38046410760430682368)),
  ((nat_lit 1048576), (nat_lit 36965546849861828624)), ((nat_lit 1048576), (nat_lit
  36897992855433384210)), ((nat_lit 1048576), (nat_lit 36893770726237147410)), ((nat_lit 2097152),
  (nat_lit 1152921578177106178)), ((nat_lit 2097152), (nat_lit 72057667608252434)), ((nat_lit
  2097152), (nat_lit 1224980345027432448)), ((nat_lit 2097152), (nat_lit 4503673179808020)),
  ((nat_lit 2097152), (nat_lit 1157426350598988034)), ((nat_lit 2097152), (nat_lit
  76562440030134290)), ((nat_lit 2097152), (nat_lit 9008445601689876)), ((nat_lit 2097152),
  (nat_lit 281543983571220)), ((nat_lit 2097152), (nat_lit 1153204221402751234)), ((nat_lit
  2097152), (nat_lit 72340310833897490)), ((nat_lit 2097152), (nat_lit 4786316405453076)),
  ((nat_lit 2097152), (nat_lit 564187209216276)), ((nat_lit 2097152), (nat_lit
  18446744078290915603)), ((nat_lit 2097152), (nat_lit 19599666755710095617)), ((nat_lit 2097152),
  (nat_lit 18518802845141241873)), ((nat_lit 2097152), (nat_lit 18451248850712797459)), ((nat_lit
  2097152), (nat_lit 18447026721516560659)), ((nat_lit 2097152), (nat_lit 36893489255823905042)),
  ((nat_lit 3145728), (nat_lit 73570328852)), ((nat_lit 3145728), (nat_lit 1152922750989508866)),
  ((nat_lit 3145728), (nat_lit 72058840420655122)), ((nat_lit 3145728), (nat_lit
  4504845992210708)), ((nat_lit 3145728), (nat_lit 282716795973908)), ((nat_lit 3145728), (nat_lit
  18446745251103318291)), ((nat_lit 4194304), (nat_lit 1246382731540))]
/-- The packed raises of the exponents of numerators. -/
def Et9 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 1224979172215029760)), ((nat_lit 1048576),
  (nat_lit
  1157425177786585346)), ((nat_lit 1048576), (nat_lit 76561267217731602)), ((nat_lit 1048576),
  (nat_lit 1229483944636911616)), ((nat_lit 1048576), (nat_lit 1161929950208467202)), ((nat_lit
  1048576), (nat_lit 81066039639613458)), ((nat_lit 1048576), (nat_lit 1153203048590348546)),
  ((nat_lit 1048576), (nat_lit 72339138021494802)), ((nat_lit 1048576), (nat_lit
  1225261815440674816)), ((nat_lit 1048576), (nat_lit 4785143593050388)), ((nat_lit 1048576),
  (nat_lit 1157707821012230402)), ((nat_lit 1048576), (nat_lit 76843910443376658)), ((nat_lit
  1048576), (nat_lit 9289916014932244)), ((nat_lit 1048576), (nat_lit 1153485691815993602)),
  ((nat_lit 1048576), (nat_lit 72621781247139858)), ((nat_lit 1048576), (nat_lit
  5067786818695444)), ((nat_lit 1048576), (nat_lit 19599665582897692929)), ((nat_lit 1048576),
  (nat_lit 18518801672328839185)), ((nat_lit 1048576), (nat_lit 18451247677900394771)), ((nat_lit
  1048576), (nat_lit 19604170355319574785)), ((nat_lit 1048576), (nat_lit 18523306444750721041)),
  ((nat_lit 1048576), (nat_lit 18455752450322276627)), ((nat_lit 1048576), (nat_lit
  18447025548704157971)), ((nat_lit 1048576), (nat_lit 19599948226123337985)), ((nat_lit 1048576),
  (nat_lit 18519084315554484241)), ((nat_lit 1048576), (nat_lit 18451530321126039827)), ((nat_lit
  1048576), (nat_lit 18447308191929803027)), ((nat_lit 1048576), (nat_lit 38046410760430682368)),
  ((nat_lit 1048576), (nat_lit 36965546849861828624)), ((nat_lit 1048576), (nat_lit
  36897992855433384210)), ((nat_lit 1048576), (nat_lit 36893770726237147410)), ((nat_lit 2097152),
  (nat_lit 1152921578177106178)), ((nat_lit 2097152), (nat_lit 72057667608252434)), ((nat_lit
  2097152), (nat_lit 1224980345027432448)), ((nat_lit 2097152), (nat_lit 4503673179808020)),
  ((nat_lit 2097152), (nat_lit 1157426350598988034)), ((nat_lit 2097152), (nat_lit
  76562440030134290)), ((nat_lit 2097152), (nat_lit 9008445601689876)), ((nat_lit 2097152),
  (nat_lit 281543983571220)), ((nat_lit 2097152), (nat_lit 1153204221402751234)), ((nat_lit
  2097152), (nat_lit 72340310833897490)), ((nat_lit 2097152), (nat_lit 4786316405453076)),
  ((nat_lit 2097152), (nat_lit 564187209216276)), ((nat_lit 2097152), (nat_lit
  18446744078290915603)), ((nat_lit 2097152), (nat_lit 19599666755710095617)), ((nat_lit 2097152),
  (nat_lit 18518802845141241873)), ((nat_lit 2097152), (nat_lit 18451248850712797459)), ((nat_lit
  2097152), (nat_lit 18447026721516560659)), ((nat_lit 2097152), (nat_lit 36893489255823905042)),
  ((nat_lit 3145728), (nat_lit 73570328852)), ((nat_lit 3145728), (nat_lit 1152922750989508866)),
  ((nat_lit 3145728), (nat_lit 72058840420655122)), ((nat_lit 3145728), (nat_lit
  4504845992210708)), ((nat_lit 3145728), (nat_lit 282716795973908)), ((nat_lit 3145728), (nat_lit
  18446745251103318291)), ((nat_lit 4194304), (nat_lit 1246382731540))]
/-- The rows as pairs of natural numbers. -/
def V9 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 4)], [(nat_lit 2),
  (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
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
  1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C9 : Cols := ⟨[(nat_lit 1427247692704663075733402637622427035002469374), (nat_lit
  1393796573611358621462650564973520724426750), (nat_lit
  1361128170878428970520517314222252621824), (nat_lit 1327931190458822434665503613387800576),
  (nat_lit 1461501637330901621397122008164577825761846624255), (nat_lit
  5188491428435029831745470955783172), (nat_lit 1268889750375080065623287398400)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  1152922677419180014), (nat_lit 72058766850326270), (nat_lit 4504772421881856), (nat_lit
  282643225645056), (nat_lit 18446745177532989439), (nat_lit 0), (nat_lit 1172812402688)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3444866879212),
  (nat_lit 0)]⟩
/-! ### The class 10: 5 lines -/

/-- The exponents of the class 10. -/
noncomputable def A10 : List (List ℕ) := [(nat_lit 273), (nat_lit 274), (nat_lit 4113), (nat_lit
  4114), (nat_lit 4368), (nat_lit 4369),
  (nat_lit 8209), (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit 65808), (nat_lit
  65809), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69888),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit
  131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 10 with the total power of the variables off the face, packed. -/
def tE10 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  273) (nat_lit 0) .leaf) (nat_lit
  274) (nat_lit 0) .leaf) (nat_lit 4113) (nat_lit 0) (.node (.node .leaf (nat_lit 4114) (nat_lit
  0) .leaf) (nat_lit 4368) (nat_lit 0) .leaf)) (nat_lit 4369) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 8209) (nat_lit 0) .leaf) (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793)
  (nat_lit 0) (.node .leaf (nat_lit 65794) (nat_lit 0) .leaf))) (nat_lit 65808) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 65809) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0) .leaf)
  (nat_lit 69634) (nat_lit 0) (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit
  69649) (nat_lit 0) .leaf)) (nat_lit 69888) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit 0) (.node
  .leaf (nat_lit 73744) (nat_lit 0) .leaf)))) (nat_lit 73984) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) .leaf)
  (nat_lit 135169) (nat_lit 0) (.node (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit
  135424) (nat_lit 0) .leaf)) (nat_lit 1048593) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1048594) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit 1048834) (nat_lit 0)
  (.node .leaf (nat_lit 1048848) (nat_lit 0) .leaf))) (nat_lit 1048849) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf) (nat_lit 1052674) (nat_lit 0) .leaf)
  (nat_lit 1052688) (nat_lit 0) (.node .leaf (nat_lit 1052689) (nat_lit 0) .leaf)) (nat_lit
  1052928) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit
  1052944) (nat_lit 0) .leaf) (nat_lit 1056769) (nat_lit 0) (.node .leaf (nat_lit 1056784)
  (nat_lit 0) .leaf))))) (nat_lit 1057024) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114114) (nat_lit 0) .leaf) (nat_lit
  1114128) (nat_lit 0) (.node (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf) (nat_lit 1114368)
  (nat_lit 0) .leaf)) (nat_lit 1114369) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114384)
  (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0) (.node
  .leaf (nat_lit 1118224) (nat_lit 0) .leaf))) (nat_lit 1118464) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit
  1179664) (nat_lit 0) (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf)) (nat_lit 1183744)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2097153) (nat_lit 0) .leaf) (nat_lit 2097154)
  (nat_lit 0) .leaf) (nat_lit 2097168) (nat_lit 0) (.node .leaf (nat_lit 2097169) (nat_lit 0)
  .leaf)))) (nat_lit 2097408) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  2097409) (nat_lit 0) .leaf) (nat_lit 2097424) (nat_lit 0) .leaf) (nat_lit 2101248) (nat_lit 0)
  (.node (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0) .leaf))
  (nat_lit 2101504) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2105344) (nat_lit 0) .leaf)
  (nat_lit 2162688) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) (.node .leaf (nat_lit
  2162704) (nat_lit 0) .leaf))) (nat_lit 2162944) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 2228224) (nat_lit 0) .leaf) (nat_lit 3145728)
  (nat_lit 0) (.node .leaf (nat_lit 3145729) (nat_lit 0) .leaf)) (nat_lit 3145744) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 3145984) (nat_lit 0) .leaf) (nat_lit 3149824) (nat_lit 0)
  .leaf) (nat_lit 3211264) (nat_lit 0) (.node .leaf (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E10 : List (List ℕ) := (keysK tE10).map (digsK 6)
/-- The rows of the class 10, with the losses. -/
def U10 : List (List ℤ) := [[0, -1, 0, 0, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, 1, 1, 0, -1, 1], [0,
  1, 0, 0, 1, -1, 1], [1,
  1, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1], [-1,
  -1, -1, -1, -1, 4], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0,
  0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 10. -/
def S10 : List (List ℤ × List (List ℤ)) := [([0, -1, 0, 0, 0, 1], [[0, 1, 0, 0, 0, 1], [0, 1, 0,
  0, 3, 1], [0, 1, 0, 3, 0, 1], [0, 1, 3, 0,
  0, 1], [3, 1, 0, 0, 0, 1]]), ([0, 1, 0, 0, 1, -1, 1], [[0, 0, 0, 0, 1, 1], [0, 0, 0, 3, 1, 1],
  [0, 0, 3, 0, 1, 1], [3, 0, 0, 0, 1, 1]]), ([1, 1, 1, 0, 0, -1, 1], [[0, 0, 1, 0, 1, 1], [0, 0,
  1, 0, 3, 1], [0, 0, 1, 2, 1, 1], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 3, 1], [1, 0, 0, 2, 1, 1]]),
  ([1, 1, 1, 0, 1, -2, 1], [[0, 1, 0, 0, 1, 1], [0, 1, 0, 2, 1, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1,
  2, 0, 1], [1, 1, 0, 0, 0, 1], [1, 1, 0, 2, 0, 1]]), ([0, 0, -1, 0, 0, 1], [[0, 1, 1, 0, 2, 1],
  [2, 0, 1, 0, 1, 1], [2, 1, 1, 0, 0, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0, 1, 0, 1, 1, 1], [0, 1,
  0, 1, 2, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 2, 1], [1, 1, 0, 1, 0, 1], [2, 0, 0, 1, 1, 1], [2,
  1, 0, 1, 0, 1]]), ([1, 1, 1, 1, 0, -2, 1], [[0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 2, 1], [1, 0, 1, 0,
  1, 1], [1, 0, 1, 0, 2, 1]]), ([1, 1, 1, 1, 1, -3, 1], [[0, 1, 1, 0, 1, 1], [0, 1, 1, 1, 0, 1],
  [1, 1, 1, 0, 0, 1]])]
theorem ok10 : FacetFamily.Ok 5 (A10.map fun a => (a, 1)) U10 ![20, 16, 16, 24, 24] 27 4 S10 :=
  by decide +kernel
/-- The facet family of the class 10. -/
noncomputable def F10 : FacetFamily 5 := FacetFamily.ofCheck (A10.map fun a => (a, 1)) U10 _ _ 4
  S10 ok10
/-- The packed raises of the exponents. -/
def As10 : List ℕ := [(nat_lit 18760435105792), (nat_lit 36352907476992), (nat_lit
  300166691225616), (nat_lit
  317759163596816), (nat_lit 282643224658176), (nat_lit 300235697029376), (nat_lit
  581641953149200), (nat_lit 564118486581760), (nat_lit 4521260534005761), (nat_lit
  4538853006376961), (nat_lit 4504767859593216), (nat_lit 4522360331964416), (nat_lit
  4802666790125585), (nat_lit 4820259262496785), (nat_lit 4786174115713040), (nat_lit
  4803766588084240), (nat_lit 4785143323558145), (nat_lit 4802735795929345), (nat_lit
  4786243121516800), (nat_lit 5084142052049169), (nat_lit 5067649377636624), (nat_lit
  5066618585481729), (nat_lit 9024860430864385), (nat_lit 9008367756451840), (nat_lit
  9306266686984209), (nat_lit 9289774012571664), (nat_lit 9288743220416769)]
/-- The packed raises of all exponents. -/
def Es10 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 18760435105792)), ((nat_lit 0), (nat_lit
  36352907476992)), ((nat_lit 0),
  (nat_lit 300166691225616)), ((nat_lit 0), (nat_lit 317759163596816)), ((nat_lit 0), (nat_lit
  282643224658176)), ((nat_lit 0), (nat_lit 300235697029376)), ((nat_lit 0), (nat_lit
  581641953149200)), ((nat_lit 0), (nat_lit 564118486581760)), ((nat_lit 0), (nat_lit
  4521260534005761)), ((nat_lit 0), (nat_lit 4538853006376961)), ((nat_lit 0), (nat_lit
  4504767859593216)), ((nat_lit 0), (nat_lit 4522360331964416)), ((nat_lit 0), (nat_lit
  4802666790125585)), ((nat_lit 0), (nat_lit 4820259262496785)), ((nat_lit 0), (nat_lit
  4786174115713040)), ((nat_lit 0), (nat_lit 4803766588084240)), ((nat_lit 0), (nat_lit
  4785143323558145)), ((nat_lit 0), (nat_lit 4802735795929345)), ((nat_lit 0), (nat_lit
  4786243121516800)), ((nat_lit 0), (nat_lit 5084142052049169)), ((nat_lit 0), (nat_lit
  5067649377636624)), ((nat_lit 0), (nat_lit 5066618585481729)), ((nat_lit 0), (nat_lit
  9024860430864385)), ((nat_lit 0), (nat_lit 9008367756451840)), ((nat_lit 0), (nat_lit
  9306266686984209)), ((nat_lit 0), (nat_lit 9289774012571664)), ((nat_lit 0), (nat_lit
  9288743220416769)), ((nat_lit 1048576), (nat_lit 18691715633168)), ((nat_lit 1048576), (nat_lit
  36284188004368)), ((nat_lit 1048576), (nat_lit 17660923478273)), ((nat_lit 1048576), (nat_lit
  35253395849473)), ((nat_lit 1048576), (nat_lit 1168249065728)), ((nat_lit 1048576), (nat_lit
  18760721436928)), ((nat_lit 1048576), (nat_lit 299067179598097)), ((nat_lit 1048576), (nat_lit
  316659651969297)), ((nat_lit 1048576), (nat_lit 282574505185552)), ((nat_lit 1048576), (nat_lit
  300166977556752)), ((nat_lit 1048576), (nat_lit 281543713030657)), ((nat_lit 1048576), (nat_lit
  299136185401857)), ((nat_lit 1048576), (nat_lit 282643510989312)), ((nat_lit 1048576), (nat_lit
  580542441521681)), ((nat_lit 1048576), (nat_lit 564049767109136)), ((nat_lit 1048576), (nat_lit
  563018974954241)), ((nat_lit 1048576), (nat_lit 4521191814533137)), ((nat_lit 1048576), (nat_lit
  4538784286904337)), ((nat_lit 1048576), (nat_lit 4504699140120592)), ((nat_lit 1048576),
  (nat_lit 4522291612491792)), ((nat_lit 1048576), (nat_lit 4503668347965697)), ((nat_lit
  1048576), (nat_lit 4521260820336897)), ((nat_lit 1048576), (nat_lit 4504768145924352)),
  ((nat_lit 1048576), (nat_lit 4785074604085521)), ((nat_lit 1048576), (nat_lit
  4802667076456721)), ((nat_lit 1048576), (nat_lit 4786174402044176)), ((nat_lit 1048576),
  (nat_lit 4785143609889281)), ((nat_lit 1048576), (nat_lit 5066549866009105)), ((nat_lit
  1048576), (nat_lit 9024791711391761)), ((nat_lit 1048576), (nat_lit 9008299036979216)),
  ((nat_lit 1048576), (nat_lit 9007268244824321)), ((nat_lit 1048576), (nat_lit
  9288674500944145)), ((nat_lit 2097152), (nat_lit 17592204005649)), ((nat_lit 2097152), (nat_lit
  35184676376849)), ((nat_lit 2097152), (nat_lit 1099529593104)), ((nat_lit 2097152), (nat_lit
  18692001964304)), ((nat_lit 2097152), (nat_lit 68737438209)), ((nat_lit 2097152), (nat_lit
  17661209809409)), ((nat_lit 2097152), (nat_lit 1168535396864)), ((nat_lit 2097152), (nat_lit
  281474993558033)), ((nat_lit 2097152), (nat_lit 299067465929233)), ((nat_lit 2097152), (nat_lit
  282574791516688)), ((nat_lit 2097152), (nat_lit 281543999361793)), ((nat_lit 2097152), (nat_lit
  562950255481617)), ((nat_lit 2097152), (nat_lit 4503599628493073)), ((nat_lit 2097152), (nat_lit
  4521192100864273)), ((nat_lit 2097152), (nat_lit 4504699426451728)), ((nat_lit 2097152),
  (nat_lit 4503668634296833)), ((nat_lit 2097152), (nat_lit 4785074890416657)), ((nat_lit
  2097152), (nat_lit 9007199525351697)), ((nat_lit 3145728), (nat_lit 17965585)), ((nat_lit
  3145728), (nat_lit 17592490336785)), ((nat_lit 3145728), (nat_lit 1099815924240)), ((nat_lit
  3145728), (nat_lit 69023769345)), ((nat_lit 3145728), (nat_lit 281475279889169)), ((nat_lit
  3145728), (nat_lit 4503599914824209)), ((nat_lit 4194304), (nat_lit 304296721))]
/-- The packed raises of the exponents of numerators. -/
def Et10 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 18691715633168)), ((nat_lit 1048576),
  (nat_lit 36284188004368)),
  ((nat_lit 1048576), (nat_lit 17660923478273)), ((nat_lit 1048576), (nat_lit 35253395849473)),
  ((nat_lit 1048576), (nat_lit 1168249065728)), ((nat_lit 1048576), (nat_lit 18760721436928)),
  ((nat_lit 1048576), (nat_lit 299067179598097)), ((nat_lit 1048576), (nat_lit 316659651969297)),
  ((nat_lit 1048576), (nat_lit 282574505185552)), ((nat_lit 1048576), (nat_lit 300166977556752)),
  ((nat_lit 1048576), (nat_lit 281543713030657)), ((nat_lit 1048576), (nat_lit 299136185401857)),
  ((nat_lit 1048576), (nat_lit 282643510989312)), ((nat_lit 1048576), (nat_lit 580542441521681)),
  ((nat_lit 1048576), (nat_lit 564049767109136)), ((nat_lit 1048576), (nat_lit 563018974954241)),
  ((nat_lit 1048576), (nat_lit 4521191814533137)), ((nat_lit 1048576), (nat_lit
  4538784286904337)), ((nat_lit 1048576), (nat_lit 4504699140120592)), ((nat_lit 1048576),
  (nat_lit 4522291612491792)), ((nat_lit 1048576), (nat_lit 4503668347965697)), ((nat_lit
  1048576), (nat_lit 4521260820336897)), ((nat_lit 1048576), (nat_lit 4504768145924352)),
  ((nat_lit 1048576), (nat_lit 4785074604085521)), ((nat_lit 1048576), (nat_lit
  4802667076456721)), ((nat_lit 1048576), (nat_lit 4786174402044176)), ((nat_lit 1048576),
  (nat_lit 4785143609889281)), ((nat_lit 1048576), (nat_lit 5066549866009105)), ((nat_lit
  1048576), (nat_lit 9024791711391761)), ((nat_lit 1048576), (nat_lit 9008299036979216)),
  ((nat_lit 1048576), (nat_lit 9007268244824321)), ((nat_lit 1048576), (nat_lit
  9288674500944145)), ((nat_lit 2097152), (nat_lit 17592204005649)), ((nat_lit 2097152), (nat_lit
  35184676376849)), ((nat_lit 2097152), (nat_lit 1099529593104)), ((nat_lit 2097152), (nat_lit
  18692001964304)), ((nat_lit 2097152), (nat_lit 68737438209)), ((nat_lit 2097152), (nat_lit
  17661209809409)), ((nat_lit 2097152), (nat_lit 1168535396864)), ((nat_lit 2097152), (nat_lit
  281474993558033)), ((nat_lit 2097152), (nat_lit 299067465929233)), ((nat_lit 2097152), (nat_lit
  282574791516688)), ((nat_lit 2097152), (nat_lit 281543999361793)), ((nat_lit 2097152), (nat_lit
  562950255481617)), ((nat_lit 2097152), (nat_lit 4503599628493073)), ((nat_lit 2097152), (nat_lit
  4521192100864273)), ((nat_lit 2097152), (nat_lit 4504699426451728)), ((nat_lit 2097152),
  (nat_lit 4503668634296833)), ((nat_lit 2097152), (nat_lit 4785074890416657)), ((nat_lit
  2097152), (nat_lit 9007199525351697)), ((nat_lit 3145728), (nat_lit 17965585)), ((nat_lit
  3145728), (nat_lit 17592490336785)), ((nat_lit 3145728), (nat_lit 1099815924240)), ((nat_lit
  3145728), (nat_lit 69023769345)), ((nat_lit 3145728), (nat_lit 281475279889169)), ((nat_lit
  3145728), (nat_lit 4503599914824209)), ((nat_lit 4194304), (nat_lit 304296721))]
/-- The rows as pairs of natural numbers. -/
def V10 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0))]
/-- The columns of the rows. -/
def C10 : Cols := ⟨[(nat_lit 1298074213425962833187216344219648), (nat_lit
  1267649392484155456090038861823),
  (nat_lit 1236732295211434867162086400), (nat_lit 1329227995783708128828734653124837376),
  (nat_lit 1361129467683752646108271561716290027520), (nat_lit 4832159195500454851118081),
  (nat_lit 1181745669222511411200)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0)], [(nat_lit 17592472371200), (nat_lit 1099797958655), (nat_lit
  69005803760), (nat_lit 281475261923584), (nat_lit 4503599896858624), (nat_lit 0), (nat_lit
  286331136)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  841027823), (nat_lit 0)]⟩
/-! ### The class 11: 5 lines -/

/-- The exponents of the class 11. -/
noncomputable def A11 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit 8449),
  (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit 65808), (nat_lit 65809), (nat_lit
  65824), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664),
  (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit
  73984), (nat_lit 131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit
  135424)].map (digsK 5)
/-- The exponents of the class 11 with the total power of the variables off the face, packed. -/
def tE11 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) (.node (.node .leaf (nat_lit 4369)
  (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit 0) .leaf)) (nat_lit 8449) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) .leaf) (nat_lit
  65794) (nat_lit 0) (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf))) (nat_lit 65809) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0)
  .leaf) (nat_lit 69634) (nat_lit 0) (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf)
  (nat_lit 69649) (nat_lit 0) .leaf)) (nat_lit 69664) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit
  0) (.node .leaf (nat_lit 73729) (nat_lit 0) .leaf)))) (nat_lit 73744) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0)
  .leaf) (nat_lit 131344) (nat_lit 0) (.node (.node .leaf (nat_lit 135169) (nat_lit 0) .leaf)
  (nat_lit 135184) (nat_lit 0) .leaf)) (nat_lit 135424) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit 1048834) (nat_lit 0) .leaf) (nat_lit 1048848)
  (nat_lit 0) (.node .leaf (nat_lit 1048849) (nat_lit 0) .leaf))) (nat_lit 1048864) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf) (nat_lit 1052674)
  (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) (.node (.node .leaf (nat_lit 1052689) (nat_lit
  0) .leaf) (nat_lit 1052704) (nat_lit 0) .leaf)) (nat_lit 1052928) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit
  1056769) (nat_lit 0) (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf))))) (nat_lit 1057024)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf)
  (nat_lit 1114114) (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) (.node (.node .leaf (nat_lit
  1114129) (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0) .leaf)) (nat_lit 1114368) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit 1114384) (nat_lit 0)
  .leaf) (nat_lit 1118208) (nat_lit 0) (.node .leaf (nat_lit 1118209) (nat_lit 0) .leaf)))
  (nat_lit 1118224) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1118464) (nat_lit 0)
  .leaf) (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit 0) .leaf)) (nat_lit 1183744)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2097153) (nat_lit 0) .leaf) (nat_lit 2097154)
  (nat_lit 0) .leaf) (nat_lit 2097168) (nat_lit 0) (.node .leaf (nat_lit 2097169) (nat_lit 0)
  .leaf)))) (nat_lit 2097184) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  2097408) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) .leaf) (nat_lit 2097424) (nat_lit 0)
  (.node (.node .leaf (nat_lit 2101248) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0) .leaf))
  (nat_lit 2101264) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2101504) (nat_lit 0) .leaf)
  (nat_lit 2105344) (nat_lit 0) .leaf) (nat_lit 2162688) (nat_lit 0) (.node .leaf (nat_lit
  2162689) (nat_lit 0) .leaf))) (nat_lit 2162704) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 2162944) (nat_lit 0) .leaf) (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 2228224)
  (nat_lit 0) (.node (.node .leaf (nat_lit 3145728) (nat_lit 0) .leaf) (nat_lit 3145729) (nat_lit
  0) .leaf)) (nat_lit 3145744) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 3145984) (nat_lit
  0) .leaf) (nat_lit 3149824) (nat_lit 0) .leaf) (nat_lit 3211264) (nat_lit 0) (.node .leaf
  (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E11 : List (List ℕ) := (keysK tE11).map (digsK 6)
/-- The rows of the class 11, with the losses. -/
def U11 : List (List ℤ) := [[0, 0, -1, 0, 0, 1], [0, 0, 1, 0, 1, -1, 1], [0, 0, 1, 1, 0, -1, 1],
  [0, 0, 1, 1, 1, -2, 1],
  [1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1],
  [-1, -1, -1, -1, -1, 4], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0,
  1, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 11. -/
def S11 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 1], [[0, 0, 1, 0, 0, 1], [0, 0, 1,
  0, 3, 1], [0, 0, 1, 3, 0, 1], [0, 3, 1, 0,
  0, 1], [3, 0, 1, 0, 0, 1]]), ([0, 0, 1, 0, 1, -1, 1], [[0, 0, 0, 0, 1, 1], [0, 0, 0, 3, 1, 1],
  [0, 3, 0, 0, 1, 1], [3, 0, 0, 0, 1, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 1], [0, 0,
  0, 1, 3, 1], [0, 2, 0, 1, 1, 1], [2, 0, 0, 1, 1, 1]]), ([0, 0, 1, 1, 1, -2, 1], [[0, 0, 1, 0, 1,
  1], [0, 0, 1, 1, 0, 1], [0, 2, 1, 0, 1, 1], [0, 2, 1, 1, 0, 1], [2, 0, 1, 0, 1, 1], [2, 0, 1, 1,
  0, 1]]), ([1, 1, 1, 0, 0, -1, 1], [[0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 2, 1], [0, 1, 0, 2, 1, 1],
  [1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 2, 1], [1, 0, 0, 2, 1, 1]]), ([1, 1, 1, 0, 1, -2, 1], [[0, 0,
  1, 2, 1, 1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 2, 0, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 2, 0, 1]]),
  ([1, 1, 1, 1, 1, -3, 1], [[0, 0, 1, 0, 2, 1], [0, 0, 1, 1, 1, 1], [0, 1, 1, 0, 1, 1], [1, 0, 1,
  0, 1, 1]]), ([1, 1, 1, 1, 0, -2, 1], [[0, 0, 1, 1, 2, 1], [0, 1, 1, 0, 2, 1], [1, 0, 1, 0, 2,
  1]])]
theorem ok11 : FacetFamily.Ok 5 (A11.map fun a => (a, 1)) U11 ![17, 17, 19, 26, 26] 28 4 S11 :=
  by decide +kernel
/-- The facet family of the class 11. -/
noncomputable def F11 : FacetFamily 5 := FacetFamily.ofCheck (A11.map fun a => (a, 1)) U11 _ _ 4
  S11 ok11
/-- The packed raises of the exponents. -/
def As11 : List ℕ := [(nat_lit 299135899074816), (nat_lit 316728371446016), (nat_lit
  282643224658176), (nat_lit
  300235697029376), (nat_lit 283743022612736), (nat_lit 580611161002496), (nat_lit
  564118486585856), (nat_lit 4521260534005776), (nat_lit 4538853006376976), (nat_lit
  4504767859589136), (nat_lit 4522360331960336), (nat_lit 4505867657543696), (nat_lit
  4802666790125569), (nat_lit 4820259262496769), (nat_lit 4786174115708929), (nat_lit
  4803766588080129), (nat_lit 4787273913663489), (nat_lit 4785143323562256), (nat_lit
  4802735795933456), (nat_lit 4786243121516816), (nat_lit 5084142052053249), (nat_lit
  5067649377636609), (nat_lit 5066618585489936), (nat_lit 9024860430864416), (nat_lit
  9008367756447776), (nat_lit 9306266686984209), (nat_lit 9289774012567569), (nat_lit
  9288743220420896)]
/-- The packed raises of all exponents. -/
def Es11 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 299135899074816)), ((nat_lit 0), (nat_lit
  316728371446016)), ((nat_lit
  0), (nat_lit 282643224658176)), ((nat_lit 0), (nat_lit 300235697029376)), ((nat_lit 0), (nat_lit
  283743022612736)), ((nat_lit 0), (nat_lit 580611161002496)), ((nat_lit 0), (nat_lit
  564118486585856)), ((nat_lit 0), (nat_lit 4521260534005776)), ((nat_lit 0), (nat_lit
  4538853006376976)), ((nat_lit 0), (nat_lit 4504767859589136)), ((nat_lit 0), (nat_lit
  4522360331960336)), ((nat_lit 0), (nat_lit 4505867657543696)), ((nat_lit 0), (nat_lit
  4802666790125569)), ((nat_lit 0), (nat_lit 4820259262496769)), ((nat_lit 0), (nat_lit
  4786174115708929)), ((nat_lit 0), (nat_lit 4803766588080129)), ((nat_lit 0), (nat_lit
  4787273913663489)), ((nat_lit 0), (nat_lit 4785143323562256)), ((nat_lit 0), (nat_lit
  4802735795933456)), ((nat_lit 0), (nat_lit 4786243121516816)), ((nat_lit 0), (nat_lit
  5084142052053249)), ((nat_lit 0), (nat_lit 5067649377636609)), ((nat_lit 0), (nat_lit
  5066618585489936)), ((nat_lit 0), (nat_lit 9024860430864416)), ((nat_lit 0), (nat_lit
  9008367756447776)), ((nat_lit 0), (nat_lit 9306266686984209)), ((nat_lit 0), (nat_lit
  9289774012567569)), ((nat_lit 0), (nat_lit 9288743220420896)), ((nat_lit 1048576), (nat_lit
  17660923478288)), ((nat_lit 1048576), (nat_lit 35253395849488)), ((nat_lit 1048576), (nat_lit
  1168249061648)), ((nat_lit 1048576), (nat_lit 18760721432848)), ((nat_lit 1048576), (nat_lit
  2268047016208)), ((nat_lit 1048576), (nat_lit 299067179598081)), ((nat_lit 1048576), (nat_lit
  316659651969281)), ((nat_lit 1048576), (nat_lit 282574505181441)), ((nat_lit 1048576), (nat_lit
  300166977552641)), ((nat_lit 1048576), (nat_lit 283674303136001)), ((nat_lit 1048576), (nat_lit
  281543713034768)), ((nat_lit 1048576), (nat_lit 299136185405968)), ((nat_lit 1048576), (nat_lit
  282643510989328)), ((nat_lit 1048576), (nat_lit 580542441525761)), ((nat_lit 1048576), (nat_lit
  564049767109121)), ((nat_lit 1048576), (nat_lit 563018974962448)), ((nat_lit 1048576), (nat_lit
  4521191814529041)), ((nat_lit 1048576), (nat_lit 4538784286900241)), ((nat_lit 1048576),
  (nat_lit 4504699140112401)), ((nat_lit 1048576), (nat_lit 4522291612483601)), ((nat_lit
  1048576), (nat_lit 4505798938066961)), ((nat_lit 1048576), (nat_lit 4503668347965728)),
  ((nat_lit 1048576), (nat_lit 4521260820336928)), ((nat_lit 1048576), (nat_lit
  4504768145920288)), ((nat_lit 1048576), (nat_lit 4785074604085521)), ((nat_lit 1048576),
  (nat_lit 4802667076456721)), ((nat_lit 1048576), (nat_lit 4786174402040081)), ((nat_lit
  1048576), (nat_lit 4785143609893408)), ((nat_lit 1048576), (nat_lit 5066549866013201)),
  ((nat_lit 1048576), (nat_lit 9024791711387681)), ((nat_lit 1048576), (nat_lit
  9008299036971041)), ((nat_lit 1048576), (nat_lit 9007268244824368)), ((nat_lit 1048576),
  (nat_lit 9288674500944161)), ((nat_lit 2097152), (nat_lit 17592204001553)), ((nat_lit 2097152),
  (nat_lit 35184676372753)), ((nat_lit 2097152), (nat_lit 1099529584913)), ((nat_lit 2097152),
  (nat_lit 18692001956113)), ((nat_lit 2097152), (nat_lit 2199327539473)), ((nat_lit 2097152),
  (nat_lit 68737438240)), ((nat_lit 2097152), (nat_lit 17661209809440)), ((nat_lit 2097152),
  (nat_lit 1168535392800)), ((nat_lit 2097152), (nat_lit 281474993558033)), ((nat_lit 2097152),
  (nat_lit 299067465929233)), ((nat_lit 2097152), (nat_lit 282574791512593)), ((nat_lit 2097152),
  (nat_lit 281543999365920)), ((nat_lit 2097152), (nat_lit 562950255485713)), ((nat_lit 2097152),
  (nat_lit 4503599628488993)), ((nat_lit 2097152), (nat_lit 4521192100860193)), ((nat_lit
  2097152), (nat_lit 4504699426443553)), ((nat_lit 2097152), (nat_lit 4503668634296880)),
  ((nat_lit 2097152), (nat_lit 4785074890416673)), ((nat_lit 2097152), (nat_lit
  9007199525347633)), ((nat_lit 3145728), (nat_lit 17961505)), ((nat_lit 3145728), (nat_lit
  17592490332705)), ((nat_lit 3145728), (nat_lit 1099815916065)), ((nat_lit 3145728), (nat_lit
  69023769392)), ((nat_lit 3145728), (nat_lit 281475279889185)), ((nat_lit 3145728), (nat_lit
  4503599914820145)), ((nat_lit 4194304), (nat_lit 304292657))]
/-- The packed raises of the exponents of numerators. -/
def Et11 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 17660923478288)), ((nat_lit 1048576),
  (nat_lit 35253395849488)),
  ((nat_lit 1048576), (nat_lit 1168249061648)), ((nat_lit 1048576), (nat_lit 18760721432848)),
  ((nat_lit 1048576), (nat_lit 2268047016208)), ((nat_lit 1048576), (nat_lit 299067179598081)),
  ((nat_lit 1048576), (nat_lit 316659651969281)), ((nat_lit 1048576), (nat_lit 282574505181441)),
  ((nat_lit 1048576), (nat_lit 300166977552641)), ((nat_lit 1048576), (nat_lit 283674303136001)),
  ((nat_lit 1048576), (nat_lit 281543713034768)), ((nat_lit 1048576), (nat_lit 299136185405968)),
  ((nat_lit 1048576), (nat_lit 282643510989328)), ((nat_lit 1048576), (nat_lit 580542441525761)),
  ((nat_lit 1048576), (nat_lit 564049767109121)), ((nat_lit 1048576), (nat_lit 563018974962448)),
  ((nat_lit 1048576), (nat_lit 4521191814529041)), ((nat_lit 1048576), (nat_lit
  4538784286900241)), ((nat_lit 1048576), (nat_lit 4504699140112401)), ((nat_lit 1048576),
  (nat_lit 4522291612483601)), ((nat_lit 1048576), (nat_lit 4505798938066961)), ((nat_lit
  1048576), (nat_lit 4503668347965728)), ((nat_lit 1048576), (nat_lit 4521260820336928)),
  ((nat_lit 1048576), (nat_lit 4504768145920288)), ((nat_lit 1048576), (nat_lit
  4785074604085521)), ((nat_lit 1048576), (nat_lit 4802667076456721)), ((nat_lit 1048576),
  (nat_lit 4786174402040081)), ((nat_lit 1048576), (nat_lit 4785143609893408)), ((nat_lit
  1048576), (nat_lit 5066549866013201)), ((nat_lit 1048576), (nat_lit 9024791711387681)),
  ((nat_lit 1048576), (nat_lit 9008299036971041)), ((nat_lit 1048576), (nat_lit
  9007268244824368)), ((nat_lit 1048576), (nat_lit 9288674500944161)), ((nat_lit 2097152),
  (nat_lit 17592204001553)), ((nat_lit 2097152), (nat_lit 35184676372753)), ((nat_lit 2097152),
  (nat_lit 1099529584913)), ((nat_lit 2097152), (nat_lit 18692001956113)), ((nat_lit 2097152),
  (nat_lit 2199327539473)), ((nat_lit 2097152), (nat_lit 68737438240)), ((nat_lit 2097152),
  (nat_lit 17661209809440)), ((nat_lit 2097152), (nat_lit 1168535392800)), ((nat_lit 2097152),
  (nat_lit 281474993558033)), ((nat_lit 2097152), (nat_lit 299067465929233)), ((nat_lit 2097152),
  (nat_lit 282574791512593)), ((nat_lit 2097152), (nat_lit 281543999365920)), ((nat_lit 2097152),
  (nat_lit 562950255485713)), ((nat_lit 2097152), (nat_lit 4503599628488993)), ((nat_lit 2097152),
  (nat_lit 4521192100860193)), ((nat_lit 2097152), (nat_lit 4504699426443553)), ((nat_lit
  2097152), (nat_lit 4503668634296880)), ((nat_lit 2097152), (nat_lit 4785074890416673)),
  ((nat_lit 2097152), (nat_lit 9007199525347633)), ((nat_lit 3145728), (nat_lit 17961505)),
  ((nat_lit 3145728), (nat_lit 17592490332705)), ((nat_lit 3145728), (nat_lit 1099815916065)),
  ((nat_lit 3145728), (nat_lit 69023769392)), ((nat_lit 3145728), (nat_lit 281475279889185)),
  ((nat_lit 3145728), (nat_lit 4503599914820145)), ((nat_lit 4194304), (nat_lit 304292657))]
/-- The rows as pairs of natural numbers. -/
def V11 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0))]
/-- The columns of the rows. -/
def C11 : Cols := ⟨[(nat_lit 1298074213425962833187216344219648), (nat_lit
  1267649392484155456088965120000),
  (nat_lit 1236732295211434868235830271), (nat_lit 1329227995783708128828734654198579200),
  (nat_lit 1361129467683752646108271561716290028544), (nat_lit 4832159195500453777374209),
  (nat_lit 1181745669222511412224)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0)], [(nat_lit 17592472371200), (nat_lit 1099797954560), (nat_lit
  69005807887), (nat_lit 281475261927680), (nat_lit 4503599896858640), (nat_lit 0), (nat_lit
  286331152)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  841031951), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleKey
