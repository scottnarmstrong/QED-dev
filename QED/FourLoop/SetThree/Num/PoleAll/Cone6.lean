/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 20 to 22 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 20: 5 lines -/

/-- The exponents of the class 20. -/
noncomputable def A20 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit 8449),
  (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit 65808), (nat_lit 65809), (nat_lit
  65824), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 131329), (nat_lit
  131344), (nat_lit 135169), (nat_lit 135184)].map (digsK 5)
/-- The exponents of the class 20 with the total power of the variables off the face, packed. -/
def tE20 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) (.node (.node .leaf (nat_lit 4369)
  (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit 0) .leaf)) (nat_lit 8449) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) .leaf) (nat_lit
  65794) (nat_lit 0) (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf))) (nat_lit 65809) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0)
  .leaf) (nat_lit 69634) (nat_lit 0) (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf)
  (nat_lit 69649) (nat_lit 0) .leaf)) (nat_lit 69664) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit
  0) (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf)))) (nat_lit 131329) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 131344) (nat_lit 0) .leaf) (nat_lit 135169) (nat_lit 0)
  .leaf) (nat_lit 135184) (nat_lit 0) (.node (.node .leaf (nat_lit 1048833) (nat_lit 0) .leaf)
  (nat_lit 1048834) (nat_lit 0) .leaf)) (nat_lit 1048848) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 1048849) (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit 0) .leaf) (nat_lit 1052673)
  (nat_lit 0) (.node .leaf (nat_lit 1052674) (nat_lit 0) .leaf))) (nat_lit 1052688) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 1052689) (nat_lit 0) .leaf) (nat_lit 1052704)
  (nat_lit 0) .leaf) (nat_lit 1052928) (nat_lit 0) (.node .leaf (nat_lit 1052929) (nat_lit 0)
  .leaf)) (nat_lit 1052944) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1056769) (nat_lit 0)
  .leaf) (nat_lit 1056784) (nat_lit 0) .leaf) (nat_lit 1057024) (nat_lit 0) (.node .leaf (nat_lit
  1114113) (nat_lit 0) .leaf))))) (nat_lit 1114114) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114129) (nat_lit 0) .leaf) (nat_lit
  1114144) (nat_lit 0) (.node (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369)
  (nat_lit 0) .leaf)) (nat_lit 1114384) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1118208)
  (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node
  .leaf (nat_lit 1118464) (nat_lit 0) .leaf))) (nat_lit 1122304) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit
  1179904) (nat_lit 0) (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf)) (nat_lit 2097153)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2097154) (nat_lit 0) .leaf) (nat_lit 2097168)
  (nat_lit 0) .leaf) (nat_lit 2097169) (nat_lit 0) (.node .leaf (nat_lit 2097184) (nat_lit 0)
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
noncomputable def E20 : List (List ℕ) := (keysK tE20).map (digsK 6)
/-- The rows of the class 20, with the losses. -/
def U20 : List (List ℤ) := [[0, 0, -1, 0, 0, 1], [0, 0, 1, 0, 1, -1, 1], [0, 0, 1, 1, 0, -1, 1],
  [0, 0, 1, 1, 1, -2, 1],
  [1, 1, 0, 0, 0, -1, 1], [-1, -1, -1, -1, -1, 4], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0,
  0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 20. -/
def S20 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 1], [[0, 0, 1, 0, 0, 1], [0, 0, 1,
  0, 3, 1], [0, 0, 1, 3, 0, 1], [0, 3, 1, 0,
  0, 1], [3, 0, 1, 0, 0, 1]]), ([0, 0, 1, 0, 1, -1, 1], [[0, 0, 0, 0, 1, 1], [0, 0, 0, 3, 1, 1],
  [0, 3, 0, 0, 1, 1], [3, 0, 0, 0, 1, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 1], [0, 0,
  0, 1, 3, 1], [0, 2, 0, 1, 1, 1], [2, 0, 0, 1, 1, 1]]), ([0, 0, 1, 1, 1, -2, 1], [[0, 0, 1, 0, 1,
  1], [0, 0, 1, 1, 0, 1], [0, 2, 1, 0, 1, 1], [0, 2, 1, 1, 0, 1], [2, 0, 1, 0, 1, 1], [2, 0, 1, 1,
  0, 1]]), ([1, 1, 0, 0, 0, -1, 1], [[0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 2, 1], [0, 1, 0, 2, 1, 1],
  [0, 1, 1, 0, 1, 1], [0, 1, 1, 0, 2, 1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 2, 0, 1], [1, 0, 0, 1, 1,
  1], [1, 0, 0, 1, 2, 1], [1, 0, 0, 2, 1, 1], [1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 1], [1, 0, 1, 1,
  0, 1], [1, 0, 1, 2, 0, 1]])]
theorem ok20 : FacetFamily.Ok 5 (A20.map fun a => (a, 1)) U20 ![17, 17, 16, 22, 22] 25 4 S20 :=
  by decide +kernel
/-- The facet family of the class 20. -/
noncomputable def F20 : FacetFamily 5 := FacetFamily.ofCheck (A20.map fun a => (a, 1)) U20 _ _ 4
  S20 ok20
/-- The packed raises of the exponents. -/
def As20 : List ℕ := [(nat_lit 73031221504), (nat_lit 77326254336), (nat_lit 69004689664),
  (nat_lit 73299722496),
  (nat_lit 69273190656), (nat_lit 141750702592), (nat_lit 137724170752), (nat_lit 1103823372304),
  (nat_lit 1108118405136), (nat_lit 1099796840464), (nat_lit 1104091873296), (nat_lit
  1100065341456), (nat_lit 1172526071809), (nat_lit 1176821104641), (nat_lit 1168499539969),
  (nat_lit 1172794572801), (nat_lit 1168768040961), (nat_lit 1172542853392), (nat_lit
  1168516321552), (nat_lit 1241245552897), (nat_lit 1237219021057), (nat_lit 2203335004192),
  (nat_lit 2199308472352), (nat_lit 2272037703697), (nat_lit 2268011171857)]
/-- The packed raises of all exponents. -/
def Es20 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 73031221504)), ((nat_lit 0), (nat_lit
  77326254336)), ((nat_lit 0),
  (nat_lit 69004689664)), ((nat_lit 0), (nat_lit 73299722496)), ((nat_lit 0), (nat_lit
  69273190656)), ((nat_lit 0), (nat_lit 141750702592)), ((nat_lit 0), (nat_lit 137724170752)),
  ((nat_lit 0), (nat_lit 1103823372304)), ((nat_lit 0), (nat_lit 1108118405136)), ((nat_lit 0),
  (nat_lit 1099796840464)), ((nat_lit 0), (nat_lit 1104091873296)), ((nat_lit 0), (nat_lit
  1100065341456)), ((nat_lit 0), (nat_lit 1172526071809)), ((nat_lit 0), (nat_lit 1176821104641)),
  ((nat_lit 0), (nat_lit 1168499539969)), ((nat_lit 0), (nat_lit 1172794572801)), ((nat_lit 0),
  (nat_lit 1168768040961)), ((nat_lit 0), (nat_lit 1172542853392)), ((nat_lit 0), (nat_lit
  1168516321552)), ((nat_lit 0), (nat_lit 1241245552897)), ((nat_lit 0), (nat_lit 1237219021057)),
  ((nat_lit 0), (nat_lit 2203335004192)), ((nat_lit 0), (nat_lit 2199308472352)), ((nat_lit 0),
  (nat_lit 2272037703697)), ((nat_lit 0), (nat_lit 2268011171857)), ((nat_lit 1048576), (nat_lit
  4311810320)), ((nat_lit 1048576), (nat_lit 8606843152)), ((nat_lit 1048576), (nat_lit
  285278480)), ((nat_lit 1048576), (nat_lit 4580311312)), ((nat_lit 1048576), (nat_lit
  553779472)), ((nat_lit 1048576), (nat_lit 73014509825)), ((nat_lit 1048576), (nat_lit
  77309542657)), ((nat_lit 1048576), (nat_lit 68987977985)), ((nat_lit 1048576), (nat_lit
  73283010817)), ((nat_lit 1048576), (nat_lit 69256478977)), ((nat_lit 1048576), (nat_lit
  68736258576)), ((nat_lit 1048576), (nat_lit 73031291408)), ((nat_lit 1048576), (nat_lit
  69004759568)), ((nat_lit 1048576), (nat_lit 141733990913)), ((nat_lit 1048576), (nat_lit
  137707459073)), ((nat_lit 1048576), (nat_lit 137455739664)), ((nat_lit 1048576), (nat_lit
  1103806660625)), ((nat_lit 1048576), (nat_lit 1108101693457)), ((nat_lit 1048576), (nat_lit
  1099780128785)), ((nat_lit 1048576), (nat_lit 1104075161617)), ((nat_lit 1048576), (nat_lit
  1100048629777)), ((nat_lit 1048576), (nat_lit 1099528409376)), ((nat_lit 1048576), (nat_lit
  1103823442208)), ((nat_lit 1048576), (nat_lit 1099796910368)), ((nat_lit 1048576), (nat_lit
  1168231108881)), ((nat_lit 1048576), (nat_lit 1172526141713)), ((nat_lit 1048576), (nat_lit
  1168499609873)), ((nat_lit 1048576), (nat_lit 1168247890464)), ((nat_lit 1048576), (nat_lit
  1236950589969)), ((nat_lit 1048576), (nat_lit 2203318292513)), ((nat_lit 1048576), (nat_lit
  2199291760673)), ((nat_lit 1048576), (nat_lit 2199040041264)), ((nat_lit 1048576), (nat_lit
  2267742740769)), ((nat_lit 2097152), (nat_lit 4295098641)), ((nat_lit 2097152), (nat_lit
  8590131473)), ((nat_lit 2097152), (nat_lit 268566801)), ((nat_lit 2097152), (nat_lit
  4563599633)), ((nat_lit 2097152), (nat_lit 537067793)), ((nat_lit 2097152), (nat_lit 16847392)),
  ((nat_lit 2097152), (nat_lit 4311880224)), ((nat_lit 2097152), (nat_lit 285348384)), ((nat_lit
  2097152), (nat_lit 68719546897)), ((nat_lit 2097152), (nat_lit 73014579729)), ((nat_lit
  2097152), (nat_lit 68988047889)), ((nat_lit 2097152), (nat_lit 68736328480)), ((nat_lit
  2097152), (nat_lit 137439027985)), ((nat_lit 2097152), (nat_lit 1099511697697)), ((nat_lit
  2097152), (nat_lit 1103806730529)), ((nat_lit 2097152), (nat_lit 1099780198689)), ((nat_lit
  2097152), (nat_lit 1099528479280)), ((nat_lit 2097152), (nat_lit 1168231178785)), ((nat_lit
  2097152), (nat_lit 2199023329585)), ((nat_lit 3145728), (nat_lit 135713)), ((nat_lit 3145728),
  (nat_lit 4295168545)), ((nat_lit 3145728), (nat_lit 268636705)), ((nat_lit 3145728), (nat_lit
  16917296)), ((nat_lit 3145728), (nat_lit 68719616801)), ((nat_lit 3145728), (nat_lit
  1099511767601)), ((nat_lit 4194304), (nat_lit 205617))]
/-- The packed raises of the exponents of numerators. -/
def Et20 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 4311810320)), ((nat_lit 1048576),
  (nat_lit 8606843152)), ((nat_lit
  1048576), (nat_lit 285278480)), ((nat_lit 1048576), (nat_lit 4580311312)), ((nat_lit 1048576),
  (nat_lit 553779472)), ((nat_lit 1048576), (nat_lit 73014509825)), ((nat_lit 1048576), (nat_lit
  77309542657)), ((nat_lit 1048576), (nat_lit 68987977985)), ((nat_lit 1048576), (nat_lit
  73283010817)), ((nat_lit 1048576), (nat_lit 69256478977)), ((nat_lit 1048576), (nat_lit
  68736258576)), ((nat_lit 1048576), (nat_lit 73031291408)), ((nat_lit 1048576), (nat_lit
  69004759568)), ((nat_lit 1048576), (nat_lit 141733990913)), ((nat_lit 1048576), (nat_lit
  137707459073)), ((nat_lit 1048576), (nat_lit 137455739664)), ((nat_lit 1048576), (nat_lit
  1103806660625)), ((nat_lit 1048576), (nat_lit 1108101693457)), ((nat_lit 1048576), (nat_lit
  1099780128785)), ((nat_lit 1048576), (nat_lit 1104075161617)), ((nat_lit 1048576), (nat_lit
  1100048629777)), ((nat_lit 1048576), (nat_lit 1099528409376)), ((nat_lit 1048576), (nat_lit
  1103823442208)), ((nat_lit 1048576), (nat_lit 1099796910368)), ((nat_lit 1048576), (nat_lit
  1168231108881)), ((nat_lit 1048576), (nat_lit 1172526141713)), ((nat_lit 1048576), (nat_lit
  1168499609873)), ((nat_lit 1048576), (nat_lit 1168247890464)), ((nat_lit 1048576), (nat_lit
  1236950589969)), ((nat_lit 1048576), (nat_lit 2203318292513)), ((nat_lit 1048576), (nat_lit
  2199291760673)), ((nat_lit 1048576), (nat_lit 2199040041264)), ((nat_lit 1048576), (nat_lit
  2267742740769)), ((nat_lit 2097152), (nat_lit 4295098641)), ((nat_lit 2097152), (nat_lit
  8590131473)), ((nat_lit 2097152), (nat_lit 268566801)), ((nat_lit 2097152), (nat_lit
  4563599633)), ((nat_lit 2097152), (nat_lit 537067793)), ((nat_lit 2097152), (nat_lit 16847392)),
  ((nat_lit 2097152), (nat_lit 4311880224)), ((nat_lit 2097152), (nat_lit 285348384)), ((nat_lit
  2097152), (nat_lit 68719546897)), ((nat_lit 2097152), (nat_lit 73014579729)), ((nat_lit
  2097152), (nat_lit 68988047889)), ((nat_lit 2097152), (nat_lit 68736328480)), ((nat_lit
  2097152), (nat_lit 137439027985)), ((nat_lit 2097152), (nat_lit 1099511697697)), ((nat_lit
  2097152), (nat_lit 1103806730529)), ((nat_lit 2097152), (nat_lit 1099780198689)), ((nat_lit
  2097152), (nat_lit 1099528479280)), ((nat_lit 2097152), (nat_lit 1168231178785)), ((nat_lit
  2097152), (nat_lit 2199023329585)), ((nat_lit 3145728), (nat_lit 135713)), ((nat_lit 3145728),
  (nat_lit 4295168545)), ((nat_lit 3145728), (nat_lit 268636705)), ((nat_lit 3145728), (nat_lit
  16917296)), ((nat_lit 3145728), (nat_lit 68719616801)), ((nat_lit 3145728), (nat_lit
  1099511767601)), ((nat_lit 4194304), (nat_lit 205617))]
/-- The rows as pairs of natural numbers. -/
def V20 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit
  0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C20 : Cols := ⟨[(nat_lit 1208925818489828779491328), (nat_lit 1180590495917016088576), (nat_lit
  1151795605774795775), (nat_lit 1237940039284254376067072000), (nat_lit
  1267650600228228275597870105600), (nat_lit 4502497967209473), (nat_lit 1100586419200)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 4295032832), (nat_lit 268500992), (nat_lit 16781583), (nat_lit 68719481088), (nat_lit
  1099511631888), (nat_lit 0), (nat_lit 69904)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 73999), (nat_lit 0)]⟩
/-! ### The class 21: 5 lines -/

/-- The exponents of the class 21. -/
noncomputable def A21 : List (List ℕ) := [(nat_lit 4113), (nat_lit 4114), (nat_lit 4353), (nat_lit
  4354), (nat_lit 4368), (nat_lit 8209),
  (nat_lit 8449), (nat_lit 8464), (nat_lit 65553), (nat_lit 65554), (nat_lit 65793), (nat_lit
  65794), (nat_lit 65808), (nat_lit 69648), (nat_lit 69649), (nat_lit 69888), (nat_lit 69889),
  (nat_lit 69904), (nat_lit 73744), (nat_lit 73984), (nat_lit 131089), (nat_lit 131329), (nat_lit
  131344), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 21 with the total power of the variables off the face, packed. -/
def tE21 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4113) (nat_lit 0) .leaf)
  (nat_lit 4114) (nat_lit 0) .leaf) (nat_lit 4353) (nat_lit 0) (.node (.node .leaf (nat_lit 4354)
  (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) .leaf)) (nat_lit 8209) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 8449) (nat_lit 0) .leaf) (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65553)
  (nat_lit 0) (.node .leaf (nat_lit 65554) (nat_lit 0) .leaf))) (nat_lit 65793) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) .leaf)
  (nat_lit 69648) (nat_lit 0) (.node .leaf (nat_lit 69649) (nat_lit 0) .leaf)) (nat_lit 69888)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904)
  (nat_lit 0) .leaf) (nat_lit 73744) (nat_lit 0) (.node .leaf (nat_lit 73984) (nat_lit 0)
  .leaf)))) (nat_lit 131089) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 131329)
  (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) .leaf) (nat_lit 135184) (nat_lit 0) (.node .leaf
  (nat_lit 135424) (nat_lit 0) .leaf)) (nat_lit 1048593) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 1048594) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit 1048834)
  (nat_lit 0) (.node .leaf (nat_lit 1048848) (nat_lit 0) .leaf))) (nat_lit 1052673) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 1052674) (nat_lit 0) .leaf) (nat_lit 1052688)
  (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0) (.node .leaf (nat_lit 1052928) (nat_lit 0)
  .leaf)) (nat_lit 1052929) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052944) (nat_lit 0)
  .leaf) (nat_lit 1056769) (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) (.node .leaf (nat_lit
  1057024) (nat_lit 0) .leaf))))) (nat_lit 1114113) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1114114) (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit
  1114129) (nat_lit 0) (.node (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369)
  (nat_lit 0) .leaf)) (nat_lit 1114384) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1118208)
  (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node
  .leaf (nat_lit 1118464) (nat_lit 0) .leaf))) (nat_lit 1122304) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit
  1179904) (nat_lit 0) (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf)) (nat_lit 2097153)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2097154) (nat_lit 0) .leaf) (nat_lit 2097168)
  (nat_lit 0) .leaf) (nat_lit 2097169) (nat_lit 0) (.node .leaf (nat_lit 2097408) (nat_lit 0)
  .leaf)))) (nat_lit 2097409) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  2097424) (nat_lit 0) .leaf) (nat_lit 2101248) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0)
  (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf)) (nat_lit 2101504) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 2105344) (nat_lit 0) .leaf) (nat_lit 2162688) (nat_lit 0) .leaf) (nat_lit
  2162689) (nat_lit 0) (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf))) (nat_lit 2162944)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit
  2228224) (nat_lit 0) .leaf) (nat_lit 3145728) (nat_lit 0) (.node .leaf (nat_lit 3145729)
  (nat_lit 0) .leaf)) (nat_lit 3145744) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 3145984)
  (nat_lit 0) .leaf) (nat_lit 3149824) (nat_lit 0) .leaf) (nat_lit 3211264) (nat_lit 0) (.node
  .leaf (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E21 : List (List ℕ) := (keysK tE21).map (digsK 6)
/-- The rows of the class 21, with the losses. -/
def U21 : List (List ℤ) := [[-1, -2, -2, 0, 0, 4], [0, -1, 0, 0, 0, 1], [0, 0, -1, 0, 0, 1], [0,
  0, 0, 1, 1, -1, 1], [0, 1,
  1, 0, 0, -1, 1], [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1], [-1,
  -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0,
  0], [0, 0, 1, 0, 0, 0]]
/-- The completeness of the rows of the class 21. -/
def S21 : List (List ℤ × List (List ℤ)) := [([0, -1, 0, 0, 0, 1], [[0, 1, 0, 0, 0, 1], [0, 1, 0,
  0, 3, 1], [0, 1, 0, 3, 0, 1], [0, 1, 3, 0,
  0, 1], [3, 1, 0, 0, 0, 1]]), ([0, 1, 1, 0, 0, -1, 1], [[0, 0, 1, 0, 0, 1], [0, 0, 1, 0, 3, 1],
  [0, 0, 1, 3, 0, 1], [3, 0, 1, 0, 0, 1]]), ([0, 0, -1, 0, 0, 1], [[0, 1, 1, 0, 0, 1], [0, 1, 1,
  0, 2, 1], [0, 1, 1, 2, 0, 1], [2, 1, 1, 0, 0, 1]]), ([-1, -2, -2, 0, 0, 4], [[2, 0, 1, 0, 0, 1],
  [2, 0, 1, 0, 1, 1], [2, 0, 1, 1, 0, 1], [2, 1, 0, 0, 0, 1], [2, 1, 0, 0, 1, 1], [2, 1, 0, 1, 0,
  1]]), ([0, 0, 0, 1, 1, -1, 1], [[0, 0, 1, 0, 1, 1], [0, 0, 1, 1, 0, 1], [0, 1, 0, 0, 1, 1], [0,
  1, 0, 1, 0, 1], [0, 1, 1, 0, 1, 1], [0, 1, 1, 1, 0, 1]]), ([1, 1, 1, 0, 1, -2, 1], [[0, 0, 1, 2,
  1, 1], [0, 1, 0, 2, 1, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 2, 0, 1], [1, 1, 0, 1, 0, 1], [1, 1, 0,
  2, 0, 1]]), ([1, 1, 1, 1, 1, -3, 1], [[0, 0, 1, 0, 2, 1], [0, 0, 1, 1, 1, 1], [0, 1, 0, 0, 2,
  1], [0, 1, 0, 1, 1, 1], [1, 0, 1, 0, 1, 1], [1, 1, 0, 0, 1, 1]]), ([1, 1, 1, 1, 0, -2, 1], [[0,
  0, 1, 1, 2, 1], [0, 1, 0, 1, 2, 1], [1, 0, 1, 0, 2, 1], [1, 1, 0, 0, 2, 1]])]
theorem ok21 : FacetFamily.Ok 5 (A21.map fun a => (a, 1)) U21 ![18, 15, 15, 22, 22] 25 4 S21 :=
  by decide +kernel
/-- The facet family of the class 21. -/
noncomputable def F21 : FacetFamily 5 := FacetFamily.ofCheck (A21.map fun a => (a, 1)) U21 _ _ 4
  S21 ok21
/-- The packed raises of the exponents. -/
def As21 : List ℕ := [(nat_lit 300166691160321), (nat_lit 317759163465984), (nat_lit
  4522291341819921), (nat_lit
  4539883814125584), (nat_lit 4786174132551680), (nat_lit 301266488004865), (nat_lit
  4523391138664465), (nat_lit 4787273929396224), (nat_lit 299135883280641), (nat_lit
  316728355586304), (nat_lit 4521260533940241), (nat_lit 4538853006245904), (nat_lit
  4785143324672000), (nat_lit 282643207819522), (nat_lit 300235680125185), (nat_lit
  4504767858479122), (nat_lit 4522360330784785), (nat_lit 4786243121516544), (nat_lit
  283743004664066), (nat_lit 4505867655323666), (nat_lit 299204872245505), (nat_lit
  4521329522905105), (nat_lit 4785212313636864), (nat_lit 282712196784386), (nat_lit
  4504836847443986)]
/-- The packed raises of all exponents. -/
def Es21 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 300166691160321)), ((nat_lit 0), (nat_lit
  317759163465984)), ((nat_lit
  0), (nat_lit 4522291341819921)), ((nat_lit 0), (nat_lit 4539883814125584)), ((nat_lit 0),
  (nat_lit 4786174132551680)), ((nat_lit 0), (nat_lit 301266488004865)), ((nat_lit 0), (nat_lit
  4523391138664465)), ((nat_lit 0), (nat_lit 4787273929396224)), ((nat_lit 0), (nat_lit
  299135883280641)), ((nat_lit 0), (nat_lit 316728355586304)), ((nat_lit 0), (nat_lit
  4521260533940241)), ((nat_lit 0), (nat_lit 4538853006245904)), ((nat_lit 0), (nat_lit
  4785143324672000)), ((nat_lit 0), (nat_lit 282643207819522)), ((nat_lit 0), (nat_lit
  300235680125185)), ((nat_lit 0), (nat_lit 4504767858479122)), ((nat_lit 0), (nat_lit
  4522360330784785)), ((nat_lit 0), (nat_lit 4786243121516544)), ((nat_lit 0), (nat_lit
  283743004664066)), ((nat_lit 0), (nat_lit 4505867655323666)), ((nat_lit 0), (nat_lit
  299204872245505)), ((nat_lit 0), (nat_lit 4521329522905105)), ((nat_lit 0), (nat_lit
  4785212313636864)), ((nat_lit 0), (nat_lit 282712196784386)), ((nat_lit 0), (nat_lit
  4504836847443986)), ((nat_lit 1048576), (nat_lit 299067180646657)), ((nat_lit 1048576), (nat_lit
  316659652952320)), ((nat_lit 1048576), (nat_lit 4521191831306257)), ((nat_lit 1048576), (nat_lit
  4538784303611920)), ((nat_lit 1048576), (nat_lit 4785074622038016)), ((nat_lit 1048576),
  (nat_lit 18691714453779)), ((nat_lit 1048576), (nat_lit 36284186759442)), ((nat_lit 1048576),
  (nat_lit 282574505185538)), ((nat_lit 1048576), (nat_lit 300166977491201)), ((nat_lit 1048576),
  (nat_lit 4504699155845138)), ((nat_lit 1048576), (nat_lit 4522291628150801)), ((nat_lit
  1048576), (nat_lit 4786174418882560)), ((nat_lit 1048576), (nat_lit 19791511298323)), ((nat_lit
  1048576), (nat_lit 283674302030082)), ((nat_lit 1048576), (nat_lit 4505798952689682)), ((nat_lit
  1048576), (nat_lit 17660906574099)), ((nat_lit 1048576), (nat_lit 35253378879762)), ((nat_lit
  1048576), (nat_lit 281543697305858)), ((nat_lit 1048576), (nat_lit 299136169611521)), ((nat_lit
  1048576), (nat_lit 4503668347965458)), ((nat_lit 1048576), (nat_lit 4521260820271121)),
  ((nat_lit 1048576), (nat_lit 4785143611002880)), ((nat_lit 1048576), (nat_lit 1168231112980)),
  ((nat_lit 1048576), (nat_lit 18760703418643)), ((nat_lit 1048576), (nat_lit 282643494150402)),
  ((nat_lit 1048576), (nat_lit 4504768144810002)), ((nat_lit 1048576), (nat_lit 2268027957524)),
  ((nat_lit 1048576), (nat_lit 17729895538963)), ((nat_lit 1048576), (nat_lit 281612686270722)),
  ((nat_lit 1048576), (nat_lit 4503737336930322)), ((nat_lit 1048576), (nat_lit 1237220077844)),
  ((nat_lit 2097152), (nat_lit 17592203940115)), ((nat_lit 2097152), (nat_lit 35184676245778)),
  ((nat_lit 2097152), (nat_lit 281474994671874)), ((nat_lit 2097152), (nat_lit 299067466977537)),
  ((nat_lit 2097152), (nat_lit 4503599645331474)), ((nat_lit 2097152), (nat_lit
  4521192117637137)), ((nat_lit 2097152), (nat_lit 4785074908368896)), ((nat_lit 2097152),
  (nat_lit 1099528478996)), ((nat_lit 2097152), (nat_lit 18692000784659)), ((nat_lit 2097152),
  (nat_lit 282574791516418)), ((nat_lit 2097152), (nat_lit 4504699442176018)), ((nat_lit 2097152),
  (nat_lit 2199325323540)), ((nat_lit 2097152), (nat_lit 68720599316)), ((nat_lit 2097152),
  (nat_lit 17661192904979)), ((nat_lit 2097152), (nat_lit 281543983636738)), ((nat_lit 2097152),
  (nat_lit 4503668634296338)), ((nat_lit 2097152), (nat_lit 1168517443860)), ((nat_lit 2097152),
  (nat_lit 137709564180)), ((nat_lit 3145728), (nat_lit 17965332)), ((nat_lit 3145728), (nat_lit
  17592490270995)), ((nat_lit 3145728), (nat_lit 281475281002754)), ((nat_lit 3145728), (nat_lit
  4503599931662354)), ((nat_lit 3145728), (nat_lit 1099814809876)), ((nat_lit 3145728), (nat_lit
  69006930196)), ((nat_lit 4194304), (nat_lit 304296212))]
/-- The packed raises of the exponents of numerators. -/
def Et21 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 299067180646657)), ((nat_lit 1048576),
  (nat_lit 316659652952320)),
  ((nat_lit 1048576), (nat_lit 4521191831306257)), ((nat_lit 1048576), (nat_lit
  4538784303611920)), ((nat_lit 1048576), (nat_lit 4785074622038016)), ((nat_lit 1048576),
  (nat_lit 18691714453779)), ((nat_lit 1048576), (nat_lit 36284186759442)), ((nat_lit 1048576),
  (nat_lit 282574505185538)), ((nat_lit 1048576), (nat_lit 300166977491201)), ((nat_lit 1048576),
  (nat_lit 4504699155845138)), ((nat_lit 1048576), (nat_lit 4522291628150801)), ((nat_lit
  1048576), (nat_lit 4786174418882560)), ((nat_lit 1048576), (nat_lit 19791511298323)), ((nat_lit
  1048576), (nat_lit 283674302030082)), ((nat_lit 1048576), (nat_lit 4505798952689682)), ((nat_lit
  1048576), (nat_lit 17660906574099)), ((nat_lit 1048576), (nat_lit 35253378879762)), ((nat_lit
  1048576), (nat_lit 281543697305858)), ((nat_lit 1048576), (nat_lit 299136169611521)), ((nat_lit
  1048576), (nat_lit 4503668347965458)), ((nat_lit 1048576), (nat_lit 4521260820271121)),
  ((nat_lit 1048576), (nat_lit 4785143611002880)), ((nat_lit 1048576), (nat_lit 1168231112980)),
  ((nat_lit 1048576), (nat_lit 18760703418643)), ((nat_lit 1048576), (nat_lit 282643494150402)),
  ((nat_lit 1048576), (nat_lit 4504768144810002)), ((nat_lit 1048576), (nat_lit 2268027957524)),
  ((nat_lit 1048576), (nat_lit 17729895538963)), ((nat_lit 1048576), (nat_lit 281612686270722)),
  ((nat_lit 1048576), (nat_lit 4503737336930322)), ((nat_lit 1048576), (nat_lit 1237220077844)),
  ((nat_lit 2097152), (nat_lit 17592203940115)), ((nat_lit 2097152), (nat_lit 35184676245778)),
  ((nat_lit 2097152), (nat_lit 281474994671874)), ((nat_lit 2097152), (nat_lit 299067466977537)),
  ((nat_lit 2097152), (nat_lit 4503599645331474)), ((nat_lit 2097152), (nat_lit
  4521192117637137)), ((nat_lit 2097152), (nat_lit 4785074908368896)), ((nat_lit 2097152),
  (nat_lit 1099528478996)), ((nat_lit 2097152), (nat_lit 18692000784659)), ((nat_lit 2097152),
  (nat_lit 282574791516418)), ((nat_lit 2097152), (nat_lit 4504699442176018)), ((nat_lit 2097152),
  (nat_lit 2199325323540)), ((nat_lit 2097152), (nat_lit 68720599316)), ((nat_lit 2097152),
  (nat_lit 17661192904979)), ((nat_lit 2097152), (nat_lit 281543983636738)), ((nat_lit 2097152),
  (nat_lit 4503668634296338)), ((nat_lit 2097152), (nat_lit 1168517443860)), ((nat_lit 2097152),
  (nat_lit 137709564180)), ((nat_lit 3145728), (nat_lit 17965332)), ((nat_lit 3145728), (nat_lit
  17592490270995)), ((nat_lit 3145728), (nat_lit 281475281002754)), ((nat_lit 3145728), (nat_lit
  4503599931662354)), ((nat_lit 3145728), (nat_lit 1099814809876)), ((nat_lit 3145728), (nat_lit
  69006930196)), ((nat_lit 4194304), (nat_lit 304296212))]
/-- The rows as pairs of natural numbers. -/
def V21 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 4)], [(nat_lit 1),
  (nat_lit 2), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0))]
/-- The columns of the rows. -/
def C21 : Cols := ⟨[(nat_lit 1298074213425962833186116832591871), (nat_lit
  1329227995783708128829861652542258174),
  (nat_lit 1361129467683752646109424484319333711870), (nat_lit 1267649392484154329090620391424),
  (nat_lit 1236732294058512264116305920), (nat_lit 4832159195500454853215236), (nat_lit
  1181745669222510362624)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 17592472305663), (nat_lit 281475263037422), (nat_lit
  4503599913697022), (nat_lit 1099796844544), (nat_lit 68988964864), (nat_lit 0), (nat_lit
  286330880)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  841027308), (nat_lit 0)]⟩
/-! ### The class 22: 5 lines -/

/-- The exponents of the class 22. -/
noncomputable def A22 : List (List ℕ) := [(nat_lit 273), (nat_lit 529), (nat_lit 4113), (nat_lit
  4368), (nat_lit 4369), (nat_lit 4624),
  (nat_lit 8209), (nat_lit 8464), (nat_lit 65793), (nat_lit 65808), (nat_lit 66049), (nat_lit
  66064), (nat_lit 69633), (nat_lit 69648), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904),
  (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 131329), (nat_lit
  131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 22 with the total power of the variables off the face, packed. -/
def tE22 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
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
noncomputable def E22 : List (List ℕ) := (keysK tE22).map (digsK 6)
/-- The rows of the class 22, with the losses. -/
def U22 : List (List ℤ) := [[-2, -2, 0, 0, -1, 4], [-1, 0, 0, 0, 0, 1], [0, -1, 0, 0, 0, 1], [0,
  0, 1, 1, 0, -1, 1], [0, 1,
  0, 0, 1, -1, 1], [1, 1, 0, 1, 0, -1, 1], [1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 0, 0, -1, 1], [1, 1,
  1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, 4], [0, 0,
  0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 22. -/
def S22 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 0, 1], [[1, 0, 0, 0, 0, 1], [1, 0, 0,
  0, 3, 1], [1, 0, 0, 3, 0, 1], [1, 0, 3, 0,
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
theorem ok22 : FacetFamily.Ok 5 (A22.map fun a => (a, 1)) U22 ![12, 15, 23, 23, 23] 26 4 S22 :=
  by decide +kernel
/-- The facet family of the class 22. -/
noncomputable def F22 : FacetFamily 5 := FacetFamily.ofCheck (A22.map fun a => (a, 1)) U22 _ _ 4
  S22 ok22
/-- The packed raises of the exponents. -/
def As22 : List ℕ := [(nat_lit 1229482771824508928), (nat_lit 1233987544246390784), (nat_lit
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
def Es22 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1229482771824508928)), ((nat_lit 0), (nat_lit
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
def Et22 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 1224979172215029760)), ((nat_lit
  1048576), (nat_lit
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
def V22 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
def C22 : Cols := ⟨[(nat_lit 1427247692704663075733402637622427035002469374), (nat_lit
  1393796573611358621462650564973520724426750), (nat_lit
  1361128170878428970520517314222252621824), (nat_lit 1327931190458822434665503613387800576),
  (nat_lit 1461501637330901621397122008164577825761846624255), (nat_lit
  5188491428435029831745470955783172), (nat_lit 1268889750375080065623287398400)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  1152922677419180014), (nat_lit 72058766850326270), (nat_lit 4504772421881856), (nat_lit
  282643225645056), (nat_lit 18446745177532989439), (nat_lit 0), (nat_lit 1172812402688)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3444866879212),
  (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
