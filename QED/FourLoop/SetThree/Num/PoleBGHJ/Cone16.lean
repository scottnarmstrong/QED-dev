/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 42 to 43 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-! ### The class 42: 6 lines -/

/-- The exponents of the class 42. -/
noncomputable def A42 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
  (nat_lit 65809), (nat_lit 65824), (nat_lit
  66049), (nat_lit 66064), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649),
  (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 70144), (nat_lit
  1048833), (nat_lit 1048834), (nat_lit 1048848), (nat_lit 1048849), (nat_lit 1048864), (nat_lit
  1049089), (nat_lit 1049104), (nat_lit 1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit
  1052689), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit
  1053184), (nat_lit 1114113), (nat_lit 1114114), (nat_lit 1114128), (nat_lit 1114129), (nat_lit
  1114144), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit
  1118224), (nat_lit 1118464), (nat_lit 2097409), (nat_lit 2097424), (nat_lit 2101249), (nat_lit
  2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2166784)].map (digsK
  6)
/-- The exponents of the class 42 with the total power of the variables off the face, packed. -/
def tE42 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65809)
  (nat_lit 0) .leaf)) (nat_lit 65824) (nat_lit 0) (.node (.node .leaf (nat_lit 66049) (nat_lit 0)
  .leaf) (nat_lit 66064) (nat_lit 0) (.node .leaf (nat_lit 69633) (nat_lit 0) .leaf))) (nat_lit
  69634) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit 69649)
  (nat_lit 0) (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf)) (nat_lit 69888) (nat_lit 0) (.node
  (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) (.node .leaf
  (nat_lit 70144) (nat_lit 0) .leaf)))) (nat_lit 1048833) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 1048834) (nat_lit 0) .leaf) (nat_lit 1048848) (nat_lit 0) (.node .leaf (nat_lit
  1048849) (nat_lit 0) .leaf)) (nat_lit 1048864) (nat_lit 0) (.node (.node .leaf (nat_lit 1049089)
  (nat_lit 0) .leaf) (nat_lit 1049104) (nat_lit 0) (.node .leaf (nat_lit 1052673) (nat_lit 0)
  .leaf))) (nat_lit 1052674) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052688) (nat_lit 0)
  .leaf) (nat_lit 1052689) (nat_lit 0) (.node .leaf (nat_lit 1052704) (nat_lit 0) .leaf)) (nat_lit
  1052928) (nat_lit 0) (.node (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit 1052944)
  (nat_lit 0) (.node .leaf (nat_lit 1053184) (nat_lit 0) .leaf))))) (nat_lit 1114113) (nat_lit 0)
  (.node (.node (.node (.node (.node .leaf (nat_lit 1114114) (nat_lit 0) .leaf) (nat_lit 1114128)
  (nat_lit 0) (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf)) (nat_lit 1114144) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit 1114384) (nat_lit 0) (.node
  .leaf (nat_lit 1118208) (nat_lit 0) .leaf))) (nat_lit 1118209) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) (.node .leaf (nat_lit
  2097409) (nat_lit 0) .leaf)) (nat_lit 2097424) (nat_lit 0) (.node (.node .leaf (nat_lit 2101249)
  (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0) (.node .leaf (nat_lit 2101504) (nat_lit 0)
  .leaf)))) (nat_lit 2162689) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2162704)
  (nat_lit 0) .leaf) (nat_lit 2166784) (nat_lit 0) (.node .leaf (nat_lit 16777473) (nat_lit 0)
  .leaf)) (nat_lit 16777474) (nat_lit 0) (.node (.node .leaf (nat_lit 16777488) (nat_lit 0) .leaf)
  (nat_lit 16777489) (nat_lit 0) (.node .leaf (nat_lit 16777504) (nat_lit 0) .leaf))) (nat_lit
  16777729) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16777744) (nat_lit 0) .leaf) (nat_lit
  16781313) (nat_lit 0) (.node .leaf (nat_lit 16781314) (nat_lit 0) .leaf)) (nat_lit 16781328)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16781329) (nat_lit 0) .leaf) (nat_lit 16781344)
  (nat_lit 0) (.node .leaf (nat_lit 16781568) (nat_lit 0) .leaf)))))) (nat_lit 16781569) (nat_lit
  0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16781584) (nat_lit 0) .leaf)
  (nat_lit 16781824) (nat_lit 0) (.node .leaf (nat_lit 16842753) (nat_lit 0) .leaf)) (nat_lit
  16842754) (nat_lit 0) (.node (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf) (nat_lit
  16842769) (nat_lit 0) (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf))) (nat_lit 16843008)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf) (nat_lit 16843024)
  (nat_lit 0) (.node .leaf (nat_lit 16843264) (nat_lit 0) .leaf)) (nat_lit 16846848) (nat_lit 0)
  (.node (.node .leaf (nat_lit 16846849) (nat_lit 0) .leaf) (nat_lit 17825793) (nat_lit 0) (.node
  .leaf (nat_lit 17825794) (nat_lit 0) .leaf)))) (nat_lit 17825808) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 17825809) (nat_lit 0) .leaf) (nat_lit 17825824) (nat_lit 0) (.node
  .leaf (nat_lit 17826048) (nat_lit 0) .leaf)) (nat_lit 17826049) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17826064) (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit 0) (.node .leaf (nat_lit
  17829888) (nat_lit 0) .leaf))) (nat_lit 17829889) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit 17830144) (nat_lit 0) (.node .leaf (nat_lit
  17891328) (nat_lit 0) .leaf)) (nat_lit 17891329) (nat_lit 0) (.node (.node .leaf (nat_lit
  17891344) (nat_lit 0) .leaf) (nat_lit 17891584) (nat_lit 0) (.node .leaf (nat_lit 18874369)
  (nat_lit 0) .leaf))))) (nat_lit 18874384) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 18874624) (nat_lit 0) .leaf) (nat_lit 18878464) (nat_lit 0) (.node .leaf (nat_lit
  18939904) (nat_lit 0) .leaf)) (nat_lit 33554433) (nat_lit 0) (.node (.node .leaf (nat_lit
  33554434) (nat_lit 0) .leaf) (nat_lit 33554448) (nat_lit 0) (.node .leaf (nat_lit 33554449)
  (nat_lit 0) .leaf))) (nat_lit 33554464) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  33554688) (nat_lit 0) .leaf) (nat_lit 33554689) (nat_lit 0) (.node .leaf (nat_lit 33554704)
  (nat_lit 0) .leaf)) (nat_lit 33554944) (nat_lit 0) (.node (.node .leaf (nat_lit 33558528)
  (nat_lit 0) .leaf) (nat_lit 33558529) (nat_lit 0) (.node .leaf (nat_lit 33619968) (nat_lit 0)
  .leaf)))) (nat_lit 33619969) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 33619984)
  (nat_lit 0) .leaf) (nat_lit 33620224) (nat_lit 0) (.node .leaf (nat_lit 34603008) (nat_lit 0)
  .leaf)) (nat_lit 34603009) (nat_lit 0) (.node (.node .leaf (nat_lit 34603024) (nat_lit 0) .leaf)
  (nat_lit 34603264) (nat_lit 0) (.node .leaf (nat_lit 34668544) (nat_lit 0) .leaf))) (nat_lit
  35651584) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331648) (nat_lit 0) .leaf) (nat_lit
  50331649) (nat_lit 0) (.node .leaf (nat_lit 50331664) (nat_lit 0) .leaf)) (nat_lit 50331904)
  (nat_lit 0) (.node (.node .leaf (nat_lit 50397184) (nat_lit 0) .leaf) (nat_lit 51380224)
  (nat_lit 0) (.node .leaf (nat_lit 67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E42 : List (List ℕ) := (keysK tE42).map (digsK 7)
/-- The rows of the class 42, with the losses. -/
def U42 : List (List ℤ) := [[0, 0, 0, -1, 0, 0, 1], [0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 1, 1, -1,
  1], [0, 0, 1, 1, 1, 0,
  -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1,
  1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 42. -/
def S42 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, -1, 0, 0, 1], [[0, 0, 0, 1, 0, 0, 1], [0,
  0, 0, 1, 0, 3, 1], [0, 0, 0, 1, 3, 0, 1],
  [0, 0, 3, 1, 0, 0, 1], [0, 3, 0, 1, 0, 0, 1], [3, 0, 0, 1, 0, 0, 1]]), ([0, 0, 1, 1, 1, 0, -1,
  1], [[0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 3, 1], [0, 0, 1, 0, 0, 0, 1], [0, 0, 1, 0, 0, 3, 1],
  [0, 3, 0, 0, 1, 0, 1], [0, 3, 1, 0, 0, 0, 1], [3, 0, 0, 0, 1, 0, 1], [3, 0, 1, 0, 0, 0, 1]]),
  ([0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 1, 1, 2, 1], [0, 0, 2, 1, 1, 0, 1],
  [0, 0, 3, 0, 1, 0, 1], [0, 2, 0, 1, 1, 0, 1], [2, 0, 0, 1, 1, 0, 1]]), ([0, 0, 0, 0, 1, 1, -1,
  1], [[0, 0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 0, 1, 1], [0, 0, 2, 1, 0, 1, 1], [0, 0, 3, 0, 0, 1, 1],
  [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 0, 0, 1, 1], [2, 0, 0, 1, 0, 1, 1], [2, 0, 1, 0, 0, 1, 1]]),
  ([0, 0, 1, 1, 1, 1, -2, 1], [[0, 0, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1], [0, 2, 0, 0, 1, 1,
  1], [0, 2, 1, 0, 1, 0, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 1, 0, 1, 0, 1]]), ([1, 1, 0, 1, 0, 0,
  -1, 1], [[0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 0, 2,
  1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 2, 0, 0, 1, 1], [0, 1, 2, 0, 1, 0, 1], [1, 0, 0, 0, 1, 1, 1],
  [1, 0, 0, 0, 1, 2, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 2, 1], [1, 0, 1, 0, 1, 0, 1], [1,
  0, 2, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 1, 1, 0, 1, 1],
  [0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [1, 0, 0, 1, 0, 1, 1], [1,
  0, 0, 1, 0, 2, 1]]), ([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 1, 0, 1],
  [0, 1, 0, 1, 1, 0, 1], [1, 0, 0, 1, 1, 0, 1]])]
theorem ok42 : FacetFamily.Ok 6 (A42.map fun a => (a, 1)) U42 ![29, 29, 34, 26, 30, 43] 51 4 S42 :=
  by decide +kernel
/-- The facet family of the class 42. -/
noncomputable def F42 : FacetFamily 6 := FacetFamily.ofCheck (A42.map fun a => (a, 1)) U42 _ _ 4
  S42 ok42
/-- The packed raises of the exponents. -/
def As42 : List ℕ := [(nat_lit 4521260549672961), (nat_lit 9024860463304705), (nat_lit
  299135899013121), (nat_lit
  4802735812644865), (nat_lit 580611161985025), (nat_lit 4538853020999681), (nat_lit
  316728370339841), (nat_lit 4504767876304896), (nat_lit 9008367789936640), (nat_lit
  282643225645056), (nat_lit 4786243139276800), (nat_lit 564118488616960), (nat_lit
  18760433999872), (nat_lit 4522360347631616), (nat_lit 300235696971776), (nat_lit
  36352905326592), (nat_lit 76578785851342865), (nat_lit 81082385764974609), (nat_lit
  72356661200683025), (nat_lit 76860261114314769), (nat_lit 72638136463654929), (nat_lit
  76596378322669585), (nat_lit 72374253672009745), (nat_lit 76562293177974800), (nat_lit
  81065893091606544), (nat_lit 72340168527314960), (nat_lit 76843768440946704), (nat_lit
  72621643790286864), (nat_lit 72076285735669776), (nat_lit 76579885649301520), (nat_lit
  72357760998641680), (nat_lit 72093878206996496), (nat_lit 76561262384775425), (nat_lit
  81064862298407169), (nat_lit 72339137734115585), (nat_lit 76842737647747329), (nat_lit
  72620612997087489), (nat_lit 76578854856102145), (nat_lit 72356730205442305), (nat_lit
  72058762269102336), (nat_lit 76562362182734080), (nat_lit 72340237532074240), (nat_lit
  72076354740429056), (nat_lit 148636380157772049), (nat_lit 144414255507112209), (nat_lit
  148619887484403984), (nat_lit 144397762833744144), (nat_lit 144133880042098960), (nat_lit
  148618856691204609), (nat_lit 144396732040544769), (nat_lit 144116356575531520)]
/-- The packed raises of all exponents. -/
def Es42 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 4521260549672961)), ((nat_lit 0), (nat_lit
  9024860463304705)), ((nat_lit
  0), (nat_lit 299135899013121)), ((nat_lit 0), (nat_lit 4802735812644865)), ((nat_lit 0),
  (nat_lit 580611161985025)), ((nat_lit 0), (nat_lit 4538853020999681)), ((nat_lit 0), (nat_lit
  316728370339841)), ((nat_lit 0), (nat_lit 4504767876304896)), ((nat_lit 0), (nat_lit
  9008367789936640)), ((nat_lit 0), (nat_lit 282643225645056)), ((nat_lit 0), (nat_lit
  4786243139276800)), ((nat_lit 0), (nat_lit 564118488616960)), ((nat_lit 0), (nat_lit
  18760433999872)), ((nat_lit 0), (nat_lit 4522360347631616)), ((nat_lit 0), (nat_lit
  300235696971776)), ((nat_lit 0), (nat_lit 36352905326592)), ((nat_lit 0), (nat_lit
  76578785851342865)), ((nat_lit 0), (nat_lit 81082385764974609)), ((nat_lit 0), (nat_lit
  72356661200683025)), ((nat_lit 0), (nat_lit 76860261114314769)), ((nat_lit 0), (nat_lit
  72638136463654929)), ((nat_lit 0), (nat_lit 76596378322669585)), ((nat_lit 0), (nat_lit
  72374253672009745)), ((nat_lit 0), (nat_lit 76562293177974800)), ((nat_lit 0), (nat_lit
  81065893091606544)), ((nat_lit 0), (nat_lit 72340168527314960)), ((nat_lit 0), (nat_lit
  76843768440946704)), ((nat_lit 0), (nat_lit 72621643790286864)), ((nat_lit 0), (nat_lit
  72076285735669776)), ((nat_lit 0), (nat_lit 76579885649301520)), ((nat_lit 0), (nat_lit
  72357760998641680)), ((nat_lit 0), (nat_lit 72093878206996496)), ((nat_lit 0), (nat_lit
  76561262384775425)), ((nat_lit 0), (nat_lit 81064862298407169)), ((nat_lit 0), (nat_lit
  72339137734115585)), ((nat_lit 0), (nat_lit 76842737647747329)), ((nat_lit 0), (nat_lit
  72620612997087489)), ((nat_lit 0), (nat_lit 76578854856102145)), ((nat_lit 0), (nat_lit
  72356730205442305)), ((nat_lit 0), (nat_lit 72058762269102336)), ((nat_lit 0), (nat_lit
  76562362182734080)), ((nat_lit 0), (nat_lit 72340237532074240)), ((nat_lit 0), (nat_lit
  72076354740429056)), ((nat_lit 0), (nat_lit 148636380157772049)), ((nat_lit 0), (nat_lit
  144414255507112209)), ((nat_lit 0), (nat_lit 148619887484403984)), ((nat_lit 0), (nat_lit
  144397762833744144)), ((nat_lit 0), (nat_lit 144133880042098960)), ((nat_lit 0), (nat_lit
  148618856691204609)), ((nat_lit 0), (nat_lit 144396732040544769)), ((nat_lit 0), (nat_lit
  144116356575531520)), ((nat_lit 16777216), (nat_lit 4521191831244817)), ((nat_lit 16777216),
  (nat_lit 9024791744876561)), ((nat_lit 16777216), (nat_lit 299067180584977)), ((nat_lit
  16777216), (nat_lit 4802667094216721)), ((nat_lit 16777216), (nat_lit 580542443556881)),
  ((nat_lit 16777216), (nat_lit 4538784302571537)), ((nat_lit 16777216), (nat_lit
  316659651911697)), ((nat_lit 16777216), (nat_lit 4504699157876752)), ((nat_lit 16777216),
  (nat_lit 9008299071508496)), ((nat_lit 16777216), (nat_lit 282574507216912)), ((nat_lit
  16777216), (nat_lit 4786174420848656)), ((nat_lit 16777216), (nat_lit 564049770188816)),
  ((nat_lit 16777216), (nat_lit 18691715571728)), ((nat_lit 16777216), (nat_lit
  4522291629203472)), ((nat_lit 16777216), (nat_lit 300166978543632)), ((nat_lit 16777216),
  (nat_lit 36284186898448)), ((nat_lit 16777216), (nat_lit 4503668364677377)), ((nat_lit
  16777216), (nat_lit 9007268278309121)), ((nat_lit 16777216), (nat_lit 281543714017537)),
  ((nat_lit 16777216), (nat_lit 4785143627649281)), ((nat_lit 16777216), (nat_lit
  563018976989441)), ((nat_lit 16777216), (nat_lit 17660922372353)), ((nat_lit 16777216), (nat_lit
  4521260836004097)), ((nat_lit 16777216), (nat_lit 299136185344257)), ((nat_lit 16777216),
  (nat_lit 35253393699073)), ((nat_lit 16777216), (nat_lit 1168249004288)), ((nat_lit 16777216),
  (nat_lit 4504768162636032)), ((nat_lit 16777216), (nat_lit 76561193666347281)), ((nat_lit
  16777216), (nat_lit 81064793579979025)), ((nat_lit 16777216), (nat_lit 72339069015687441)),
  ((nat_lit 16777216), (nat_lit 76842668929319185)), ((nat_lit 16777216), (nat_lit
  72620544278659345)), ((nat_lit 16777216), (nat_lit 72075186224042257)), ((nat_lit 16777216),
  (nat_lit 76578786137674001)), ((nat_lit 16777216), (nat_lit 72356661487014161)), ((nat_lit
  16777216), (nat_lit 72092778695368977)), ((nat_lit 16777216), (nat_lit 72058693550674192)),
  ((nat_lit 16777216), (nat_lit 76562293464305936)), ((nat_lit 16777216), (nat_lit
  72340168813646096)), ((nat_lit 16777216), (nat_lit 72076286022000912)), ((nat_lit 16777216),
  (nat_lit 72057662757474817)), ((nat_lit 16777216), (nat_lit 76561262671106561)), ((nat_lit
  16777216), (nat_lit 72339138020446721)), ((nat_lit 16777216), (nat_lit 72075255228801537)),
  ((nat_lit 16777216), (nat_lit 148618787972776465)), ((nat_lit 16777216), (nat_lit
  144396663322116625)), ((nat_lit 16777216), (nat_lit 144132780530471441)), ((nat_lit 16777216),
  (nat_lit 144116287857103376)), ((nat_lit 16777216), (nat_lit 144115257063904001)), ((nat_lit
  33554432), (nat_lit 4503599646249233)), ((nat_lit 33554432), (nat_lit 9007199559880977)),
  ((nat_lit 33554432), (nat_lit 281474995589393)), ((nat_lit 33554432), (nat_lit
  4785074909221137)), ((nat_lit 33554432), (nat_lit 562950258561297)), ((nat_lit 33554432),
  (nat_lit 17592203944209)), ((nat_lit 33554432), (nat_lit 4521192117575953)), ((nat_lit
  33554432), (nat_lit 299067466916113)), ((nat_lit 33554432), (nat_lit 35184675270929)), ((nat_lit
  33554432), (nat_lit 1099530576144)), ((nat_lit 33554432), (nat_lit 4504699444207888)), ((nat_lit
  33554432), (nat_lit 68737376769)), ((nat_lit 33554432), (nat_lit 4503668651008513)), ((nat_lit
  33554432), (nat_lit 281544000348673)), ((nat_lit 33554432), (nat_lit 17661208703489)), ((nat_lit
  33554432), (nat_lit 72057594039046673)), ((nat_lit 33554432), (nat_lit 76561193952678417)),
  ((nat_lit 33554432), (nat_lit 72339069302018577)), ((nat_lit 33554432), (nat_lit
  72075186510373393)), ((nat_lit 33554432), (nat_lit 72057663043805953)), ((nat_lit 33554432),
  (nat_lit 144115188345475857)), ((nat_lit 50331648), (nat_lit 18948625)), ((nat_lit 50331648),
  (nat_lit 4503599932580369)), ((nat_lit 50331648), (nat_lit 281475281920529)), ((nat_lit
  50331648), (nat_lit 17592490275345)), ((nat_lit 50331648), (nat_lit 69023707905)), ((nat_lit
  50331648), (nat_lit 72057594325377809)), ((nat_lit 67108864), (nat_lit 305279761))]
/-- The packed raises of the exponents of numerators. -/
def Et42 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 4521191831244817)), ((nat_lit 16777216),
  (nat_lit
  9024791744876561)), ((nat_lit 16777216), (nat_lit 299067180584977)), ((nat_lit 16777216),
  (nat_lit 4802667094216721)), ((nat_lit 16777216), (nat_lit 580542443556881)), ((nat_lit
  16777216), (nat_lit 4538784302571537)), ((nat_lit 16777216), (nat_lit 316659651911697)),
  ((nat_lit 16777216), (nat_lit 4504699157876752)), ((nat_lit 16777216), (nat_lit
  9008299071508496)), ((nat_lit 16777216), (nat_lit 282574507216912)), ((nat_lit 16777216),
  (nat_lit 4786174420848656)), ((nat_lit 16777216), (nat_lit 564049770188816)), ((nat_lit
  16777216), (nat_lit 18691715571728)), ((nat_lit 16777216), (nat_lit 4522291629203472)),
  ((nat_lit 16777216), (nat_lit 300166978543632)), ((nat_lit 16777216), (nat_lit 36284186898448)),
  ((nat_lit 16777216), (nat_lit 4503668364677377)), ((nat_lit 16777216), (nat_lit
  9007268278309121)), ((nat_lit 16777216), (nat_lit 281543714017537)), ((nat_lit 16777216),
  (nat_lit 4785143627649281)), ((nat_lit 16777216), (nat_lit 563018976989441)), ((nat_lit
  16777216), (nat_lit 17660922372353)), ((nat_lit 16777216), (nat_lit 4521260836004097)),
  ((nat_lit 16777216), (nat_lit 299136185344257)), ((nat_lit 16777216), (nat_lit 35253393699073)),
  ((nat_lit 16777216), (nat_lit 1168249004288)), ((nat_lit 16777216), (nat_lit 4504768162636032)),
  ((nat_lit 16777216), (nat_lit 76561193666347281)), ((nat_lit 16777216), (nat_lit
  81064793579979025)), ((nat_lit 16777216), (nat_lit 72339069015687441)), ((nat_lit 16777216),
  (nat_lit 76842668929319185)), ((nat_lit 16777216), (nat_lit 72620544278659345)), ((nat_lit
  16777216), (nat_lit 72075186224042257)), ((nat_lit 16777216), (nat_lit 76578786137674001)),
  ((nat_lit 16777216), (nat_lit 72356661487014161)), ((nat_lit 16777216), (nat_lit
  72092778695368977)), ((nat_lit 16777216), (nat_lit 72058693550674192)), ((nat_lit 16777216),
  (nat_lit 76562293464305936)), ((nat_lit 16777216), (nat_lit 72340168813646096)), ((nat_lit
  16777216), (nat_lit 72076286022000912)), ((nat_lit 16777216), (nat_lit 72057662757474817)),
  ((nat_lit 16777216), (nat_lit 76561262671106561)), ((nat_lit 16777216), (nat_lit
  72339138020446721)), ((nat_lit 16777216), (nat_lit 72075255228801537)), ((nat_lit 16777216),
  (nat_lit 148618787972776465)), ((nat_lit 16777216), (nat_lit 144396663322116625)), ((nat_lit
  16777216), (nat_lit 144132780530471441)), ((nat_lit 16777216), (nat_lit 144116287857103376)),
  ((nat_lit 16777216), (nat_lit 144115257063904001)), ((nat_lit 33554432), (nat_lit
  4503599646249233)), ((nat_lit 33554432), (nat_lit 9007199559880977)), ((nat_lit 33554432),
  (nat_lit 281474995589393)), ((nat_lit 33554432), (nat_lit 4785074909221137)), ((nat_lit
  33554432), (nat_lit 562950258561297)), ((nat_lit 33554432), (nat_lit 17592203944209)), ((nat_lit
  33554432), (nat_lit 4521192117575953)), ((nat_lit 33554432), (nat_lit 299067466916113)),
  ((nat_lit 33554432), (nat_lit 35184675270929)), ((nat_lit 33554432), (nat_lit 1099530576144)),
  ((nat_lit 33554432), (nat_lit 4504699444207888)), ((nat_lit 33554432), (nat_lit 68737376769)),
  ((nat_lit 33554432), (nat_lit 4503668651008513)), ((nat_lit 33554432), (nat_lit
  281544000348673)), ((nat_lit 33554432), (nat_lit 17661208703489)), ((nat_lit 33554432), (nat_lit
  72057594039046673)), ((nat_lit 33554432), (nat_lit 76561193952678417)), ((nat_lit 33554432),
  (nat_lit 72339069302018577)), ((nat_lit 33554432), (nat_lit 72075186510373393)), ((nat_lit
  33554432), (nat_lit 72057663043805953)), ((nat_lit 33554432), (nat_lit 144115188345475857)),
  ((nat_lit 50331648), (nat_lit 18948625)), ((nat_lit 50331648), (nat_lit 4503599932580369)),
  ((nat_lit 50331648), (nat_lit 281475281920529)), ((nat_lit 50331648), (nat_lit 17592490275345)),
  ((nat_lit 50331648), (nat_lit 69023707905)), ((nat_lit 50331648), (nat_lit 72057594325377809)),
  ((nat_lit 67108864), (nat_lit 305279761))]
/-- The rows as pairs of natural numbers. -/
def V42 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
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
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)],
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
def C42 : Cols := ⟨[(nat_lit 1361129467683752646109424483219823132672), (nat_lit
  1329227995783708128829860553030631424), (nat_lit 1298074213425962832061317511118848), (nat_lit
  1267649392484155456090038861823), (nat_lit 1236732295210308968328985600), (nat_lit
  1393796574908163945138237164047710343397376), (nat_lit 4832159196625255246332929), (nat_lit
  1181745669222511411200)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 4503599913631744), (nat_lit 281475262971904),
  (nat_lit 17592471326720), (nat_lit 1099797958655), (nat_lit 69004759280), (nat_lit
  72057594306429184), (nat_lit 0), (nat_lit 286331136)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 840044783), (nat_lit 0)]⟩
/-! ### The class 43: 6 lines -/

/-- The exponents of the class 43. -/
noncomputable def A43 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4368), (nat_lit 4384), (nat_lit
  4609), (nat_lit 4624), (nat_lit 8449),
  (nat_lit 8464), (nat_lit 65793), (nat_lit 65808), (nat_lit 65824), (nat_lit 66049), (nat_lit
  66064), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 70144), (nat_lit 73984),
  (nat_lit 131329), (nat_lit 131344), (nat_lit 135424), (nat_lit 1052673), (nat_lit 1052688),
  (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit 1053184),
  (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128),
  (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1114624),
  (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304),
  (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2101249),
  (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944),
  (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 43 with the total power of the variables off the face, packed. -/
def tE43 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 4353) (nat_lit 0) .leaf)
  (nat_lit 4368) (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit 0) (.node .leaf (nat_lit 4609)
  (nat_lit 0) .leaf)) (nat_lit 4624) (nat_lit 0) (.node (.node .leaf (nat_lit 8449) (nat_lit 0)
  .leaf) (nat_lit 8464) (nat_lit 0) (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf))) (nat_lit
  65808) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 66049)
  (nat_lit 0) (.node .leaf (nat_lit 66064) (nat_lit 0) .leaf)) (nat_lit 69888) (nat_lit 0) (.node
  (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) (.node .leaf
  (nat_lit 70144) (nat_lit 0) .leaf)))) (nat_lit 73984) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) (.node .leaf (nat_lit
  135424) (nat_lit 0) .leaf)) (nat_lit 1052673) (nat_lit 0) (.node (.node .leaf (nat_lit 1052688)
  (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) (.node .leaf (nat_lit 1052928) (nat_lit 0)
  .leaf))) (nat_lit 1052929) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052944) (nat_lit 0)
  .leaf) (nat_lit 1053184) (nat_lit 0) (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf)) (nat_lit
  1056784) (nat_lit 0) (.node (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf) (nat_lit 1114113)
  (nat_lit 0) (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf))))) (nat_lit 1114144) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit
  1114369) (nat_lit 0) .leaf) (nat_lit 1114384) (nat_lit 0) (.node .leaf (nat_lit 1114624)
  (nat_lit 0) .leaf)) (nat_lit 1118208) (nat_lit 0) (.node (.node .leaf (nat_lit 1118209) (nat_lit
  0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node .leaf (nat_lit 1118464) (nat_lit 0) .leaf)))
  (nat_lit 1122304) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf)
  (nat_lit 1179664) (nat_lit 0) (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf)) (nat_lit
  1183744) (nat_lit 0) (.node (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264)
  (nat_lit 0) (.node .leaf (nat_lit 2101504) (nat_lit 0) .leaf)))) (nat_lit 2162689) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit 2162944)
  (nat_lit 0) (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf)) (nat_lit 16777473) (nat_lit 0)
  (.node (.node .leaf (nat_lit 16777488) (nat_lit 0) .leaf) (nat_lit 16777504) (nat_lit 0) (.node
  .leaf (nat_lit 16777729) (nat_lit 0) .leaf))) (nat_lit 16777744) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 16781313) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) (.node .leaf
  (nat_lit 16781344) (nat_lit 0) .leaf)) (nat_lit 16781568) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16781569) (nat_lit 0) .leaf) (nat_lit 16781584) (nat_lit 0) (.node .leaf (nat_lit
  16781824) (nat_lit 0) .leaf)))))) (nat_lit 16785409) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16785424) (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0)
  .leaf) (nat_lit 16842753) (nat_lit 0) (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf))
  (nat_lit 16842784) (nat_lit 0) (.node (.node .leaf (nat_lit 16843008) (nat_lit 0) .leaf)
  (nat_lit 16843009) (nat_lit 0) (.node .leaf (nat_lit 16843024) (nat_lit 0) .leaf))) (nat_lit
  16843264) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit
  16846849) (nat_lit 0) (.node .leaf (nat_lit 16846864) (nat_lit 0) .leaf)) (nat_lit 16847104)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16850944) (nat_lit 0) .leaf) (nat_lit 16908289)
  (nat_lit 0) (.node .leaf (nat_lit 16908304) (nat_lit 0) .leaf)))) (nat_lit 16908544) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 16912384) (nat_lit 0) .leaf) (nat_lit 17825793)
  (nat_lit 0) (.node .leaf (nat_lit 17825808) (nat_lit 0) .leaf)) (nat_lit 17825824) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0) (.node
  .leaf (nat_lit 17826064) (nat_lit 0) .leaf))) (nat_lit 17826304) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829889) (nat_lit 0) (.node .leaf
  (nat_lit 17829904) (nat_lit 0) .leaf)) (nat_lit 17830144) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17833984) (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) (.node .leaf (nat_lit
  17891329) (nat_lit 0) .leaf))))) (nat_lit 17891344) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 17891584) (nat_lit 0) .leaf) (nat_lit 17895424) (nat_lit 0) (.node .leaf
  (nat_lit 17956864) (nat_lit 0) .leaf)) (nat_lit 18874369) (nat_lit 0) (.node (.node .leaf
  (nat_lit 18874384) (nat_lit 0) .leaf) (nat_lit 18874624) (nat_lit 0) (.node .leaf (nat_lit
  18878464) (nat_lit 0) .leaf))) (nat_lit 18939904) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33554433) (nat_lit 0) .leaf) (nat_lit 33554448) (nat_lit 0) (.node .leaf (nat_lit
  33554464) (nat_lit 0) .leaf)) (nat_lit 33554688) (nat_lit 0) (.node (.node .leaf (nat_lit
  33554689) (nat_lit 0) .leaf) (nat_lit 33554704) (nat_lit 0) (.node .leaf (nat_lit 33554944)
  (nat_lit 0) .leaf)))) (nat_lit 33558528) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  33558544) (nat_lit 0) .leaf) (nat_lit 33558784) (nat_lit 0) (.node .leaf (nat_lit 33562624)
  (nat_lit 0) .leaf)) (nat_lit 33619968) (nat_lit 0) (.node (.node .leaf (nat_lit 33619984)
  (nat_lit 0) .leaf) (nat_lit 33620224) (nat_lit 0) (.node .leaf (nat_lit 33624064) (nat_lit 0)
  .leaf))) (nat_lit 33685504) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 34603008) (nat_lit
  0) .leaf) (nat_lit 34603024) (nat_lit 0) (.node .leaf (nat_lit 34603264) (nat_lit 0) .leaf))
  (nat_lit 34668544) (nat_lit 0) (.node (.node .leaf (nat_lit 35651584) (nat_lit 0) .leaf)
  (nat_lit 50331648) (nat_lit 0) (.node .leaf (nat_lit 50331904) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E43 : List (List ℕ) := (keysK tE43).map (digsK 7)
/-- The rows of the class 43, with the losses. -/
def U43 : List (List ℤ) := [[-2, -1, 0, 0, 0, 0, 2], [0, 0, 0, 1, 1, 0, -1, 1], [0, 0, 1, 0, 0, 1,
  -1, 1], [1, 1, 0, 0, 1,
  1, -1, 1], [1, 1, 0, 1, 0, 1, -1, 1], [1, 1, 0, 1, 1, 1, -2, 1], [1, 1, 1, 0, 1, 0, -1, 1], [1,
  1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0,
  -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0,
  0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0,
  0, 0, 0]]
/-- The completeness of the rows of the class 43. -/
def S43 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 3, 1],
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
  2, 0, 1, 1]]), ([-2, -1, 0, 0, 0, 0, 2], [[0, 2, 0, 0, 0, 1, 1], [0, 2, 0, 0, 0, 2, 1], [0, 2,
  0, 0, 1, 0, 1], [0, 2, 0, 0, 2, 0, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 0, 2, 1, 0, 1], [1, 0, 1,
  0, 0, 1, 1], [1, 0, 2, 0, 0, 1, 1]]), ([1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 1, 2, 1, 1], [0, 0,
  1, 1, 2, 0, 1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 2, 1, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 1,
  0, 2, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 2, 1, 1], [1, 0, 0, 1, 2, 0, 1], [1, 0, 1, 0,
  2, 0, 1]]), ([0, 0, 1, 0, 0, 1, -1, 1], [[0, 2, 0, 0, 1, 1, 1], [0, 2, 0, 1, 0, 1, 1], [0, 2, 1,
  0, 1, 0, 1], [0, 2, 1, 1, 0, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 1, 0, 1, 2, 1], [0, 0,
  1, 1, 0, 2, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 1, 0, 2, 1], [0, 1, 1, 0, 0, 1, 1], [1, 0, 0,
  0, 1, 2, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 1, 0, 0, 2, 1]]), ([0, 0, 0, 1, 1, 0, -1, 1], [])]
theorem ok43 : FacetFamily.Ok 6 (A43.map fun a => (a, 1)) U43 ![16, 24, 40, 40, 40, 40] 53 4 S43 :=
  by decide +kernel
/-- The facet family of the class 43. -/
noncomputable def F43 : FacetFamily 6 := FacetFamily.ofCheck (A43.map fun a => (a, 1)) U43 _ _ 4
  S43 ok43
/-- The packed raises of the exponents. -/
def As43 : List ℕ := [(nat_lit 4741966149624799494144), (nat_lit 314747571934507106305), (nat_lit
  609895495878858379264), (nat_lit 4760412912463506374912), (nat_lit 333194334773213987073),
  (nat_lit 4743119089894119571472), (nat_lit 315900512203827183633), (nat_lit
  4740885285641501282304), (nat_lit 313666707951208894465), (nat_lit 608814631895560167424),
  (nat_lit 4759332048480208163072), (nat_lit 332113470789915775233), (nat_lit
  19671724276177698834), (nat_lit 4742038225910821359632), (nat_lit 314819648220528971793),
  (nat_lit 38118487114884579602), (nat_lit 20824664545497776162), (nat_lit
  4740957361927523147792), (nat_lit 313738784237230759953), (nat_lit 19743800562199564322),
  (nat_lit 4723523908046895058944), (nat_lit 296305330356602671105), (nat_lit
  591453254300953944064), (nat_lit 19604169250958278914), (nat_lit 4741970670885601939712),
  (nat_lit 314752093195309551873), (nat_lit 38050932089665159682), (nat_lit
  4724676848316215136272), (nat_lit 297458270625922748433), (nat_lit 20757109520278356242),
  (nat_lit 4722443044063596847104), (nat_lit 295224466373304459265), (nat_lit
  590372390317655732224), (nat_lit 18523305267660067074), (nat_lit 4740889806902303727872),
  (nat_lit 313671229212011340033), (nat_lit 36970068106366947842), (nat_lit 1229482698273263634),
  (nat_lit 4723595984332916924432), (nat_lit 296377406642624536593), (nat_lit
  19676245536980144402), (nat_lit 2382422967593340962), (nat_lit 4722515120349618712592), (nat_lit
  295296542659326324753), (nat_lit 18595381553681932562), (nat_lit 1301558984295129122), (nat_lit
  4723528429307697504512), (nat_lit 296309851617405116673), (nat_lit 19608690511760724482),
  (nat_lit 4722447565324399292672), (nat_lit 295228987634106904833), (nat_lit
  18527826528462512642), (nat_lit 1234003959075709202)]
/-- The packed raises of all exponents. -/
def Es43 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 4741966149624799494144)), ((nat_lit 0), (nat_lit
  314747571934507106305)), ((nat_lit 0), (nat_lit 609895495878858379264)), ((nat_lit 0), (nat_lit
  4760412912463506374912)), ((nat_lit 0), (nat_lit 333194334773213987073)), ((nat_lit 0), (nat_lit
  4743119089894119571472)), ((nat_lit 0), (nat_lit 315900512203827183633)), ((nat_lit 0), (nat_lit
  4740885285641501282304)), ((nat_lit 0), (nat_lit 313666707951208894465)), ((nat_lit 0), (nat_lit
  608814631895560167424)), ((nat_lit 0), (nat_lit 4759332048480208163072)), ((nat_lit 0), (nat_lit
  332113470789915775233)), ((nat_lit 0), (nat_lit 19671724276177698834)), ((nat_lit 0), (nat_lit
  4742038225910821359632)), ((nat_lit 0), (nat_lit 314819648220528971793)), ((nat_lit 0), (nat_lit
  38118487114884579602)), ((nat_lit 0), (nat_lit 20824664545497776162)), ((nat_lit 0), (nat_lit
  4740957361927523147792)), ((nat_lit 0), (nat_lit 313738784237230759953)), ((nat_lit 0), (nat_lit
  19743800562199564322)), ((nat_lit 0), (nat_lit 4723523908046895058944)), ((nat_lit 0), (nat_lit
  296305330356602671105)), ((nat_lit 0), (nat_lit 591453254300953944064)), ((nat_lit 0), (nat_lit
  19604169250958278914)), ((nat_lit 0), (nat_lit 4741970670885601939712)), ((nat_lit 0), (nat_lit
  314752093195309551873)), ((nat_lit 0), (nat_lit 38050932089665159682)), ((nat_lit 0), (nat_lit
  4724676848316215136272)), ((nat_lit 0), (nat_lit 297458270625922748433)), ((nat_lit 0), (nat_lit
  20757109520278356242)), ((nat_lit 0), (nat_lit 4722443044063596847104)), ((nat_lit 0), (nat_lit
  295224466373304459265)), ((nat_lit 0), (nat_lit 590372390317655732224)), ((nat_lit 0), (nat_lit
  18523305267660067074)), ((nat_lit 0), (nat_lit 4740889806902303727872)), ((nat_lit 0), (nat_lit
  313671229212011340033)), ((nat_lit 0), (nat_lit 36970068106366947842)), ((nat_lit 0), (nat_lit
  1229482698273263634)), ((nat_lit 0), (nat_lit 4723595984332916924432)), ((nat_lit 0), (nat_lit
  296377406642624536593)), ((nat_lit 0), (nat_lit 19676245536980144402)), ((nat_lit 0), (nat_lit
  2382422967593340962)), ((nat_lit 0), (nat_lit 4722515120349618712592)), ((nat_lit 0), (nat_lit
  295296542659326324753)), ((nat_lit 0), (nat_lit 18595381553681932562)), ((nat_lit 0), (nat_lit
  1301558984295129122)), ((nat_lit 0), (nat_lit 4723528429307697504512)), ((nat_lit 0), (nat_lit
  296309851617405116673)), ((nat_lit 0), (nat_lit 19608690511760724482)), ((nat_lit 0), (nat_lit
  4722447565324399292672)), ((nat_lit 0), (nat_lit 295228987634106904833)), ((nat_lit 0), (nat_lit
  18527826528462512642)), ((nat_lit 0), (nat_lit 1234003959075709202)), ((nat_lit 16777216),
  (nat_lit 4740813228120477864192)), ((nat_lit 16777216), (nat_lit 313594650430185476353)),
  ((nat_lit 16777216), (nat_lit 608742574374536749312)), ((nat_lit 16777216), (nat_lit
  4759259990959184744960)), ((nat_lit 16777216), (nat_lit 332041413268892357121)), ((nat_lit
  16777216), (nat_lit 4723519405551091060752)), ((nat_lit 16777216), (nat_lit
  296300827860798672913)), ((nat_lit 16777216), (nat_lit 591448751805149945872)), ((nat_lit
  16777216), (nat_lit 19599666755154280722)), ((nat_lit 16777216), (nat_lit
  4741966168389797941520)), ((nat_lit 16777216), (nat_lit 314747590699505553681)), ((nat_lit
  16777216), (nat_lit 38046429593861161490)), ((nat_lit 16777216), (nat_lit
  4724672345820411138080)), ((nat_lit 16777216), (nat_lit 297453768130118750241)), ((nat_lit
  16777216), (nat_lit 20752607024474358050)), ((nat_lit 16777216), (nat_lit
  4722438541567792848912)), ((nat_lit 16777216), (nat_lit 295219963877500461073)), ((nat_lit
  16777216), (nat_lit 590367887821851734032)), ((nat_lit 16777216), (nat_lit
  18518802771856068882)), ((nat_lit 16777216), (nat_lit 4740885304406499729680)), ((nat_lit
  16777216), (nat_lit 313666726716207341841)), ((nat_lit 16777216), (nat_lit
  36965565610562949650)), ((nat_lit 16777216), (nat_lit 1224980202469265442)), ((nat_lit
  16777216), (nat_lit 4723591481837112926240)), ((nat_lit 16777216), (nat_lit
  296372904146820538401)), ((nat_lit 16777216), (nat_lit 19671743041176146210)), ((nat_lit
  16777216), (nat_lit 2377920471789342770)), ((nat_lit 16777216), (nat_lit
  4722510617853814714400)), ((nat_lit 16777216), (nat_lit 295292040163522326561)), ((nat_lit
  16777216), (nat_lit 18590879057877934370)), ((nat_lit 16777216), (nat_lit 1297056488491130930)),
  ((nat_lit 16777216), (nat_lit 4722370986542573428992)), ((nat_lit 16777216), (nat_lit
  295152408852281041153)), ((nat_lit 16777216), (nat_lit 590300332796632314112)), ((nat_lit
  16777216), (nat_lit 18451247746636648962)), ((nat_lit 16777216), (nat_lit
  4740817749381280309760)), ((nat_lit 16777216), (nat_lit 313599171690987921921)), ((nat_lit
  16777216), (nat_lit 36898010585343529730)), ((nat_lit 16777216), (nat_lit 1157425177249845522)),
  ((nat_lit 16777216), (nat_lit 4723523926811893506320)), ((nat_lit 16777216), (nat_lit
  296305349121601118481)), ((nat_lit 16777216), (nat_lit 19604188015956726290)), ((nat_lit
  16777216), (nat_lit 2310365446569922850)), ((nat_lit 16777216), (nat_lit 76561193951633682)),
  ((nat_lit 16777216), (nat_lit 4722443062828595294480)), ((nat_lit 16777216), (nat_lit
  295224485138302906641)), ((nat_lit 16777216), (nat_lit 18523324032658514450)), ((nat_lit
  16777216), (nat_lit 1229501463271711010)), ((nat_lit 16777216), (nat_lit 148637479973499170)),
  ((nat_lit 16777216), (nat_lit 4722375507803375874560)), ((nat_lit 16777216), (nat_lit
  295156930113083486721)), ((nat_lit 16777216), (nat_lit 18455769007439094530)), ((nat_lit
  16777216), (nat_lit 1161946438052291090)), ((nat_lit 16777216), (nat_lit 81082454754079250)),
  ((nat_lit 33554432), (nat_lit 4722366484046769430800)), ((nat_lit 33554432), (nat_lit
  295147906356477042961)), ((nat_lit 33554432), (nat_lit 590295830300828315920)), ((nat_lit
  33554432), (nat_lit 18446745250832650770)), ((nat_lit 33554432), (nat_lit
  4740813246885476311568)), ((nat_lit 33554432), (nat_lit 313594669195183923729)), ((nat_lit
  33554432), (nat_lit 36893508089539531538)), ((nat_lit 33554432), (nat_lit 1152922681445847330)),
  ((nat_lit 33554432), (nat_lit 296300846625797120289)), ((nat_lit 33554432), (nat_lit
  19599685520152728098)), ((nat_lit 33554432), (nat_lit 2305862950765924658)), ((nat_lit
  33554432), (nat_lit 72058698147635490)), ((nat_lit 33554432), (nat_lit 295219982642498908449)),
  ((nat_lit 33554432), (nat_lit 18518821536854516258)), ((nat_lit 33554432), (nat_lit
  1224998967467712818)), ((nat_lit 33554432), (nat_lit 144134984169500978)), ((nat_lit 33554432),
  (nat_lit 4503672928215570)), ((nat_lit 33554432), (nat_lit 295152427617279488529)), ((nat_lit
  33554432), (nat_lit 18451266511635096338)), ((nat_lit 33554432), (nat_lit 76579958950081058)),
  ((nat_lit 33554432), (nat_lit 9024933730661138)), ((nat_lit 50331648), (nat_lit 1177124217378)),
  ((nat_lit 50331648), (nat_lit 18446764015831098146))]
/-- The packed raises of the exponents of numerators. -/
def Et43 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 4740813228120477864192)), ((nat_lit
  16777216), (nat_lit
  313594650430185476353)), ((nat_lit 16777216), (nat_lit 608742574374536749312)), ((nat_lit
  16777216), (nat_lit 4759259990959184744960)), ((nat_lit 16777216), (nat_lit
  332041413268892357121)), ((nat_lit 16777216), (nat_lit 4723519405551091060752)), ((nat_lit
  16777216), (nat_lit 296300827860798672913)), ((nat_lit 16777216), (nat_lit
  591448751805149945872)), ((nat_lit 16777216), (nat_lit 19599666755154280722)), ((nat_lit
  16777216), (nat_lit 4741966168389797941520)), ((nat_lit 16777216), (nat_lit
  314747590699505553681)), ((nat_lit 16777216), (nat_lit 38046429593861161490)), ((nat_lit
  16777216), (nat_lit 4724672345820411138080)), ((nat_lit 16777216), (nat_lit
  297453768130118750241)), ((nat_lit 16777216), (nat_lit 20752607024474358050)), ((nat_lit
  16777216), (nat_lit 4722438541567792848912)), ((nat_lit 16777216), (nat_lit
  295219963877500461073)), ((nat_lit 16777216), (nat_lit 590367887821851734032)), ((nat_lit
  16777216), (nat_lit 18518802771856068882)), ((nat_lit 16777216), (nat_lit
  4740885304406499729680)), ((nat_lit 16777216), (nat_lit 313666726716207341841)), ((nat_lit
  16777216), (nat_lit 36965565610562949650)), ((nat_lit 16777216), (nat_lit 1224980202469265442)),
  ((nat_lit 16777216), (nat_lit 4723591481837112926240)), ((nat_lit 16777216), (nat_lit
  296372904146820538401)), ((nat_lit 16777216), (nat_lit 19671743041176146210)), ((nat_lit
  16777216), (nat_lit 2377920471789342770)), ((nat_lit 16777216), (nat_lit
  4722510617853814714400)), ((nat_lit 16777216), (nat_lit 295292040163522326561)), ((nat_lit
  16777216), (nat_lit 18590879057877934370)), ((nat_lit 16777216), (nat_lit 1297056488491130930)),
  ((nat_lit 16777216), (nat_lit 4722370986542573428992)), ((nat_lit 16777216), (nat_lit
  295152408852281041153)), ((nat_lit 16777216), (nat_lit 590300332796632314112)), ((nat_lit
  16777216), (nat_lit 18451247746636648962)), ((nat_lit 16777216), (nat_lit
  4740817749381280309760)), ((nat_lit 16777216), (nat_lit 313599171690987921921)), ((nat_lit
  16777216), (nat_lit 36898010585343529730)), ((nat_lit 16777216), (nat_lit 1157425177249845522)),
  ((nat_lit 16777216), (nat_lit 4723523926811893506320)), ((nat_lit 16777216), (nat_lit
  296305349121601118481)), ((nat_lit 16777216), (nat_lit 19604188015956726290)), ((nat_lit
  16777216), (nat_lit 2310365446569922850)), ((nat_lit 16777216), (nat_lit 76561193951633682)),
  ((nat_lit 16777216), (nat_lit 4722443062828595294480)), ((nat_lit 16777216), (nat_lit
  295224485138302906641)), ((nat_lit 16777216), (nat_lit 18523324032658514450)), ((nat_lit
  16777216), (nat_lit 1229501463271711010)), ((nat_lit 16777216), (nat_lit 148637479973499170)),
  ((nat_lit 16777216), (nat_lit 4722375507803375874560)), ((nat_lit 16777216), (nat_lit
  295156930113083486721)), ((nat_lit 16777216), (nat_lit 18455769007439094530)), ((nat_lit
  16777216), (nat_lit 1161946438052291090)), ((nat_lit 16777216), (nat_lit 81082454754079250)),
  ((nat_lit 33554432), (nat_lit 4722366484046769430800)), ((nat_lit 33554432), (nat_lit
  295147906356477042961)), ((nat_lit 33554432), (nat_lit 590295830300828315920)), ((nat_lit
  33554432), (nat_lit 18446745250832650770)), ((nat_lit 33554432), (nat_lit
  4740813246885476311568)), ((nat_lit 33554432), (nat_lit 313594669195183923729)), ((nat_lit
  33554432), (nat_lit 36893508089539531538)), ((nat_lit 33554432), (nat_lit 1152922681445847330)),
  ((nat_lit 33554432), (nat_lit 296300846625797120289)), ((nat_lit 33554432), (nat_lit
  19599685520152728098)), ((nat_lit 33554432), (nat_lit 2305862950765924658)), ((nat_lit
  33554432), (nat_lit 72058698147635490)), ((nat_lit 33554432), (nat_lit 295219982642498908449)),
  ((nat_lit 33554432), (nat_lit 18518821536854516258)), ((nat_lit 33554432), (nat_lit
  1224998967467712818)), ((nat_lit 33554432), (nat_lit 144134984169500978)), ((nat_lit 33554432),
  (nat_lit 4503672928215570)), ((nat_lit 33554432), (nat_lit 295152427617279488529)), ((nat_lit
  33554432), (nat_lit 18451266511635096338)), ((nat_lit 33554432), (nat_lit 76579958950081058)),
  ((nat_lit 33554432), (nat_lit 9024933730661138)), ((nat_lit 50331648), (nat_lit 1177124217378)),
  ((nat_lit 50331648), (nat_lit 18446764015831098146))]
/-- The rows as pairs of natural numbers. -/
def V43 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C43 : Cols := ⟨[(nat_lit 1532495540865888857030418374469777392702130309272961022), (nat_lit
  1496577676626843260311920588169682895518862013366271), (nat_lit
  1461501637329574989551004300925365283842530738176), (nat_lit
  1427247691378031228377752996788344100380214272), (nat_lit
  1393795246979510026665226370435706098025472), (nat_lit
  1359801537763421512907379883283678494720), (nat_lit 5313015222717470547706236356665539586),
  (nat_lit 1299343104384081987198247370753024)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 4722366501634643660798),
  (nat_lit 295147923944351272959), (nat_lit 18446762838706880768), (nat_lit 1152940269320077328),
  (nat_lit 72076286021865488), (nat_lit 4521260802445568), (nat_lit 0), (nat_lit 18764998447376)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  55117871124750), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
