/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 39 to 40 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 39: 6 lines -/

/-- The exponents of the class 39. -/
noncomputable def A39 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4368), (nat_lit 4384), (nat_lit
  8449), (nat_lit 8464), (nat_lit
  65793), (nat_lit 65808), (nat_lit 65824), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904),
  (nat_lit 73984), (nat_lit 131329), (nat_lit 131344), (nat_lit 135424), (nat_lit 1052673),
  (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944), (nat_lit 1056769),
  (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128), (nat_lit 1114144),
  (nat_lit 1114368), (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224),
  (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1179904),
  (nat_lit 1183744), (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689),
  (nat_lit 2162704), (nat_lit 2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 39 with the total power of the variables off the face, packed. -/
def tE39 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4368) (nat_lit 0) (.node .leaf (nat_lit 4384) (nat_lit 0) .leaf)) (nat_lit 8449)
  (nat_lit 0) (.node (.node .leaf (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0)
  (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf))) (nat_lit 65824) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 69889) (nat_lit 0) (.node .leaf
  (nat_lit 69904) (nat_lit 0) .leaf)) (nat_lit 73984) (nat_lit 0) (.node (.node .leaf (nat_lit
  131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) (.node .leaf (nat_lit 135424) (nat_lit
  0) .leaf)))) (nat_lit 1052673) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1052688)
  (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) (.node .leaf (nat_lit 1052928) (nat_lit 0)
  .leaf)) (nat_lit 1052944) (nat_lit 0) (.node (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf)
  (nat_lit 1056784) (nat_lit 0) (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf))) (nat_lit
  1114113) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit
  1114144) (nat_lit 0) (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf)) (nat_lit 1114384)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit
  0) (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf))))) (nat_lit 1118464) (nat_lit 0) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649)
  (nat_lit 0) (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf)) (nat_lit 1179904) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0) (.node
  .leaf (nat_lit 2101264) (nat_lit 0) .leaf))) (nat_lit 2101504) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) (.node .leaf (nat_lit
  2162944) (nat_lit 0) .leaf)) (nat_lit 2166784) (nat_lit 0) (.node (.node .leaf (nat_lit
  16777473) (nat_lit 0) .leaf) (nat_lit 16777488) (nat_lit 0) (.node .leaf (nat_lit 16777504)
  (nat_lit 0) .leaf)))) (nat_lit 16781313) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16781328) (nat_lit 0) .leaf) (nat_lit 16781344) (nat_lit 0) (.node .leaf (nat_lit 16781568)
  (nat_lit 0) .leaf)) (nat_lit 16781569) (nat_lit 0) (.node (.node .leaf (nat_lit 16781584)
  (nat_lit 0) .leaf) (nat_lit 16785409) (nat_lit 0) (.node .leaf (nat_lit 16785424) (nat_lit 0)
  .leaf))) (nat_lit 16785664) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16842753) (nat_lit
  0) .leaf) (nat_lit 16842768) (nat_lit 0) (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf))
  (nat_lit 16843008) (nat_lit 0) (.node (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf)
  (nat_lit 16843024) (nat_lit 0) .leaf))))) (nat_lit 16846848) (nat_lit 0) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16846849) (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0)
  (.node .leaf (nat_lit 16847104) (nat_lit 0) .leaf)) (nat_lit 16850944) (nat_lit 0) (.node (.node
  .leaf (nat_lit 16908289) (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0) (.node .leaf (nat_lit
  16908544) (nat_lit 0) .leaf))) (nat_lit 16912384) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17825793) (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0) (.node .leaf (nat_lit
  17825824) (nat_lit 0) .leaf)) (nat_lit 17826048) (nat_lit 0) (.node (.node .leaf (nat_lit
  17826064) (nat_lit 0) .leaf) (nat_lit 17829888) (nat_lit 0) (.node .leaf (nat_lit 17829889)
  (nat_lit 0) .leaf)))) (nat_lit 17829904) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  17830144) (nat_lit 0) .leaf) (nat_lit 17833984) (nat_lit 0) (.node .leaf (nat_lit 17891328)
  (nat_lit 0) .leaf)) (nat_lit 17891329) (nat_lit 0) (.node (.node .leaf (nat_lit 17891344)
  (nat_lit 0) .leaf) (nat_lit 17891584) (nat_lit 0) (.node .leaf (nat_lit 17895424) (nat_lit 0)
  .leaf))) (nat_lit 17956864) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 18874369) (nat_lit
  0) .leaf) (nat_lit 18874384) (nat_lit 0) (.node .leaf (nat_lit 18874624) (nat_lit 0) .leaf))
  (nat_lit 18878464) (nat_lit 0) (.node (.node .leaf (nat_lit 18939904) (nat_lit 0) .leaf)
  (nat_lit 33554433) (nat_lit 0) .leaf)))) (nat_lit 33554448) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 33554464) (nat_lit 0) .leaf) (nat_lit 33554688) (nat_lit 0) (.node
  .leaf (nat_lit 33554689) (nat_lit 0) .leaf)) (nat_lit 33554704) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33558528) (nat_lit 0) .leaf) (nat_lit 33558529) (nat_lit 0) (.node .leaf (nat_lit
  33558544) (nat_lit 0) .leaf))) (nat_lit 33558784) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33562624) (nat_lit 0) .leaf) (nat_lit 33619968) (nat_lit 0) (.node .leaf (nat_lit
  33619969) (nat_lit 0) .leaf)) (nat_lit 33619984) (nat_lit 0) (.node (.node .leaf (nat_lit
  33620224) (nat_lit 0) .leaf) (nat_lit 33624064) (nat_lit 0) (.node .leaf (nat_lit 33685504)
  (nat_lit 0) .leaf)))) (nat_lit 34603008) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  34603009) (nat_lit 0) .leaf) (nat_lit 34603024) (nat_lit 0) (.node .leaf (nat_lit 34603264)
  (nat_lit 0) .leaf)) (nat_lit 34607104) (nat_lit 0) (.node (.node .leaf (nat_lit 34668544)
  (nat_lit 0) .leaf) (nat_lit 35651584) (nat_lit 0) (.node .leaf (nat_lit 50331648) (nat_lit 0)
  .leaf))) (nat_lit 50331649) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331664) (nat_lit
  0) .leaf) (nat_lit 50331904) (nat_lit 0) (.node .leaf (nat_lit 50335744) (nat_lit 0) .leaf))
  (nat_lit 50397184) (nat_lit 0) (.node (.node .leaf (nat_lit 51380224) (nat_lit 0) .leaf)
  (nat_lit 67108864) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E39 : List (List ℕ) := (keysK tE39).map (digsK 7)
/-- The rows of the class 39, with the losses. -/
def U39 : List (List ℤ) := [[-2, -1, -2, 0, 0, -1, 4], [-2, -1, 0, 0, 0, 0, 2], [0, 0, -1, 0, 0,
  0, 1], [0, 0, 0, 1, 1, 0,
  -1, 1], [0, 0, 1, 0, 0, 1, -1, 1], [1, 1, 1, 0, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1, 1,
  1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3,
  1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0,
  0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 39. -/
def S39 : List (List ℤ × List (List ℤ)) := [([-2, -1, -2, 0, 0, -1, 4], [[0, 0, 2, 0, 0, 0, 1],
  [0, 0, 2, 0, 2, 0, 1], [0, 0, 2, 2, 0, 0,
  1], [2, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 2, 0, 1], [2, 0, 0, 2, 0, 0, 1]]), ([1, 1, 1, 0, 1, 1,
  -2, 1], [[0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 0, 2, 0, 1], [0, 0, 0, 2, 0, 2, 1], [0, 0, 0, 2, 2, 0,
  1], [0, 2, 0, 0, 0, 0, 1], [0, 2, 0, 2, 0, 0, 1]]), ([1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 0, 2,
  2, 1], [0, 2, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 0,
  1, 2, 1], [0, 0, 1, 1, 0, 2, 1], [0, 2, 0, 0, 0, 2, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 0, 1, 0,
  2, 1]]), ([1, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 1,
  0, 1, 1], [0, 0, 1, 2, 0, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 2, 0,
  1, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 2, 0, 1, 1]]), ([1, 1, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1,
  2, 1, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 2, 1, 1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1,
  2, 1], [0, 1, 0, 0, 2, 1, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 2, 1, 1]]), ([1, 1, 1, 1, 1,
  1, -3, 1], [[0, 0, 1, 1, 1, 0, 1], [0, 0, 2, 0, 1, 0, 1], [0, 0, 2, 1, 0, 0, 1], [0, 0, 3, 0, 1,
  2, 2], [0, 0, 3, 1, 0, 2, 2], [0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 2, 0, 0, 0, 1,
  1], [0, 2, 0, 0, 1, 0, 1], [0, 2, 0, 1, 0, 0, 1], [0, 2, 1, 0, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1],
  [1, 0, 0, 1, 1, 0, 1], [1, 1, 0, 0, 0, 1, 1], [1, 2, 0, 0, 0, 0, 1], [2, 0, 0, 0, 1, 0, 1], [2,
  0, 0, 1, 0, 0, 1], [3, 0, 0, 0, 1, 2, 2], [3, 0, 0, 1, 0, 2, 2]]), ([0, 0, -1, 0, 0, 0, 1], [[0,
  0, 1, 1, 2, 0, 1], [0, 0, 1, 2, 1, 0, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 2, 0, 1], [0, 1,
  1, 1, 0, 0, 1], [0, 1, 1, 2, 0, 0, 1], [0, 2, 1, 0, 1, 0, 1], [0, 2, 1, 1, 0, 0, 1], [1, 0, 1,
  0, 1, 0, 1], [1, 0, 1, 0, 2, 0, 1], [1, 0, 1, 1, 0, 0, 1], [1, 0, 1, 2, 0, 0, 1], [1, 0, 2, 0,
  1, 2, 2], [1, 0, 2, 1, 0, 2, 2]]), ([0, 0, 1, 0, 0, 1, -1, 1], [[0, 3, 0, 0, 0, 1, 1], [3, 0, 0,
  0, 3, 2, 2], [3, 0, 0, 3, 0, 2, 2]]), ([-2, -1, 0, 0, 0, 0, 2], [[0, 2, 0, 0, 1, 1, 1], [0, 2,
  0, 1, 0, 1, 1], [1, 2, 1, 0, 0, 2, 2], [2, 0, 1, 0, 1, 2, 2], [2, 0, 1, 1, 0, 2, 2]]), ([0, 0,
  0, 1, 1, 0, -1, 1], [])]
theorem ok39 : FacetFamily.Ok 6 (A39.map fun a => (a, 1)) U39 ![12, 22, 24, 35, 35, 36] 44 4 S39 :=
  by decide +kernel
/-- The facet family of the class 39. -/
noncomputable def F39 : FacetFamily 6 := FacetFamily.ofCheck (A39.map fun a => (a, 1)) U39 _ _ 4
  S39 ok39
/-- The packed raises of the exponents. -/
def As39 : List ℕ := [(nat_lit 18523305340927213568), (nat_lit 1229482771824508945), (nat_lit
  2382405449243688960),
  (nat_lit 18527810113349095424), (nat_lit 1233987544246390801), (nat_lit 18519083211730976768),
  (nat_lit 1225260642628272145), (nat_lit 2378183320047452160), (nat_lit 76842737630973986),
  (nat_lit 18523587984152858624), (nat_lit 1229765415050154001), (nat_lit 81347510052855842),
  (nat_lit 18519365854956621824), (nat_lit 1225543285853917201), (nat_lit 77125380856619042),
  (nat_lit 313599152857253150977), (nat_lit 296305330288150446354), (nat_lit
  297458252965569626369), (nat_lit 295224466377581592609), (nat_lit 296377389055000772624),
  (nat_lit 313603657629675032833), (nat_lit 296309835060572328210), (nat_lit
  295228971150003474465), (nat_lit 313594930728056914177), (nat_lit 296301108158954209554),
  (nat_lit 297454030836373389569), (nat_lit 295220244248385355809), (nat_lit
  296373166925804535824), (nat_lit 295152690253956911395), (nat_lit 313599435500478796033),
  (nat_lit 296305612931376091410), (nat_lit 295224749020807237665), (nat_lit
  295157195026378793251), (nat_lit 313595213371282559233), (nat_lit 296301390802179854610),
  (nat_lit 295220526891611000865), (nat_lit 295152972897182556451), (nat_lit
  608747059140429414656), (nat_lit 591453236571326710033), (nat_lit 590372372660757856288),
  (nat_lit 608742837011233177856), (nat_lit 591449014442130473233), (nat_lit
  590368150531561619488), (nat_lit 590300596537133175074)]
/-- The packed raises of all exponents. -/
def Es39 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 18523305340927213568)), ((nat_lit 0), (nat_lit
  1229482771824508945)),
  ((nat_lit 0), (nat_lit 2382405449243688960)), ((nat_lit 0), (nat_lit 18527810113349095424)),
  ((nat_lit 0), (nat_lit 1233987544246390801)), ((nat_lit 0), (nat_lit 18519083211730976768)),
  ((nat_lit 0), (nat_lit 1225260642628272145)), ((nat_lit 0), (nat_lit 2378183320047452160)),
  ((nat_lit 0), (nat_lit 76842737630973986)), ((nat_lit 0), (nat_lit 18523587984152858624)),
  ((nat_lit 0), (nat_lit 1229765415050154001)), ((nat_lit 0), (nat_lit 81347510052855842)),
  ((nat_lit 0), (nat_lit 18519365854956621824)), ((nat_lit 0), (nat_lit 1225543285853917201)),
  ((nat_lit 0), (nat_lit 77125380856619042)), ((nat_lit 0), (nat_lit 313599152857253150977)),
  ((nat_lit 0), (nat_lit 296305330288150446354)), ((nat_lit 0), (nat_lit 297458252965569626369)),
  ((nat_lit 0), (nat_lit 295224466377581592609)), ((nat_lit 0), (nat_lit 296377389055000772624)),
  ((nat_lit 0), (nat_lit 313603657629675032833)), ((nat_lit 0), (nat_lit 296309835060572328210)),
  ((nat_lit 0), (nat_lit 295228971150003474465)), ((nat_lit 0), (nat_lit 313594930728056914177)),
  ((nat_lit 0), (nat_lit 296301108158954209554)), ((nat_lit 0), (nat_lit 297454030836373389569)),
  ((nat_lit 0), (nat_lit 295220244248385355809)), ((nat_lit 0), (nat_lit 296373166925804535824)),
  ((nat_lit 0), (nat_lit 295152690253956911395)), ((nat_lit 0), (nat_lit 313599435500478796033)),
  ((nat_lit 0), (nat_lit 296305612931376091410)), ((nat_lit 0), (nat_lit 295224749020807237665)),
  ((nat_lit 0), (nat_lit 295157195026378793251)), ((nat_lit 0), (nat_lit 313595213371282559233)),
  ((nat_lit 0), (nat_lit 296301390802179854610)), ((nat_lit 0), (nat_lit 295220526891611000865)),
  ((nat_lit 0), (nat_lit 295152972897182556451)), ((nat_lit 0), (nat_lit 608747059140429414656)),
  ((nat_lit 0), (nat_lit 591453236571326710033)), ((nat_lit 0), (nat_lit 590372372660757856288)),
  ((nat_lit 0), (nat_lit 608742837011233177856)), ((nat_lit 0), (nat_lit 591449014442130473233)),
  ((nat_lit 0), (nat_lit 590368150531561619488)), ((nat_lit 0), (nat_lit 590300596537133175074)),
  ((nat_lit 16777216), (nat_lit 18518801741317734400)), ((nat_lit 16777216), (nat_lit
  1224979172215029777)), ((nat_lit 16777216), (nat_lit 2377901849634209792)), ((nat_lit 16777216),
  (nat_lit 18451247746889289986)), ((nat_lit 16777216), (nat_lit 1157425177786585363)), ((nat_lit
  16777216), (nat_lit 2310347855205765378)), ((nat_lit 16777216), (nat_lit 76561267217731618)),
  ((nat_lit 16777216), (nat_lit 18523306513739616256)), ((nat_lit 16777216), (nat_lit
  1229483944636911633)), ((nat_lit 16777216), (nat_lit 18455752519311171842)), ((nat_lit
  16777216), (nat_lit 1161929950208467219)), ((nat_lit 16777216), (nat_lit 81066039639613474)),
  ((nat_lit 16777216), (nat_lit 18447025617693053186)), ((nat_lit 16777216), (nat_lit
  1153203048590348563)), ((nat_lit 16777216), (nat_lit 2306125726009528578)), ((nat_lit 16777216),
  (nat_lit 72339138021494818)), ((nat_lit 16777216), (nat_lit 18519084384543379456)), ((nat_lit
  16777216), (nat_lit 1225261815440674833)), ((nat_lit 16777216), (nat_lit 4785143593050404)),
  ((nat_lit 16777216), (nat_lit 18451530390114935042)), ((nat_lit 16777216), (nat_lit
  1157707821012230419)), ((nat_lit 16777216), (nat_lit 76843910443376674)), ((nat_lit 16777216),
  (nat_lit 9289916014932260)), ((nat_lit 16777216), (nat_lit 18447308260918698242)), ((nat_lit
  16777216), (nat_lit 1153485691815993619)), ((nat_lit 16777216), (nat_lit 72621781247139874)),
  ((nat_lit 16777216), (nat_lit 5067786818695460)), ((nat_lit 16777216), (nat_lit
  313594649257643671809)), ((nat_lit 16777216), (nat_lit 296300826688540967186)), ((nat_lit
  16777216), (nat_lit 297453749365960147201)), ((nat_lit 16777216), (nat_lit
  295219962777972113441)), ((nat_lit 16777216), (nat_lit 296372885455391293456)), ((nat_lit
  16777216), (nat_lit 295152408783543669027)), ((nat_lit 16777216), (nat_lit
  313599154030065553665)), ((nat_lit 16777216), (nat_lit 296305331460962849042)), ((nat_lit
  16777216), (nat_lit 295224467550393995297)), ((nat_lit 16777216), (nat_lit
  295156913555965550883)), ((nat_lit 16777216), (nat_lit 295148186654347432227)), ((nat_lit
  16777216), (nat_lit 313594931900869316865)), ((nat_lit 16777216), (nat_lit
  296301109331766612242)), ((nat_lit 16777216), (nat_lit 295220245421197758497)), ((nat_lit
  16777216), (nat_lit 295152691426769314083)), ((nat_lit 16777216), (nat_lit
  295148469297573077283)), ((nat_lit 16777216), (nat_lit 608742555540819935488)), ((nat_lit
  16777216), (nat_lit 591448732971717230865)), ((nat_lit 16777216), (nat_lit
  590367869061148377120)), ((nat_lit 16777216), (nat_lit 590300315066719932706)), ((nat_lit
  16777216), (nat_lit 590296092937523695906)), ((nat_lit 33554432), (nat_lit
  18446744147279810818)), ((nat_lit 33554432), (nat_lit 1152921578177106195)), ((nat_lit
  33554432), (nat_lit 2305844255596286210)), ((nat_lit 33554432), (nat_lit 72057667608252450)),
  ((nat_lit 33554432), (nat_lit 18518802914130137088)), ((nat_lit 33554432), (nat_lit
  1224980345027432465)), ((nat_lit 33554432), (nat_lit 4503673179808036)), ((nat_lit 33554432),
  (nat_lit 18451248919701692674)), ((nat_lit 33554432), (nat_lit 1157426350598988051)), ((nat_lit
  33554432), (nat_lit 76562440030134306)), ((nat_lit 33554432), (nat_lit 9008445601689892)),
  ((nat_lit 33554432), (nat_lit 281543983571236)), ((nat_lit 33554432), (nat_lit
  18447026790505455874)), ((nat_lit 33554432), (nat_lit 1153204221402751251)), ((nat_lit
  33554432), (nat_lit 72340310833897506)), ((nat_lit 33554432), (nat_lit 4786316405453092)),
  ((nat_lit 33554432), (nat_lit 564187209216292)), ((nat_lit 33554432), (nat_lit
  295147905183934189859)), ((nat_lit 33554432), (nat_lit 313594650430456074497)), ((nat_lit
  33554432), (nat_lit 296300827861353369874)), ((nat_lit 33554432), (nat_lit
  295219963950784516129)), ((nat_lit 33554432), (nat_lit 295152409956356071715)), ((nat_lit
  33554432), (nat_lit 295148187827159834915)), ((nat_lit 33554432), (nat_lit
  590295811467110453538)), ((nat_lit 50331648), (nat_lit 73570328868)), ((nat_lit 50331648),
  (nat_lit 18446745320092213506)), ((nat_lit 50331648), (nat_lit 1152922750989508883)), ((nat_lit
  50331648), (nat_lit 72058840420655138)), ((nat_lit 50331648), (nat_lit 4504845992210724)),
  ((nat_lit 50331648), (nat_lit 282716795973924)), ((nat_lit 50331648), (nat_lit
  295147906356746592547)), ((nat_lit 67108864), (nat_lit 1246382731556))]
/-- The packed raises of the exponents of numerators. -/
def Et39 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 18518801741317734400)), ((nat_lit
  16777216), (nat_lit
  1224979172215029777)), ((nat_lit 16777216), (nat_lit 2377901849634209792)), ((nat_lit 16777216),
  (nat_lit 18451247746889289986)), ((nat_lit 16777216), (nat_lit 1157425177786585363)), ((nat_lit
  16777216), (nat_lit 2310347855205765378)), ((nat_lit 16777216), (nat_lit 76561267217731618)),
  ((nat_lit 16777216), (nat_lit 18523306513739616256)), ((nat_lit 16777216), (nat_lit
  1229483944636911633)), ((nat_lit 16777216), (nat_lit 18455752519311171842)), ((nat_lit
  16777216), (nat_lit 1161929950208467219)), ((nat_lit 16777216), (nat_lit 81066039639613474)),
  ((nat_lit 16777216), (nat_lit 18447025617693053186)), ((nat_lit 16777216), (nat_lit
  1153203048590348563)), ((nat_lit 16777216), (nat_lit 2306125726009528578)), ((nat_lit 16777216),
  (nat_lit 72339138021494818)), ((nat_lit 16777216), (nat_lit 18519084384543379456)), ((nat_lit
  16777216), (nat_lit 1225261815440674833)), ((nat_lit 16777216), (nat_lit 4785143593050404)),
  ((nat_lit 16777216), (nat_lit 18451530390114935042)), ((nat_lit 16777216), (nat_lit
  1157707821012230419)), ((nat_lit 16777216), (nat_lit 76843910443376674)), ((nat_lit 16777216),
  (nat_lit 9289916014932260)), ((nat_lit 16777216), (nat_lit 18447308260918698242)), ((nat_lit
  16777216), (nat_lit 1153485691815993619)), ((nat_lit 16777216), (nat_lit 72621781247139874)),
  ((nat_lit 16777216), (nat_lit 5067786818695460)), ((nat_lit 16777216), (nat_lit
  313594649257643671809)), ((nat_lit 16777216), (nat_lit 296300826688540967186)), ((nat_lit
  16777216), (nat_lit 297453749365960147201)), ((nat_lit 16777216), (nat_lit
  295219962777972113441)), ((nat_lit 16777216), (nat_lit 296372885455391293456)), ((nat_lit
  16777216), (nat_lit 295152408783543669027)), ((nat_lit 16777216), (nat_lit
  313599154030065553665)), ((nat_lit 16777216), (nat_lit 296305331460962849042)), ((nat_lit
  16777216), (nat_lit 295224467550393995297)), ((nat_lit 16777216), (nat_lit
  295156913555965550883)), ((nat_lit 16777216), (nat_lit 295148186654347432227)), ((nat_lit
  16777216), (nat_lit 313594931900869316865)), ((nat_lit 16777216), (nat_lit
  296301109331766612242)), ((nat_lit 16777216), (nat_lit 295220245421197758497)), ((nat_lit
  16777216), (nat_lit 295152691426769314083)), ((nat_lit 16777216), (nat_lit
  295148469297573077283)), ((nat_lit 16777216), (nat_lit 608742555540819935488)), ((nat_lit
  16777216), (nat_lit 591448732971717230865)), ((nat_lit 16777216), (nat_lit
  590367869061148377120)), ((nat_lit 16777216), (nat_lit 590300315066719932706)), ((nat_lit
  16777216), (nat_lit 590296092937523695906)), ((nat_lit 33554432), (nat_lit
  18446744147279810818)), ((nat_lit 33554432), (nat_lit 1152921578177106195)), ((nat_lit
  33554432), (nat_lit 2305844255596286210)), ((nat_lit 33554432), (nat_lit 72057667608252450)),
  ((nat_lit 33554432), (nat_lit 18518802914130137088)), ((nat_lit 33554432), (nat_lit
  1224980345027432465)), ((nat_lit 33554432), (nat_lit 4503673179808036)), ((nat_lit 33554432),
  (nat_lit 18451248919701692674)), ((nat_lit 33554432), (nat_lit 1157426350598988051)), ((nat_lit
  33554432), (nat_lit 76562440030134306)), ((nat_lit 33554432), (nat_lit 9008445601689892)),
  ((nat_lit 33554432), (nat_lit 281543983571236)), ((nat_lit 33554432), (nat_lit
  18447026790505455874)), ((nat_lit 33554432), (nat_lit 1153204221402751251)), ((nat_lit
  33554432), (nat_lit 72340310833897506)), ((nat_lit 33554432), (nat_lit 4786316405453092)),
  ((nat_lit 33554432), (nat_lit 564187209216292)), ((nat_lit 33554432), (nat_lit
  295147905183934189859)), ((nat_lit 33554432), (nat_lit 313594650430456074497)), ((nat_lit
  33554432), (nat_lit 296300827861353369874)), ((nat_lit 33554432), (nat_lit
  295219963950784516129)), ((nat_lit 33554432), (nat_lit 295152409956356071715)), ((nat_lit
  33554432), (nat_lit 295148187827159834915)), ((nat_lit 33554432), (nat_lit
  590295811467110453538)), ((nat_lit 50331648), (nat_lit 73570328868)), ((nat_lit 50331648),
  (nat_lit 18446745320092213506)), ((nat_lit 50331648), (nat_lit 1152922750989508883)), ((nat_lit
  50331648), (nat_lit 72058840420655138)), ((nat_lit 50331648), (nat_lit 4504845992210724)),
  ((nat_lit 50331648), (nat_lit 282716795973924)), ((nat_lit 50331648), (nat_lit
  295147906356746592547)), ((nat_lit 67108864), (nat_lit 1246382731556))]
/-- The rows as pairs of natural numbers. -/
def V39 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 4)],
  [(nat_lit 2), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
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
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C39 : Cols := ⟨[(nat_lit 1461501637330901621398359949384455951554552264702), (nat_lit
  1427247692704663075733402637622427035002469375), (nat_lit
  1393796573611358621462650564973520724426750), (nat_lit
  1361128170878428970520517314222252621824), (nat_lit 1327931190458822434665503613387800576),
  (nat_lit 1496577676626844586943766705876922106933780838088703), (nat_lit
  5188491428435029831745470955784196), (nat_lit 1268889750375080065623287398400)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 18446745246521884638), (nat_lit 1152922677419180015), (nat_lit 72058766850326270),
  (nat_lit 4504772421881856), (nat_lit 282643225645056), (nat_lit 295147906283176263679), (nat_lit
  0), (nat_lit 1172812402688)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 3444866879196), (nat_lit 0)]⟩
/-! ### The class 40: 6 lines -/

/-- The exponents of the class 40. -/
noncomputable def A40 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65569), (nat_lit 65793),
  (nat_lit 65809), (nat_lit 66049), (nat_lit
  69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69904), (nat_lit 70144), (nat_lit 73744),
  (nat_lit 73984), (nat_lit 1048593), (nat_lit 1048609), (nat_lit 1048833), (nat_lit 1048849),
  (nat_lit 1049089), (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944),
  (nat_lit 1053184), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128),
  (nat_lit 1114129), (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384),
  (nat_lit 1114624), (nat_lit 1118208), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304),
  (nat_lit 2097169), (nat_lit 2097409), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689),
  (nat_lit 2162704), (nat_lit 2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 40 with the total power of the variables off the face, packed. -/
def tE40 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65553) (nat_lit 0) .leaf)
  (nat_lit 65569) (nat_lit 0) (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf)) (nat_lit 65809)
  (nat_lit 0) (.node (.node .leaf (nat_lit 66049) (nat_lit 0) .leaf) (nat_lit 69648) (nat_lit 0)
  (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf))) (nat_lit 69888) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0) (.node .leaf
  (nat_lit 73744) (nat_lit 0) .leaf)) (nat_lit 73984) (nat_lit 0) (.node (.node .leaf (nat_lit
  1048593) (nat_lit 0) .leaf) (nat_lit 1048609) (nat_lit 0) (.node .leaf (nat_lit 1048833)
  (nat_lit 0) .leaf)))) (nat_lit 1048849) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  1049089) (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) (.node .leaf (nat_lit 1052704)
  (nat_lit 0) .leaf)) (nat_lit 1052928) (nat_lit 0) (.node (.node .leaf (nat_lit 1052944) (nat_lit
  0) .leaf) (nat_lit 1053184) (nat_lit 0) (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf)))
  (nat_lit 1057024) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf)
  (nat_lit 1114128) (nat_lit 0) (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf)) (nat_lit
  1114144) (nat_lit 0) (.node (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369)
  (nat_lit 0) .leaf)))) (nat_lit 1114384) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1114624) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) (.node .leaf (nat_lit
  1118224) (nat_lit 0) .leaf)) (nat_lit 1118464) (nat_lit 0) (.node (.node .leaf (nat_lit 1122304)
  (nat_lit 0) .leaf) (nat_lit 2097169) (nat_lit 0) (.node .leaf (nat_lit 2097409) (nat_lit 0)
  .leaf))) (nat_lit 2101264) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2101504) (nat_lit 0)
  .leaf) (nat_lit 2162689) (nat_lit 0) (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf)) (nat_lit
  2162944) (nat_lit 0) (.node (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 16777233)
  (nat_lit 0) (.node .leaf (nat_lit 16777249) (nat_lit 0) .leaf)))) (nat_lit 16777473) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 16777489) (nat_lit 0) .leaf) (nat_lit 16777729)
  (nat_lit 0) (.node .leaf (nat_lit 16781328) (nat_lit 0) .leaf)) (nat_lit 16781344) (nat_lit 0)
  (.node (.node .leaf (nat_lit 16781568) (nat_lit 0) .leaf) (nat_lit 16781584) (nat_lit 0) (.node
  .leaf (nat_lit 16781824) (nat_lit 0) .leaf))) (nat_lit 16785424) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 16785664) (nat_lit 0) .leaf) (nat_lit 16842753) (nat_lit 0) (.node .leaf
  (nat_lit 16842768) (nat_lit 0) .leaf)) (nat_lit 16842769) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0) .leaf))))) (nat_lit
  16843009) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16843024)
  (nat_lit 0) .leaf) (nat_lit 16843264) (nat_lit 0) (.node .leaf (nat_lit 16846848) (nat_lit 0)
  .leaf)) (nat_lit 16846864) (nat_lit 0) (.node (.node .leaf (nat_lit 16847104) (nat_lit 0) .leaf)
  (nat_lit 16850944) (nat_lit 0) (.node .leaf (nat_lit 17825793) (nat_lit 0) .leaf))) (nat_lit
  17825808) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17825809) (nat_lit 0) .leaf) (nat_lit
  17825824) (nat_lit 0) (.node .leaf (nat_lit 17826048) (nat_lit 0) .leaf)) (nat_lit 17826049)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17826064) (nat_lit 0) .leaf) (nat_lit 17826304)
  (nat_lit 0) (.node .leaf (nat_lit 17829888) (nat_lit 0) .leaf)))) (nat_lit 17829904) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 17830144) (nat_lit 0) .leaf) (nat_lit 17833984)
  (nat_lit 0) (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf)) (nat_lit 17891329) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf) (nat_lit 17891584) (nat_lit 0) (.node
  .leaf (nat_lit 17895424) (nat_lit 0) .leaf))) (nat_lit 18874369) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 18874384) (nat_lit 0) .leaf) (nat_lit 18874624) (nat_lit 0) (.node .leaf
  (nat_lit 18878464) (nat_lit 0) .leaf)) (nat_lit 18939904) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33554433) (nat_lit 0) .leaf) (nat_lit 33554448) (nat_lit 0) .leaf)))) (nat_lit
  33554449) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 33554464) (nat_lit 0)
  .leaf) (nat_lit 33554688) (nat_lit 0) (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf))
  (nat_lit 33554704) (nat_lit 0) (.node (.node .leaf (nat_lit 33554944) (nat_lit 0) .leaf)
  (nat_lit 33558528) (nat_lit 0) (.node .leaf (nat_lit 33558544) (nat_lit 0) .leaf))) (nat_lit
  33558784) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33562624) (nat_lit 0) .leaf) (nat_lit
  33619968) (nat_lit 0) (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf)) (nat_lit 33619984)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33620224) (nat_lit 0) .leaf) (nat_lit 33624064)
  (nat_lit 0) .leaf))) (nat_lit 34603008) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  34603009) (nat_lit 0) .leaf) (nat_lit 34603024) (nat_lit 0) (.node .leaf (nat_lit 34603264)
  (nat_lit 0) .leaf)) (nat_lit 34607104) (nat_lit 0) (.node (.node .leaf (nat_lit 34668544)
  (nat_lit 0) .leaf) (nat_lit 35651584) (nat_lit 0) (.node .leaf (nat_lit 50331648) (nat_lit 0)
  .leaf))) (nat_lit 50331649) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331664) (nat_lit
  0) .leaf) (nat_lit 50331904) (nat_lit 0) (.node .leaf (nat_lit 50335744) (nat_lit 0) .leaf))
  (nat_lit 50397184) (nat_lit 0) (.node (.node .leaf (nat_lit 51380224) (nat_lit 0) .leaf)
  (nat_lit 67108864) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E40 : List (List ℕ) := (keysK tE40).map (digsK 7)
/-- The rows of the class 40, with the losses. -/
def U40 : List (List ℤ) := [[-2, 0, 0, -1, 0, 0, 2], [0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 1, 1, 0, 1, 0,
  -1, 1], [0, 1, 1, 0, 1, 1, -2, 1], [1, 0, 0, 1, 1, 0, -1, 1], [1, 0, 0, 1, 1, 1, -2, 1], [1, 1,
  1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0,
  0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 40. -/
def S40 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 1, 0, 1], [0,
  0, 0, 0, 1, 3, 1], [0, 0, 0, 3, 1, 0, 1],
  [0, 0, 3, 0, 1, 0, 1], [0, 3, 0, 0, 1, 0, 1], [3, 0, 0, 0, 1, 0, 1]]), ([0, 0, 0, 0, 1, 1, -1,
  1], [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 0, 3, 0, 0, 1, 1], [0, 3, 0, 0, 0, 1, 1],
  [3, 0, 0, 0, 0, 1, 1]]), ([0, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 1, 0, 0, 1, 1], [0, 0, 1, 0, 0, 3,
  1], [0, 0, 1, 2, 0, 1, 1], [0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 3, 1], [0, 1, 0, 2, 0, 1, 1],
  [2, 0, 1, 0, 0, 1, 1], [2, 1, 0, 0, 0, 1, 1]]), ([0, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 0, 1, 1,
  1], [0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1], [0, 0, 1, 2, 1, 0, 1], [0, 1, 0, 0, 1, 0, 1],
  [0, 1, 0, 2, 1, 0, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 1, 0, 1, 0, 1], [2, 1, 0, 0, 1, 0, 1]]),
  ([-2, 0, 0, -1, 0, 0, 2], [[1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 1, 0, 0, 1, 1],
  [1, 0, 1, 0, 0, 2, 1], [1, 0, 1, 0, 1, 0, 1], [1, 0, 2, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 1], [1,
  1, 0, 0, 0, 1, 1], [1, 1, 0, 0, 0, 2, 1], [1, 1, 0, 0, 1, 0, 1], [1, 2, 0, 0, 0, 1, 1], [1, 2,
  0, 0, 1, 0, 1]]), ([1, 0, 0, 1, 1, 0, -1, 1], [[0, 0, 1, 1, 0, 1, 1], [0, 0, 1, 1, 0, 2, 1], [0,
  0, 2, 1, 0, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [0, 2, 0, 1, 0, 1, 1]]), ([1,
  1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 2, 1], [0, 0, 1, 0, 1, 2, 1], [0,
  1, 0, 0, 1, 2, 1]]), ([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 1, 1, 0, 1],
  [0, 0, 2, 0, 1, 0, 1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 1, 0, 1], [0, 2, 0, 0, 1, 0, 1]]),
  ([1, 0, 0, 1, 1, 1, -2, 1], [[0, 0, 2, 0, 1, 1, 1], [0, 0, 2, 1, 1, 0, 1], [0, 2, 0, 0, 1, 1,
  1], [0, 2, 0, 1, 1, 0, 1]])]
theorem ok40 : FacetFamily.Ok 6 (A40.map fun a => (a, 1)) U40 ![16, 27, 27, 26, 28, 40] 44 4 S40 :=
  by decide +kernel
/-- The facet family of the class 40. -/
noncomputable def F40 : FacetFamily 6 := FacetFamily.ofCheck (A40.map fun a => (a, 1)) U40 _ _ 4
  S40 ok40
/-- The packed raises of the exponents. -/
def As40 : List ℕ := [(nat_lit 76562293446414336), (nat_lit 81065897637257216), (nat_lit
  72340168795754496), (nat_lit
  76843772986597376), (nat_lit 72621648335937536), (nat_lit 4522291594530817), (nat_lit
  9025895785373697), (nat_lit 300166943870977), (nat_lit 4803771134713857), (nat_lit
  581646484054017), (nat_lit 4539888361803776), (nat_lit 317763711143936), (nat_lit
  1229482698272145424), (nat_lit 1233986302462988304), (nat_lit 1225260573621485584), (nat_lit
  1229764177812328464), (nat_lit 1225542053161668624), (nat_lit 1157442696420261905), (nat_lit
  1161946300611104785), (nat_lit 1153220571769602065), (nat_lit 1157724175960444945), (nat_lit
  1153502051309785105), (nat_lit 1157460293187534864), (nat_lit 1153238168536875024), (nat_lit
  1224980198174228736), (nat_lit 1157426203745915138), (nat_lit 1229483802365071616), (nat_lit
  1161929807936758018), (nat_lit 1153204079095255298), (nat_lit 1225261677714411776), (nat_lit
  1157707683286098178), (nat_lit 1153485558635438338), (nat_lit 1152940196322345217), (nat_lit
  1157443800513188097), (nat_lit 1153221675862528257), (nat_lit 1152957793089618176), (nat_lit
  2382404207190802704), (nat_lit 2378182082540142864), (nat_lit 2310364205338919185), (nat_lit
  2306142080688259345), (nat_lit 2377901707092886016), (nat_lit 2310347712664572418), (nat_lit
  2306125588013912578), (nat_lit 2305861705241002497)]
/-- The packed raises of all exponents. -/
def Es40 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 76562293446414336)), ((nat_lit 0), (nat_lit
  81065897637257216)),
  ((nat_lit 0), (nat_lit 72340168795754496)), ((nat_lit 0), (nat_lit 76843772986597376)),
  ((nat_lit 0), (nat_lit 72621648335937536)), ((nat_lit 0), (nat_lit 4522291594530817)), ((nat_lit
  0), (nat_lit 9025895785373697)), ((nat_lit 0), (nat_lit 300166943870977)), ((nat_lit 0),
  (nat_lit 4803771134713857)), ((nat_lit 0), (nat_lit 581646484054017)), ((nat_lit 0), (nat_lit
  4539888361803776)), ((nat_lit 0), (nat_lit 317763711143936)), ((nat_lit 0), (nat_lit
  1229482698272145424)), ((nat_lit 0), (nat_lit 1233986302462988304)), ((nat_lit 0), (nat_lit
  1225260573621485584)), ((nat_lit 0), (nat_lit 1229764177812328464)), ((nat_lit 0), (nat_lit
  1225542053161668624)), ((nat_lit 0), (nat_lit 1157442696420261905)), ((nat_lit 0), (nat_lit
  1161946300611104785)), ((nat_lit 0), (nat_lit 1153220571769602065)), ((nat_lit 0), (nat_lit
  1157724175960444945)), ((nat_lit 0), (nat_lit 1153502051309785105)), ((nat_lit 0), (nat_lit
  1157460293187534864)), ((nat_lit 0), (nat_lit 1153238168536875024)), ((nat_lit 0), (nat_lit
  1224980198174228736)), ((nat_lit 0), (nat_lit 1157426203745915138)), ((nat_lit 0), (nat_lit
  1229483802365071616)), ((nat_lit 0), (nat_lit 1161929807936758018)), ((nat_lit 0), (nat_lit
  1153204079095255298)), ((nat_lit 0), (nat_lit 1225261677714411776)), ((nat_lit 0), (nat_lit
  1157707683286098178)), ((nat_lit 0), (nat_lit 1153485558635438338)), ((nat_lit 0), (nat_lit
  1152940196322345217)), ((nat_lit 0), (nat_lit 1157443800513188097)), ((nat_lit 0), (nat_lit
  1153221675862528257)), ((nat_lit 0), (nat_lit 1152957793089618176)), ((nat_lit 0), (nat_lit
  2382404207190802704)), ((nat_lit 0), (nat_lit 2378182082540142864)), ((nat_lit 0), (nat_lit
  2310364205338919185)), ((nat_lit 0), (nat_lit 2306142080688259345)), ((nat_lit 0), (nat_lit
  2377901707092886016)), ((nat_lit 0), (nat_lit 2310347712664572418)), ((nat_lit 0), (nat_lit
  2306125588013912578)), ((nat_lit 0), (nat_lit 2305861705241002497)), ((nat_lit 16777216),
  (nat_lit 76561193934786576)), ((nat_lit 16777216), (nat_lit 81064798125629456)), ((nat_lit
  16777216), (nat_lit 72339069284126736)), ((nat_lit 16777216), (nat_lit 76842673474969616)),
  ((nat_lit 16777216), (nat_lit 72620548824309776)), ((nat_lit 16777216), (nat_lit
  4521192082903057)), ((nat_lit 16777216), (nat_lit 9024796273745937)), ((nat_lit 16777216),
  (nat_lit 299067432243217)), ((nat_lit 16777216), (nat_lit 4802671623086097)), ((nat_lit
  16777216), (nat_lit 580546972426257)), ((nat_lit 16777216), (nat_lit 4538788850176016)),
  ((nat_lit 16777216), (nat_lit 316664199516176)), ((nat_lit 16777216), (nat_lit
  72058693836869888)), ((nat_lit 16777216), (nat_lit 4504699408556290)), ((nat_lit 16777216),
  (nat_lit 76562298027712768)), ((nat_lit 16777216), (nat_lit 9008303599399170)), ((nat_lit
  16777216), (nat_lit 282574757896450)), ((nat_lit 16777216), (nat_lit 72340173377052928)),
  ((nat_lit 16777216), (nat_lit 4786178948739330)), ((nat_lit 16777216), (nat_lit
  564054298079490)), ((nat_lit 16777216), (nat_lit 18691984986369)), ((nat_lit 16777216), (nat_lit
  4522296175829249)), ((nat_lit 16777216), (nat_lit 300171525169409)), ((nat_lit 16777216),
  (nat_lit 36288752259328)), ((nat_lit 16777216), (nat_lit 1224979098662600976)), ((nat_lit
  16777216), (nat_lit 1157425104234287378)), ((nat_lit 16777216), (nat_lit 1229482702853443856)),
  ((nat_lit 16777216), (nat_lit 1161928708425130258)), ((nat_lit 16777216), (nat_lit
  1153202979583627538)), ((nat_lit 16777216), (nat_lit 1225260578202784016)), ((nat_lit 16777216),
  (nat_lit 1157706583774470418)), ((nat_lit 16777216), (nat_lit 1153484459123810578)), ((nat_lit
  16777216), (nat_lit 1152939096810717457)), ((nat_lit 16777216), (nat_lit 1157442701001560337)),
  ((nat_lit 16777216), (nat_lit 1153220576350900497)), ((nat_lit 16777216), (nat_lit
  1152956693577990416)), ((nat_lit 16777216), (nat_lit 1152922604136370690)), ((nat_lit 16777216),
  (nat_lit 1224980202755527168)), ((nat_lit 16777216), (nat_lit 1157426208327213570)), ((nat_lit
  16777216), (nat_lit 1153204083676553730)), ((nat_lit 16777216), (nat_lit 1152940200903643649)),
  ((nat_lit 16777216), (nat_lit 2377900607581258256)), ((nat_lit 16777216), (nat_lit
  2310346613152944658)), ((nat_lit 16777216), (nat_lit 2306124488502284818)), ((nat_lit 16777216),
  (nat_lit 2305860605729374737)), ((nat_lit 16777216), (nat_lit 2305844113055027970)), ((nat_lit
  33554432), (nat_lit 72057594325242128)), ((nat_lit 33554432), (nat_lit 4503599896928530)),
  ((nat_lit 33554432), (nat_lit 76561198516085008)), ((nat_lit 33554432), (nat_lit
  9007204087771410)), ((nat_lit 33554432), (nat_lit 281475246268690)), ((nat_lit 33554432),
  (nat_lit 72339073865425168)), ((nat_lit 33554432), (nat_lit 4785079437111570)), ((nat_lit
  33554432), (nat_lit 562954786451730)), ((nat_lit 33554432), (nat_lit 17592473358609)), ((nat_lit
  33554432), (nat_lit 4521196664201489)), ((nat_lit 33554432), (nat_lit 299072013541649)),
  ((nat_lit 33554432), (nat_lit 35189240631568)), ((nat_lit 33554432), (nat_lit 1099799011842)),
  ((nat_lit 33554432), (nat_lit 72058698418168320)), ((nat_lit 33554432), (nat_lit
  4504703989854722)), ((nat_lit 33554432), (nat_lit 282579339194882)), ((nat_lit 33554432),
  (nat_lit 18696566284801)), ((nat_lit 33554432), (nat_lit 1152921504624742930)), ((nat_lit
  33554432), (nat_lit 1224979103243899408)), ((nat_lit 33554432), (nat_lit 1157425108815585810)),
  ((nat_lit 33554432), (nat_lit 1153202984164925970)), ((nat_lit 33554432), (nat_lit
  1152939101392015889)), ((nat_lit 33554432), (nat_lit 1152922608717669122)), ((nat_lit 33554432),
  (nat_lit 2305843013543400210)), ((nat_lit 50331648), (nat_lit 287384082)), ((nat_lit 50331648),
  (nat_lit 72057598906540560)), ((nat_lit 50331648), (nat_lit 4503604478226962)), ((nat_lit
  50331648), (nat_lit 281479827567122)), ((nat_lit 50331648), (nat_lit 17597054657041)), ((nat_lit
  50331648), (nat_lit 1104380310274)), ((nat_lit 50331648), (nat_lit 1152921509206041362)),
  ((nat_lit 67108864), (nat_lit 4868682514))]
/-- The packed raises of the exponents of numerators. -/
def Et40 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 76561193934786576)), ((nat_lit
  16777216), (nat_lit
  81064798125629456)), ((nat_lit 16777216), (nat_lit 72339069284126736)), ((nat_lit 16777216),
  (nat_lit 76842673474969616)), ((nat_lit 16777216), (nat_lit 72620548824309776)), ((nat_lit
  16777216), (nat_lit 4521192082903057)), ((nat_lit 16777216), (nat_lit 9024796273745937)),
  ((nat_lit 16777216), (nat_lit 299067432243217)), ((nat_lit 16777216), (nat_lit
  4802671623086097)), ((nat_lit 16777216), (nat_lit 580546972426257)), ((nat_lit 16777216),
  (nat_lit 4538788850176016)), ((nat_lit 16777216), (nat_lit 316664199516176)), ((nat_lit
  16777216), (nat_lit 72058693836869888)), ((nat_lit 16777216), (nat_lit 4504699408556290)),
  ((nat_lit 16777216), (nat_lit 76562298027712768)), ((nat_lit 16777216), (nat_lit
  9008303599399170)), ((nat_lit 16777216), (nat_lit 282574757896450)), ((nat_lit 16777216),
  (nat_lit 72340173377052928)), ((nat_lit 16777216), (nat_lit 4786178948739330)), ((nat_lit
  16777216), (nat_lit 564054298079490)), ((nat_lit 16777216), (nat_lit 18691984986369)), ((nat_lit
  16777216), (nat_lit 4522296175829249)), ((nat_lit 16777216), (nat_lit 300171525169409)),
  ((nat_lit 16777216), (nat_lit 36288752259328)), ((nat_lit 16777216), (nat_lit
  1224979098662600976)), ((nat_lit 16777216), (nat_lit 1157425104234287378)), ((nat_lit 16777216),
  (nat_lit 1229482702853443856)), ((nat_lit 16777216), (nat_lit 1161928708425130258)), ((nat_lit
  16777216), (nat_lit 1153202979583627538)), ((nat_lit 16777216), (nat_lit 1225260578202784016)),
  ((nat_lit 16777216), (nat_lit 1157706583774470418)), ((nat_lit 16777216), (nat_lit
  1153484459123810578)), ((nat_lit 16777216), (nat_lit 1152939096810717457)), ((nat_lit 16777216),
  (nat_lit 1157442701001560337)), ((nat_lit 16777216), (nat_lit 1153220576350900497)), ((nat_lit
  16777216), (nat_lit 1152956693577990416)), ((nat_lit 16777216), (nat_lit 1152922604136370690)),
  ((nat_lit 16777216), (nat_lit 1224980202755527168)), ((nat_lit 16777216), (nat_lit
  1157426208327213570)), ((nat_lit 16777216), (nat_lit 1153204083676553730)), ((nat_lit 16777216),
  (nat_lit 1152940200903643649)), ((nat_lit 16777216), (nat_lit 2377900607581258256)), ((nat_lit
  16777216), (nat_lit 2310346613152944658)), ((nat_lit 16777216), (nat_lit 2306124488502284818)),
  ((nat_lit 16777216), (nat_lit 2305860605729374737)), ((nat_lit 16777216), (nat_lit
  2305844113055027970)), ((nat_lit 33554432), (nat_lit 72057594325242128)), ((nat_lit 33554432),
  (nat_lit 4503599896928530)), ((nat_lit 33554432), (nat_lit 76561198516085008)), ((nat_lit
  33554432), (nat_lit 9007204087771410)), ((nat_lit 33554432), (nat_lit 281475246268690)),
  ((nat_lit 33554432), (nat_lit 72339073865425168)), ((nat_lit 33554432), (nat_lit
  4785079437111570)), ((nat_lit 33554432), (nat_lit 562954786451730)), ((nat_lit 33554432),
  (nat_lit 17592473358609)), ((nat_lit 33554432), (nat_lit 4521196664201489)), ((nat_lit
  33554432), (nat_lit 299072013541649)), ((nat_lit 33554432), (nat_lit 35189240631568)), ((nat_lit
  33554432), (nat_lit 1099799011842)), ((nat_lit 33554432), (nat_lit 72058698418168320)),
  ((nat_lit 33554432), (nat_lit 4504703989854722)), ((nat_lit 33554432), (nat_lit
  282579339194882)), ((nat_lit 33554432), (nat_lit 18696566284801)), ((nat_lit 33554432), (nat_lit
  1152921504624742930)), ((nat_lit 33554432), (nat_lit 1224979103243899408)), ((nat_lit 33554432),
  (nat_lit 1157425108815585810)), ((nat_lit 33554432), (nat_lit 1153202984164925970)), ((nat_lit
  33554432), (nat_lit 1152939101392015889)), ((nat_lit 33554432), (nat_lit 1152922608717669122)),
  ((nat_lit 33554432), (nat_lit 2305843013543400210)), ((nat_lit 50331648), (nat_lit 287384082)),
  ((nat_lit 50331648), (nat_lit 72057598906540560)), ((nat_lit 50331648), (nat_lit
  4503604478226962)), ((nat_lit 50331648), (nat_lit 281479827567122)), ((nat_lit 50331648),
  (nat_lit 17597054657041)), ((nat_lit 50331648), (nat_lit 1104380310274)), ((nat_lit 50331648),
  (nat_lit 1152921509206041362)), ((nat_lit 67108864), (nat_lit 4868682514))]
/-- The rows as pairs of natural numbers. -/
def V40 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C40 : Cols := ⟨[(nat_lit 1393796574908162709616050671942998794698750), (nat_lit
  1361129467682517123920624285899345100800), (nat_lit 1329227994548185940029663232552599552),
  (nat_lit 1298072977903775187035100282879999), (nat_lit 1266413870296509305073490197504),
  (nat_lit 1427247692705959879821554857136652094777851904), (nat_lit
  4948131016192464668031190018), (nat_lit 1210107565283851686117376)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  72057598619156478), (nat_lit 4503604190842880), (nat_lit 281479540183040), (nat_lit
  17596767272959), (nat_lit 1104092926192), (nat_lit 1152921508918657280), (nat_lit 0), (nat_lit
  4581298432)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 13456511214), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
