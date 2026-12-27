/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleH0.Cone1

/-!
# Classes of faces: tables of the pole orders

For the classes 6 to 6 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleH0

/-- The packed raises of the exponents. -/
def As6 : List ℕ := [(nat_lit 282643225772032), (nat_lit 564118488809472), (nat_lit
  18760435105792), (nat_lit
  300235698143232), (nat_lit 36352907476992), (nat_lit 4786174132551696), (nat_lit
  5067649395589136), (nat_lit 4522291341885456), (nat_lit 4803766604922896), (nat_lit
  4539883814256656), (nat_lit 4504767875318016), (nat_lit 4786243138355456), (nat_lit
  4522360347689216), (nat_lit 9289774045135120), (nat_lit 9025891254468880), (nat_lit
  9008367787901440), (nat_lit 72339137735229441), (nat_lit 72620612998266881), (nat_lit
  72075254944563201), (nat_lit 72356730207600641), (nat_lit 72092847416934401), (nat_lit
  72058762270150656), (nat_lit 72340237533188096), (nat_lit 72076354742521856), (nat_lit
  76842668642009105), (nat_lit 77124143905046545), (nat_lit 76578785851342865), (nat_lit
  76860261114380305), (nat_lit 76596378323714065), (nat_lit 76562293176930320), (nat_lit
  76843768439967760), (nat_lit 76579885649301520), (nat_lit 76561262384775425), (nat_lit
  76842737647812865), (nat_lit 76578854857146625), (nat_lit 76562362182734080), (nat_lit
  81346268554592529), (nat_lit 81082385763926289), (nat_lit 81065893089513744), (nat_lit
  81064862297358849), (nat_lit 144396732042645505), (nat_lit 144132849251979265), (nat_lit
  144116356577566720), (nat_lit 148900262949425169), (nat_lit 148636380158758929), (nat_lit
  148619887484346384), (nat_lit 148618856692191489)]
/-- The packed raises of all exponents. -/
def Es6 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 282643225772032)), ((nat_lit 0), (nat_lit
  564118488809472)), ((nat_lit
  0), (nat_lit 18760435105792)), ((nat_lit 0), (nat_lit 300235698143232)), ((nat_lit 0), (nat_lit
  36352907476992)), ((nat_lit 0), (nat_lit 4786174132551696)), ((nat_lit 0), (nat_lit
  5067649395589136)), ((nat_lit 0), (nat_lit 4522291341885456)), ((nat_lit 0), (nat_lit
  4803766604922896)), ((nat_lit 0), (nat_lit 4539883814256656)), ((nat_lit 0), (nat_lit
  4504767875318016)), ((nat_lit 0), (nat_lit 4786243138355456)), ((nat_lit 0), (nat_lit
  4522360347689216)), ((nat_lit 0), (nat_lit 9289774045135120)), ((nat_lit 0), (nat_lit
  9025891254468880)), ((nat_lit 0), (nat_lit 9008367787901440)), ((nat_lit 0), (nat_lit
  72339137735229441)), ((nat_lit 0), (nat_lit 72620612998266881)), ((nat_lit 0), (nat_lit
  72075254944563201)), ((nat_lit 0), (nat_lit 72356730207600641)), ((nat_lit 0), (nat_lit
  72092847416934401)), ((nat_lit 0), (nat_lit 72058762270150656)), ((nat_lit 0), (nat_lit
  72340237533188096)), ((nat_lit 0), (nat_lit 72076354742521856)), ((nat_lit 0), (nat_lit
  76842668642009105)), ((nat_lit 0), (nat_lit 77124143905046545)), ((nat_lit 0), (nat_lit
  76578785851342865)), ((nat_lit 0), (nat_lit 76860261114380305)), ((nat_lit 0), (nat_lit
  76596378323714065)), ((nat_lit 0), (nat_lit 76562293176930320)), ((nat_lit 0), (nat_lit
  76843768439967760)), ((nat_lit 0), (nat_lit 76579885649301520)), ((nat_lit 0), (nat_lit
  76561262384775425)), ((nat_lit 0), (nat_lit 76842737647812865)), ((nat_lit 0), (nat_lit
  76578854857146625)), ((nat_lit 0), (nat_lit 76562362182734080)), ((nat_lit 0), (nat_lit
  81346268554592529)), ((nat_lit 0), (nat_lit 81082385763926289)), ((nat_lit 0), (nat_lit
  81065893089513744)), ((nat_lit 0), (nat_lit 81064862297358849)), ((nat_lit 0), (nat_lit
  144396732042645505)), ((nat_lit 0), (nat_lit 144132849251979265)), ((nat_lit 0), (nat_lit
  144116356577566720)), ((nat_lit 0), (nat_lit 148900262949425169)), ((nat_lit 0), (nat_lit
  148636380158758929)), ((nat_lit 0), (nat_lit 148619887484346384)), ((nat_lit 0), (nat_lit
  148618856692191489)), ((nat_lit 16777216), (nat_lit 282574506299408)), ((nat_lit 16777216),
  (nat_lit 564049769336848)), ((nat_lit 16777216), (nat_lit 18691715633168)), ((nat_lit 16777216),
  (nat_lit 300166978670608)), ((nat_lit 16777216), (nat_lit 36284188004368)), ((nat_lit 16777216),
  (nat_lit 281543714144513)), ((nat_lit 16777216), (nat_lit 563018977181953)), ((nat_lit
  16777216), (nat_lit 17660923478273)), ((nat_lit 16777216), (nat_lit 299136186515713)), ((nat_lit
  16777216), (nat_lit 35253395849473)), ((nat_lit 16777216), (nat_lit 1168249065728)), ((nat_lit
  16777216), (nat_lit 282643512103168)), ((nat_lit 16777216), (nat_lit 4785074620924177)),
  ((nat_lit 16777216), (nat_lit 5066549883961617)), ((nat_lit 16777216), (nat_lit
  4521191830257937)), ((nat_lit 16777216), (nat_lit 4802667093295377)), ((nat_lit 16777216),
  (nat_lit 4538784302629137)), ((nat_lit 16777216), (nat_lit 4504699155845392)), ((nat_lit
  16777216), (nat_lit 4786174418882832)), ((nat_lit 16777216), (nat_lit 4522291628216592)),
  ((nat_lit 16777216), (nat_lit 4503668363690497)), ((nat_lit 16777216), (nat_lit
  4785143626727937)), ((nat_lit 16777216), (nat_lit 4521260836061697)), ((nat_lit 16777216),
  (nat_lit 9288674533507601)), ((nat_lit 16777216), (nat_lit 9024791742841361)), ((nat_lit
  16777216), (nat_lit 9008299068428816)), ((nat_lit 16777216), (nat_lit 9007268276273921)),
  ((nat_lit 16777216), (nat_lit 72339069015756817)), ((nat_lit 16777216), (nat_lit
  72620544278794257)), ((nat_lit 16777216), (nat_lit 72075186225090577)), ((nat_lit 16777216),
  (nat_lit 72356661488128017)), ((nat_lit 16777216), (nat_lit 72092778697461777)), ((nat_lit
  16777216), (nat_lit 72058693550678032)), ((nat_lit 16777216), (nat_lit 72340168813715472)),
  ((nat_lit 16777216), (nat_lit 72076286023049232)), ((nat_lit 16777216), (nat_lit
  72057662758523137)), ((nat_lit 16777216), (nat_lit 72339138021560577)), ((nat_lit 16777216),
  (nat_lit 72075255230894337)), ((nat_lit 16777216), (nat_lit 76561193665302801)), ((nat_lit
  16777216), (nat_lit 76842668928340241)), ((nat_lit 16777216), (nat_lit 76578786137674001)),
  ((nat_lit 16777216), (nat_lit 76562293463261456)), ((nat_lit 16777216), (nat_lit
  76561262671106561)), ((nat_lit 16777216), (nat_lit 81064793577886225)), ((nat_lit 16777216),
  (nat_lit 144396663323172881)), ((nat_lit 16777216), (nat_lit 144132780532506641)), ((nat_lit
  16777216), (nat_lit 144116287858094096)), ((nat_lit 16777216), (nat_lit 144115257065939201)),
  ((nat_lit 16777216), (nat_lit 148618787972718865)), ((nat_lit 33554432), (nat_lit
  281474994671889)), ((nat_lit 33554432), (nat_lit 562950257709329)), ((nat_lit 33554432),
  (nat_lit 17592204005649)), ((nat_lit 33554432), (nat_lit 299067467043089)), ((nat_lit 33554432),
  (nat_lit 35184676376849)), ((nat_lit 33554432), (nat_lit 1099529593104)), ((nat_lit 33554432),
  (nat_lit 282574792630544)), ((nat_lit 33554432), (nat_lit 68737438209)), ((nat_lit 33554432),
  (nat_lit 281544000475649)), ((nat_lit 33554432), (nat_lit 4503599644217873)), ((nat_lit
  33554432), (nat_lit 4785074907255313)), ((nat_lit 33554432), (nat_lit 4521192116589073)),
  ((nat_lit 33554432), (nat_lit 9007199556801297)), ((nat_lit 33554432), (nat_lit
  72057594039050513)), ((nat_lit 33554432), (nat_lit 72339069302087953)), ((nat_lit 33554432),
  (nat_lit 72075186511421713)), ((nat_lit 33554432), (nat_lit 144115188346466577)), ((nat_lit
  50331648), (nat_lit 17965585)), ((nat_lit 50331648), (nat_lit 281475281003025))]
/-- The packed raises of the exponents of numerators. -/
def Et6 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 282574506299408)), ((nat_lit 16777216),
  (nat_lit
  564049769336848)), ((nat_lit 16777216), (nat_lit 18691715633168)), ((nat_lit 16777216), (nat_lit
  300166978670608)), ((nat_lit 16777216), (nat_lit 36284188004368)), ((nat_lit 16777216), (nat_lit
  281543714144513)), ((nat_lit 16777216), (nat_lit 563018977181953)), ((nat_lit 16777216),
  (nat_lit 17660923478273)), ((nat_lit 16777216), (nat_lit 299136186515713)), ((nat_lit 16777216),
  (nat_lit 35253395849473)), ((nat_lit 16777216), (nat_lit 1168249065728)), ((nat_lit 16777216),
  (nat_lit 282643512103168)), ((nat_lit 16777216), (nat_lit 4785074620924177)), ((nat_lit
  16777216), (nat_lit 5066549883961617)), ((nat_lit 16777216), (nat_lit 4521191830257937)),
  ((nat_lit 16777216), (nat_lit 4802667093295377)), ((nat_lit 16777216), (nat_lit
  4538784302629137)), ((nat_lit 16777216), (nat_lit 4504699155845392)), ((nat_lit 16777216),
  (nat_lit 4786174418882832)), ((nat_lit 16777216), (nat_lit 4522291628216592)), ((nat_lit
  16777216), (nat_lit 4503668363690497)), ((nat_lit 16777216), (nat_lit 4785143626727937)),
  ((nat_lit 16777216), (nat_lit 4521260836061697)), ((nat_lit 16777216), (nat_lit
  9288674533507601)), ((nat_lit 16777216), (nat_lit 9024791742841361)), ((nat_lit 16777216),
  (nat_lit 9008299068428816)), ((nat_lit 16777216), (nat_lit 9007268276273921)), ((nat_lit
  16777216), (nat_lit 72339069015756817)), ((nat_lit 16777216), (nat_lit 72620544278794257)),
  ((nat_lit 16777216), (nat_lit 72075186225090577)), ((nat_lit 16777216), (nat_lit
  72356661488128017)), ((nat_lit 16777216), (nat_lit 72092778697461777)), ((nat_lit 16777216),
  (nat_lit 72058693550678032)), ((nat_lit 16777216), (nat_lit 72340168813715472)), ((nat_lit
  16777216), (nat_lit 72076286023049232)), ((nat_lit 16777216), (nat_lit 72057662758523137)),
  ((nat_lit 16777216), (nat_lit 72339138021560577)), ((nat_lit 16777216), (nat_lit
  72075255230894337)), ((nat_lit 16777216), (nat_lit 76561193665302801)), ((nat_lit 16777216),
  (nat_lit 76842668928340241)), ((nat_lit 16777216), (nat_lit 76578786137674001)), ((nat_lit
  16777216), (nat_lit 76562293463261456)), ((nat_lit 16777216), (nat_lit 76561262671106561)),
  ((nat_lit 16777216), (nat_lit 81064793577886225)), ((nat_lit 16777216), (nat_lit
  144396663323172881)), ((nat_lit 16777216), (nat_lit 144132780532506641)), ((nat_lit 16777216),
  (nat_lit 144116287858094096)), ((nat_lit 16777216), (nat_lit 144115257065939201)), ((nat_lit
  16777216), (nat_lit 148618787972718865)), ((nat_lit 33554432), (nat_lit 281474994671889)),
  ((nat_lit 33554432), (nat_lit 562950257709329)), ((nat_lit 33554432), (nat_lit 17592204005649)),
  ((nat_lit 33554432), (nat_lit 299067467043089)), ((nat_lit 33554432), (nat_lit 35184676376849)),
  ((nat_lit 33554432), (nat_lit 1099529593104)), ((nat_lit 33554432), (nat_lit 282574792630544)),
  ((nat_lit 33554432), (nat_lit 68737438209)), ((nat_lit 33554432), (nat_lit 281544000475649)),
  ((nat_lit 33554432), (nat_lit 4503599644217873)), ((nat_lit 33554432), (nat_lit
  4785074907255313)), ((nat_lit 33554432), (nat_lit 4521192116589073)), ((nat_lit 33554432),
  (nat_lit 9007199556801297)), ((nat_lit 33554432), (nat_lit 72057594039050513)), ((nat_lit
  33554432), (nat_lit 72339069302087953)), ((nat_lit 33554432), (nat_lit 72075186511421713)),
  ((nat_lit 33554432), (nat_lit 144115188346466577)), ((nat_lit 50331648), (nat_lit 17965585)),
  ((nat_lit 50331648), (nat_lit 281475281003025))]
/-- The rows as pairs of natural numbers. -/
def V6 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0))]
/-- The columns of the rows. -/
def C6 : Cols := ⟨[(nat_lit 1329227995783708128829861652542259200), (nat_lit
  1298074213425962833187216344219648),
  (nat_lit 1267649392484155456090038861823), (nat_lit 1236732295211434867162086400), (nat_lit
  1361129467683752646109423357319917338624), (nat_lit
  1393796574908163945138237165172511811305472), (nat_lit 4832159195500454851118081), (nat_lit
  1181745669222511411200)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 281475263037440), (nat_lit 17592472371200),
  (nat_lit 1099797958655), (nat_lit 69005803760), (nat_lit 4503599912583424), (nat_lit
  72057594307416064), (nat_lit 0), (nat_lit 286331136)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 841027823), (nat_lit 0)]⟩
/-- The orders for the states without numerators. -/
def tP6 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16) (nat_lit 9)
  (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 256) (nat_lit 17) .leaf)) (nat_lit
  257) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 258) (nat_lit 2) .leaf) (nat_lit 512)
  (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) (.node (.node .leaf (nat_lit 514) (nat_lit 2)
  .leaf) (nat_lit 768) (nat_lit 17) .leaf))) (nat_lit 769) (nat_lit 18) (.node (.node (.node
  (.node .leaf (nat_lit 770) (nat_lit 2) .leaf) (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4112)
  (nat_lit 10) (.node (.node .leaf (nat_lit 4352) (nat_lit 18) .leaf) (nat_lit 4608) (nat_lit 18)
  .leaf)) (nat_lit 4864) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 8192) (nat_lit 25)
  .leaf) (nat_lit 8208) (nat_lit 26) .leaf) (nat_lit 8448) (nat_lit 26) (.node (.node .leaf
  (nat_lit 8704) (nat_lit 18) .leaf) (nat_lit 12288) (nat_lit 25) .leaf)))) (nat_lit 12544)
  (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf)
  (nat_lit 1048576) (nat_lit 41) (.node .leaf (nat_lit 1048577) (nat_lit 2) .leaf)) (nat_lit
  1052672) (nat_lit 26) (.node (.node .leaf (nat_lit 1056768) (nat_lit 26) .leaf) (nat_lit
  1060864) (nat_lit 26) .leaf)) (nat_lit 1114112) (nat_lit 34) (.node (.node (.node .leaf (nat_lit
  2101248) (nat_lit 42) .leaf) (nat_lit 2105344) (nat_lit 26) .leaf) (nat_lit 2109440) (nat_lit
  26) (.node (.node .leaf (nat_lit 2166784) (nat_lit 42) .leaf) (nat_lit 16777216) (nat_lit 49)
  .leaf))) (nat_lit 16777472) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 16777728)
  (nat_lit 18) .leaf) (nat_lit 16777984) (nat_lit 18) .leaf) (nat_lit 16777985) (nat_lit 18)
  (.node (.node .leaf (nat_lit 16842752) (nat_lit 34) .leaf) (nat_lit 33554688) (nat_lit 50)
  .leaf)) (nat_lit 33554944) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 33555200) (nat_lit
  18) .leaf) (nat_lit 33620224) (nat_lit 50) .leaf) (nat_lit 268435456) (nat_lit 57) (.node (.node
  .leaf (nat_lit 268435457) (nat_lit 2) .leaf) (nat_lit 268435472) (nat_lit 10) .leaf)))))
  (nat_lit 268435473) (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  268435712) (nat_lit 18) .leaf) (nat_lit 268435713) (nat_lit 3) (.node .leaf (nat_lit 268435714)
  (nat_lit 3) .leaf)) (nat_lit 268435968) (nat_lit 18) (.node (.node .leaf (nat_lit 268435969)
  (nat_lit 19) .leaf) (nat_lit 268435970) (nat_lit 3) .leaf)) (nat_lit 268436224) (nat_lit 18)
  (.node (.node (.node .leaf (nat_lit 268436225) (nat_lit 19) .leaf) (nat_lit 268436226) (nat_lit
  3) .leaf) (nat_lit 268439552) (nat_lit 26) (.node (.node .leaf (nat_lit 268439568) (nat_lit 11)
  .leaf) (nat_lit 268439808) (nat_lit 19) .leaf))) (nat_lit 268440064) (nat_lit 19) (.node (.node
  (.node (.node .leaf (nat_lit 268440320) (nat_lit 19) .leaf) (nat_lit 268443648) (nat_lit 26)
  .leaf) (nat_lit 268443664) (nat_lit 27) (.node (.node .leaf (nat_lit 268443904) (nat_lit 27)
  .leaf) (nat_lit 268444160) (nat_lit 19) .leaf)) (nat_lit 268447744) (nat_lit 26) (.node (.node
  (.node .leaf (nat_lit 268448000) (nat_lit 27) .leaf) (nat_lit 269484032) (nat_lit 42) .leaf)
  (nat_lit 269484033) (nat_lit 3) (.node (.node .leaf (nat_lit 269488128) (nat_lit 27) .leaf)
  (nat_lit 269492224) (nat_lit 27) .leaf)))) (nat_lit 269496320) (nat_lit 27) (.node (.node (.node
  (.node (.node .leaf (nat_lit 270536704) (nat_lit 43) .leaf) (nat_lit 270540800) (nat_lit 27)
  .leaf) (nat_lit 270544896) (nat_lit 27) (.node (.node .leaf (nat_lit 270602240) (nat_lit 43)
  .leaf) (nat_lit 285212672) (nat_lit 50) .leaf)) (nat_lit 285212928) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 285213184) (nat_lit 19) .leaf) (nat_lit 285213440) (nat_lit 19) .leaf)
  (nat_lit 285213441) (nat_lit 19) (.node (.node .leaf (nat_lit 286326784) (nat_lit 35) .leaf)
  (nat_lit 301990144) (nat_lit 51) .leaf))) (nat_lit 301990400) (nat_lit 19) (.node (.node (.node
  (.node .leaf (nat_lit 301990656) (nat_lit 19) .leaf) (nat_lit 302055680) (nat_lit 51) .leaf)
  (nat_lit 536870912) (nat_lit 57) (.node (.node .leaf (nat_lit 536871168) (nat_lit 58) .leaf)
  (nat_lit 536871169) (nat_lit 59) .leaf)) (nat_lit 536871424) (nat_lit 18) (.node (.node (.node
  .leaf (nat_lit 536871425) (nat_lit 19) .leaf) (nat_lit 536871680) (nat_lit 18) .leaf) (nat_lit
  536871681) (nat_lit 19) (.node (.node .leaf (nat_lit 536875008) (nat_lit 58) .leaf) (nat_lit
  536875264) (nat_lit 59) .leaf)))))) (nat_lit 536875520) (nat_lit 19) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 536875776) (nat_lit 19) .leaf) (nat_lit 536879104) (nat_lit
  26) (.node .leaf (nat_lit 536879360) (nat_lit 27) .leaf)) (nat_lit 536879616) (nat_lit 19)
  (.node (.node .leaf (nat_lit 536883200) (nat_lit 26) .leaf) (nat_lit 536883456) (nat_lit 27)
  .leaf)) (nat_lit 537919488) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 537919744) (nat_lit
  58) .leaf) (nat_lit 537919745) (nat_lit 59) .leaf) (nat_lit 537923584) (nat_lit 59) (.node
  (.node .leaf (nat_lit 537923840) (nat_lit 59) .leaf) (nat_lit 537927680) (nat_lit 27) .leaf)))
  (nat_lit 537927936) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 537931776) (nat_lit
  27) .leaf) (nat_lit 537932032) (nat_lit 27) .leaf) (nat_lit 538972160) (nat_lit 43) (.node
  (.node .leaf (nat_lit 538976256) (nat_lit 27) .leaf) (nat_lit 538980352) (nat_lit 27) .leaf))
  (nat_lit 553648128) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 553648384) (nat_lit 59)
  .leaf) (nat_lit 553648640) (nat_lit 19) .leaf) (nat_lit 553648896) (nat_lit 19) (.node (.node
  .leaf (nat_lit 553648897) (nat_lit 19) .leaf) (nat_lit 553652224) (nat_lit 58) .leaf))))
  (nat_lit 553652480) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit 553652736)
  (nat_lit 19) .leaf) (nat_lit 553652992) (nat_lit 19) .leaf) (nat_lit 554696704) (nat_lit 58)
  (.node (.node .leaf (nat_lit 554696960) (nat_lit 59) .leaf) (nat_lit 554700800) (nat_lit 59)
  .leaf)) (nat_lit 554701056) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 555814912) (nat_lit
  43) .leaf) (nat_lit 570425600) (nat_lit 51) .leaf) (nat_lit 570425856) (nat_lit 19) (.node
  (.node .leaf (nat_lit 570426112) (nat_lit 19) .leaf) (nat_lit 571539456) (nat_lit 51) .leaf)))
  (nat_lit 571539712) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 805306624) (nat_lit
  58) .leaf) (nat_lit 805306880) (nat_lit 18) .leaf) (nat_lit 805310464) (nat_lit 58) (.node
  (.node .leaf (nat_lit 805310720) (nat_lit 59) .leaf) (nat_lit 805310976) (nat_lit 19) .leaf))
  (nat_lit 805311232) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 805314560) (nat_lit 26)
  .leaf) (nat_lit 805314816) (nat_lit 27) .leaf) (nat_lit 805315072) (nat_lit 19) (.node (.node
  .leaf (nat_lit 805318912) (nat_lit 27) .leaf) (nat_lit 806354944) (nat_lit 58) .leaf)))))
  (nat_lit 806355200) (nat_lit 58) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  806359040) (nat_lit 59) .leaf) (nat_lit 806359296) (nat_lit 59) (.node .leaf (nat_lit 806359552)
  (nat_lit 19) .leaf)) (nat_lit 806363136) (nat_lit 27) (.node (.node .leaf (nat_lit 806363392)
  (nat_lit 27) .leaf) (nat_lit 806363648) (nat_lit 19) .leaf)) (nat_lit 806367232) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 806367488) (nat_lit 27) .leaf) (nat_lit 807407616) (nat_lit
  43) .leaf) (nat_lit 807407872) (nat_lit 43) (.node (.node .leaf (nat_lit 807411712) (nat_lit 27)
  .leaf) (nat_lit 807411968) (nat_lit 27) .leaf))) (nat_lit 807415808) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 807416064) (nat_lit 27) .leaf) (nat_lit 822083584) (nat_lit 58)
  .leaf) (nat_lit 822083840) (nat_lit 59) (.node (.node .leaf (nat_lit 822084096) (nat_lit 19)
  .leaf) (nat_lit 822084352) (nat_lit 19) .leaf)) (nat_lit 822087680) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 822087936) (nat_lit 59) .leaf) (nat_lit 822088192) (nat_lit 19) .leaf)
  (nat_lit 822088448) (nat_lit 19) (.node (.node .leaf (nat_lit 822092032) (nat_lit 27) .leaf)
  (nat_lit 822092288) (nat_lit 19) .leaf)))) (nat_lit 823132160) (nat_lit 58) (.node (.node (.node
  (.node (.node .leaf (nat_lit 823132416) (nat_lit 59) .leaf) (nat_lit 823132672) (nat_lit 19)
  .leaf) (nat_lit 823136256) (nat_lit 59) (.node (.node .leaf (nat_lit 823136512) (nat_lit 59)
  .leaf) (nat_lit 823136768) (nat_lit 19) .leaf)) (nat_lit 823140352) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 823140608) (nat_lit 27) .leaf) (nat_lit 823140864) (nat_lit 19) .leaf)
  (nat_lit 824184832) (nat_lit 43) (.node (.node .leaf (nat_lit 824185088) (nat_lit 43) .leaf)
  (nat_lit 824188928) (nat_lit 27) .leaf))) (nat_lit 824189184) (nat_lit 27) (.node (.node (.node
  (.node .leaf (nat_lit 838861056) (nat_lit 51) .leaf) (nat_lit 838861312) (nat_lit 19) .leaf)
  (nat_lit 838861568) (nat_lit 19) (.node (.node .leaf (nat_lit 838865152) (nat_lit 51) .leaf)
  (nat_lit 838865408) (nat_lit 19) .leaf)) (nat_lit 838865664) (nat_lit 19) (.node (.node (.node
  .leaf (nat_lit 839909632) (nat_lit 51) .leaf) (nat_lit 839909888) (nat_lit 19) .leaf) (nat_lit
  839913728) (nat_lit 51) (.node (.node .leaf (nat_lit 839913984) (nat_lit 19) .leaf) (nat_lit
  841027840) (nat_lit 43) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ6 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  19342813113834066795298816) (nat_lit 48) .leaf) (nat_lit 19342813113834066795299072) (nat_lit
  49) .leaf) (nat_lit 19342813113834066795299073) (nat_lit 50) (.node .leaf (nat_lit
  19342813113834066795299074) (nat_lit 50) .leaf)) (nat_lit 19342813113834066795299088) (nat_lit
  49) (.node (.node (.node .leaf (nat_lit 19342813113834066795299328) (nat_lit 49) .leaf) (nat_lit
  19342813113834066795299329) (nat_lit 50) .leaf) (nat_lit 19342813113834066795299330) (nat_lit
  50) (.node .leaf (nat_lit 19342813113834066795299584) (nat_lit 49) .leaf))) (nat_lit
  19342813113834066795299585) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834066795299586) (nat_lit 50) .leaf) (nat_lit 19342813113834066795302912) (nat_lit
  49) .leaf) (nat_lit 19342813113834066795302913) (nat_lit 49) (.node .leaf (nat_lit
  19342813113834066795302928) (nat_lit 50) .leaf)) (nat_lit 19342813113834066795303168) (nat_lit
  49) (.node (.node .leaf (nat_lit 19342813113834066795303169) (nat_lit 50) .leaf) (nat_lit
  19342813113834066795303184) (nat_lit 50) (.node .leaf (nat_lit 19342813113834066795303185)
  (nat_lit 50) .leaf)))) (nat_lit 19342813113834066795303424) (nat_lit 50) (.node (.node (.node
  (.node (.node .leaf (nat_lit 19342813113834066795303425) (nat_lit 50) .leaf) (nat_lit
  19342813113834066795303680) (nat_lit 50) .leaf) (nat_lit 19342813113834066795303681) (nat_lit
  50) (.node .leaf (nat_lit 19342813113834066795307008) (nat_lit 49) .leaf)) (nat_lit
  19342813113834066795307024) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  19342813113834066795307264) (nat_lit 50) .leaf) (nat_lit 19342813113834066795307280) (nat_lit
  50) .leaf) (nat_lit 19342813113834066795307520) (nat_lit 50) (.node .leaf (nat_lit
  19342813113834066795311104) (nat_lit 49) .leaf))) (nat_lit 19342813113834066795311360) (nat_lit
  50) (.node (.node (.node (.node .leaf (nat_lit 19342813113834066795364352) (nat_lit 49) .leaf)
  (nat_lit 19342813113834066796351488) (nat_lit 50) .leaf) (nat_lit 19342813113834066796355584)
  (nat_lit 50) (.node .leaf (nat_lit 19342813113834066796359680) (nat_lit 50) .leaf)) (nat_lit
  19342813113834066796417024) (nat_lit 50) (.node (.node .leaf (nat_lit
  19342813113834066812076288) (nat_lit 50) .leaf) (nat_lit 19342813113834066812076544) (nat_lit
  50) (.node .leaf (nat_lit 19342813113834066812076800) (nat_lit 50) .leaf))))) (nat_lit
  19342813113834066812141824) (nat_lit 50) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 19342813113834067063734784) (nat_lit 50) .leaf) (nat_lit 19342813113834067063734785)
  (nat_lit 51) .leaf) (nat_lit 19342813113834067063734786) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067063735040) (nat_lit 50) .leaf)) (nat_lit 19342813113834067063735041) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 19342813113834067063735042) (nat_lit 51) .leaf) (nat_lit
  19342813113834067063738624) (nat_lit 50) .leaf) (nat_lit 19342813113834067063738625) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067063738640) (nat_lit 51) .leaf))) (nat_lit
  19342813113834067063738641) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834067063738880) (nat_lit 51) .leaf) (nat_lit 19342813113834067063738881) (nat_lit
  51) .leaf) (nat_lit 19342813113834067063739136) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067063739137) (nat_lit 51) .leaf)) (nat_lit 19342813113834067063742464) (nat_lit
  50) (.node (.node .leaf (nat_lit 19342813113834067063742480) (nat_lit 51) .leaf) (nat_lit
  19342813113834067063742720) (nat_lit 51) (.node .leaf (nat_lit 19342813113834067063742736)
  (nat_lit 51) .leaf)))) (nat_lit 19342813113834067063742976) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 19342813113834067063743232) (nat_lit 51) .leaf) (nat_lit
  19342813113834067063746560) (nat_lit 50) .leaf) (nat_lit 19342813113834067063746816) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067063747072) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067064787200) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  19342813113834067064787201) (nat_lit 51) .leaf) (nat_lit 19342813113834067064791040) (nat_lit
  51) .leaf) (nat_lit 19342813113834067064791296) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067064795136) (nat_lit 51) .leaf))) (nat_lit 19342813113834067064795392) (nat_lit
  51) (.node (.node (.node (.node .leaf (nat_lit 19342813113834067065839616) (nat_lit 51) .leaf)
  (nat_lit 19342813113834067065843712) (nat_lit 51) .leaf) (nat_lit 19342813113834067065905152)
  (nat_lit 51) (.node .leaf (nat_lit 19342813113834067080512000) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067080512256) (nat_lit 51) (.node (.node .leaf (nat_lit
  19342813113834067080512257) (nat_lit 51) .leaf) (nat_lit 19342813113834067080515840) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067080516096) (nat_lit 51) .leaf)))))) (nat_lit
  19342813113834067080516352) (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 19342813113834067081629952) (nat_lit 51) .leaf) (nat_lit 19342813113834067097289216)
  (nat_lit 51) .leaf) (nat_lit 19342813113834067097289472) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067097354752) (nat_lit 51) .leaf)) (nat_lit 19342813113834067332174337) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 19342813113834067332174593) (nat_lit 51) .leaf) (nat_lit
  19342813113834067332178432) (nat_lit 51) .leaf) (nat_lit 19342813113834067332178688) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067332182528) (nat_lit 51) .leaf))) (nat_lit
  19342813113834067333222913) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834067333226752) (nat_lit 51) .leaf) (nat_lit 19342813113834067333227008) (nat_lit
  51) .leaf) (nat_lit 19342813113834067333230848) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067333231104) (nat_lit 51) .leaf)) (nat_lit 19342813113834067334275328) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067334279168) (nat_lit 51) .leaf) (nat_lit
  19342813113834067334279424) (nat_lit 51) (.node .leaf (nat_lit 19342813113834067348947713)
  (nat_lit 51) .leaf)))) (nat_lit 19342813113834067348951552) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 19342813113834067348951808) (nat_lit 51) .leaf) (nat_lit
  19342813113834067348955648) (nat_lit 51) .leaf) (nat_lit 19342813113834067348955904) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067350000128) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067350003968) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  19342813113834067350004224) (nat_lit 51) .leaf) (nat_lit 19342813113834067351118080) (nat_lit
  51) .leaf) (nat_lit 19342813113834067365724928) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067365728768) (nat_lit 51) .leaf))) (nat_lit 19342813113834067365729024) (nat_lit
  51) (.node (.node (.node (.node .leaf (nat_lit 19342813113834067366842880) (nat_lit 51) .leaf)
  (nat_lit 19342813113834067618439680) (nat_lit 51) .leaf) (nat_lit 19342813113834067618439936)
  (nat_lit 51) (.node .leaf (nat_lit 19342813113834067618443776) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067619488256) (nat_lit 51) (.node (.node .leaf (nat_lit
  19342813113834067619492096) (nat_lit 51) .leaf) (nat_lit 19342813113834067619492352) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067635213056) (nat_lit 51) .leaf))))) (nat_lit
  19342813113834067635216896) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 19342813113834067635217152) (nat_lit 51) .leaf) (nat_lit 19342813113834067636331008)
  (nat_lit 51) .leaf) (nat_lit 38685626227668133590602240) (nat_lit 49) (.node .leaf (nat_lit
  38685626227668133590602496) (nat_lit 50) .leaf)) (nat_lit 38685626227668133590606080) (nat_lit
  49) (.node (.node (.node .leaf (nat_lit 38685626227668133590606336) (nat_lit 50) .leaf) (nat_lit
  38685626227668133590606592) (nat_lit 50) .leaf) (nat_lit 38685626227668133590610176) (nat_lit
  50) (.node .leaf (nat_lit 38685626227668133590610432) (nat_lit 50) .leaf))) (nat_lit
  38685626227668133591654656) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  38685626227668133591658496) (nat_lit 50) .leaf) (nat_lit 38685626227668133591658752) (nat_lit
  50) .leaf) (nat_lit 38685626227668133591720192) (nat_lit 50) (.node .leaf (nat_lit
  38685626227668133607375616) (nat_lit 50) .leaf)) (nat_lit 38685626227668133607379456) (nat_lit
  50) (.node (.node .leaf (nat_lit 38685626227668133607379712) (nat_lit 50) .leaf) (nat_lit
  38685626227668133607444992) (nat_lit 50) (.node .leaf (nat_lit 38685626227668133859037954)
  (nat_lit 51) .leaf)))) (nat_lit 38685626227668133859041792) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 38685626227668133859041809) (nat_lit 51) .leaf) (nat_lit
  38685626227668133859042048) (nat_lit 51) .leaf) (nat_lit 38685626227668133859042049) (nat_lit
  51) (.node .leaf (nat_lit 38685626227668133859045888) (nat_lit 51) .leaf)) (nat_lit
  38685626227668133860090368) (nat_lit 51) (.node (.node .leaf (nat_lit
  38685626227668133860094208) (nat_lit 51) .leaf) (nat_lit 38685626227668133860094464) (nat_lit
  51) (.node .leaf (nat_lit 38685626227668133875815168) (nat_lit 51) .leaf))) (nat_lit
  38685626227668133875819008) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  38685626227668133875819264) (nat_lit 51) .leaf) (nat_lit 38685626227668133876933120) (nat_lit
  51) .leaf) (nat_lit 38685626227668134145303297) (nat_lit 51) (.node .leaf (nat_lit
  38685626227668134145307392) (nat_lit 51) .leaf)) (nat_lit 38685626227668134146421248) (nat_lit
  51) (.node (.node .leaf (nat_lit 38685626227668134162146048) (nat_lit 51) .leaf) (nat_lit
  38685626227668134431634176) (nat_lit 51) (.node .leaf (nat_lit 58028439341502200672236288)
  (nat_lit 51) .leaf)))))))
theorem hP6 : tP6.all (stepPk (nat_lit 614891469123651720) (nat_lit 511) As6 tP6) = true :=
  by decide +kernel
theorem hQ6 : tQ6.all (stepQk (nat_lit 614891469123651720) (nat_lit 143165576) (nat_lit 60) Et6
  tP6 tQ6) = true :=
  by decide +kernel
theorem class6 : PoleClass 3 6 A6 E6 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V6 (nat_lit 60) tP6 tQ6 p l :=
  poleClass_of_checks F6 (As := As6) (nz := (nat_lit 511)) (Es := Es6)
    (Et := Et6) (C := C6) (mk := (nat_lit 1417481579461637574931787433979166235156276216))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP6 hQ6 (by decide +kernel)
theorem codes6 : codesOk 3 6 (nat_lit 47) A6 E6 tE6 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 6. -/
def tL6 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 2) .leaf) (nat_lit 1118483) (nat_lit 2) (.node .leaf (nat_lit
  1118484) (nat_lit 2) .leaf)) (nat_lit 1118497) (nat_lit 2) (.node (.node .leaf (nat_lit 1118498)
  (nat_lit 2) .leaf) (nat_lit 1118513) (nat_lit 2) (.node .leaf (nat_lit 1118529) (nat_lit 2)
  .leaf))) (nat_lit 1118737) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 1118738) (nat_lit 2)
  .leaf) (nat_lit 1118753) (nat_lit 2) (.node .leaf (nat_lit 1118993) (nat_lit 2) .leaf)) (nat_lit
  1118994) (nat_lit 2) (.node (.node .leaf (nat_lit 1122577) (nat_lit 2) .leaf) (nat_lit 1122578)
  (nat_lit 2) (.node .leaf (nat_lit 1122593) (nat_lit 2) .leaf)))) (nat_lit 1122833) (nat_lit 2)
  (.node (.node (.node (.node (.node .leaf (nat_lit 1184017) (nat_lit 1) .leaf) (nat_lit 1184018)
  (nat_lit 1) .leaf) (nat_lit 1184033) (nat_lit 1) (.node .leaf (nat_lit 1184049) (nat_lit 1)
  .leaf)) (nat_lit 1184273) (nat_lit 1) (.node (.node .leaf (nat_lit 2167057) (nat_lit 1) .leaf)
  (nat_lit 2167058) (nat_lit 1) (.node .leaf (nat_lit 2167073) (nat_lit 1) .leaf))) (nat_lit
  2167089) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 2167313) (nat_lit 2) .leaf) (nat_lit
  2171153) (nat_lit 1) (.node .leaf (nat_lit 2232593) (nat_lit 0) .leaf)) (nat_lit 17895697)
  (nat_lit 3) (.node (.node .leaf (nat_lit 17895698) (nat_lit 3) .leaf) (nat_lit 17895699)
  (nat_lit 2) (.node .leaf (nat_lit 17895700) (nat_lit 2) .leaf))))) (nat_lit 17895713) (nat_lit
  3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17895714) (nat_lit 2) .leaf)
  (nat_lit 17895729) (nat_lit 2) .leaf) (nat_lit 17895953) (nat_lit 3) (.node .leaf (nat_lit
  17895954) (nat_lit 2) .leaf)) (nat_lit 17895969) (nat_lit 2) (.node (.node .leaf (nat_lit
  17896209) (nat_lit 2) .leaf) (nat_lit 17899793) (nat_lit 3) (.node .leaf (nat_lit 17899794)
  (nat_lit 2) .leaf))) (nat_lit 17899809) (nat_lit 2) (.node (.node (.node .leaf (nat_lit
  17900049) (nat_lit 2) .leaf) (nat_lit 17961233) (nat_lit 3) (.node .leaf (nat_lit 17961249)
  (nat_lit 2) .leaf)) (nat_lit 17961265) (nat_lit 2) (.node (.node .leaf (nat_lit 17961489)
  (nat_lit 2) .leaf) (nat_lit 18944273) (nat_lit 3) (.node .leaf (nat_lit 18944289) (nat_lit 2)
  .leaf)))) (nat_lit 18944305) (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit
  19009825) (nat_lit 1) .leaf) (nat_lit 34672913) (nat_lit 3) .leaf) (nat_lit 34672929) (nat_lit
  3) (.node .leaf (nat_lit 34673169) (nat_lit 3) .leaf)) (nat_lit 34673185) (nat_lit 3) (.node
  (.node .leaf (nat_lit 34673425) (nat_lit 3) .leaf) (nat_lit 34677265) (nat_lit 3) (.node .leaf
  (nat_lit 34738449) (nat_lit 3) .leaf))) (nat_lit 34738465) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 34738481) (nat_lit 2) .leaf) (nat_lit 35721489) (nat_lit 3) (.node .leaf (nat_lit
  35721505) (nat_lit 3) .leaf)) (nat_lit 35721521) (nat_lit 2) (.node (.node .leaf (nat_lit
  35787025) (nat_lit 3) .leaf) (nat_lit 35787041) (nat_lit 2) (.node .leaf (nat_lit 52564257)
  (nat_lit 3) .leaf))))))
theorem labs6 : tL6.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V6 (nat_lit 60) tP6 tQ6 (v % 8) (decL 6 y)) = true :=
  by decide +kernel

end QED.FourLoop.SetThree.Num.PoleH0
