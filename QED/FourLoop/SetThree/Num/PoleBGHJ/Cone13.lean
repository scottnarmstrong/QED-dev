/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 36 to 37 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-! ### The class 36: 6 lines -/

/-- The exponents of the class 36. -/
noncomputable def A36 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65569), (nat_lit 65793),
  (nat_lit 65809), (nat_lit 66049), (nat_lit
  69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69904), (nat_lit 70144), (nat_lit 73744),
  (nat_lit 73984), (nat_lit 1048593), (nat_lit 1048609), (nat_lit 1048833), (nat_lit 1048849),
  (nat_lit 1049089), (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944),
  (nat_lit 1053184), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128),
  (nat_lit 1114129), (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384),
  (nat_lit 1114624), (nat_lit 1118208), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304),
  (nat_lit 2097169), (nat_lit 2097409), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689),
  (nat_lit 2162704), (nat_lit 2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 36 with the total power of the variables off the face, packed. -/
def tE36 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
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
noncomputable def E36 : List (List ℕ) := (keysK tE36).map (digsK 7)
/-- The rows of the class 36, with the losses. -/
def U36 : List (List ℤ) := [[-2, 0, 0, -1, 0, 0, 2], [0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 1, 1, 0, 1, 0,
  -1, 1], [0, 1, 1, 0, 1, 1, -2, 1], [1, 0, 0, 1, 1, 0, -1, 1], [1, 0, 0, 1, 1, 1, -2, 1], [1, 1,
  1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0,
  0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 36. -/
def S36 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 1, 0, 1], [0,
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
theorem ok36 : FacetFamily.Ok 6 (A36.map fun a => (a, 1)) U36 ![16, 27, 27, 26, 28, 40] 44 4 S36 :=
  by decide +kernel
/-- The facet family of the class 36. -/
noncomputable def F36 : FacetFamily 6 := FacetFamily.ofCheck (A36.map fun a => (a, 1)) U36 _ _ 4
  S36 ok36
/-- The packed raises of the exponents. -/
def As36 : List ℕ := [(nat_lit 76562293446414336), (nat_lit 81065897637257216), (nat_lit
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
def Es36 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 76562293446414336)), ((nat_lit 0), (nat_lit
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
def Et36 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 76561193934786576)), ((nat_lit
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
def V36 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
def C36 : Cols := ⟨[(nat_lit 1393796574908162709616050671942998794698750), (nat_lit
  1361129467682517123920624285899345100800), (nat_lit 1329227994548185940029663232552599552),
  (nat_lit 1298072977903775187035100282879999), (nat_lit 1266413870296509305073490197504),
  (nat_lit 1427247692705959879821554857136652094777851904), (nat_lit
  4948131016192464668031190018), (nat_lit 1210107565283851686117376)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  72057598619156478), (nat_lit 4503604190842880), (nat_lit 281479540183040), (nat_lit
  17596767272959), (nat_lit 1104092926192), (nat_lit 1152921508918657280), (nat_lit 0), (nat_lit
  4581298432)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 13456511214), (nat_lit 0)]⟩
/-! ### The class 37: 6 lines -/

/-- The exponents of the class 37. -/
noncomputable def A37 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit
  65793), (nat_lit 65794), (nat_lit 65808), (nat_lit 65809), (nat_lit 65824), (nat_lit 69888),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 131329), (nat_lit 131344), (nat_lit 135424), (nat_lit
  1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit 1052689), (nat_lit 1052704), (nat_lit
  1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit 1114113), (nat_lit 1114114), (nat_lit
  1114128), (nat_lit 1114129), (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit
  1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit
  1179649), (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2101249), (nat_lit
  2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944), (nat_lit
  2166784)].map (digsK 6)
/-- The exponents of the class 37 with the total power of the variables off the face, packed. -/
def tE37 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) (.node .leaf (nat_lit 4368) (nat_lit 0) .leaf)) (nat_lit 4369)
  (nat_lit 0) (.node (.node .leaf (nat_lit 4384) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0)
  (.node .leaf (nat_lit 65794) (nat_lit 0) .leaf))) (nat_lit 65808) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 65809) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) (.node .leaf
  (nat_lit 69888) (nat_lit 0) .leaf)) (nat_lit 69889) (nat_lit 0) (.node (.node .leaf (nat_lit
  69904) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) (.node .leaf (nat_lit 131344) (nat_lit 0)
  .leaf)))) (nat_lit 135424) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1052673)
  (nat_lit 0) .leaf) (nat_lit 1052674) (nat_lit 0) (.node .leaf (nat_lit 1052688) (nat_lit 0)
  .leaf)) (nat_lit 1052689) (nat_lit 0) (.node (.node .leaf (nat_lit 1052704) (nat_lit 0) .leaf)
  (nat_lit 1052928) (nat_lit 0) (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf))) (nat_lit
  1052944) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit
  1114114) (nat_lit 0) (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf)) (nat_lit 1114129)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1114368) (nat_lit
  0) (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf))))) (nat_lit 1114384) (nat_lit 0) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118209)
  (nat_lit 0) (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf)) (nat_lit 1118464) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) (.node
  .leaf (nat_lit 1179904) (nat_lit 0) .leaf))) (nat_lit 1183744) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0) (.node .leaf (nat_lit
  2101504) (nat_lit 0) .leaf)) (nat_lit 2162689) (nat_lit 0) (.node (.node .leaf (nat_lit 2162704)
  (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) (.node .leaf (nat_lit 2166784) (nat_lit 0)
  .leaf)))) (nat_lit 16777473) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16777474)
  (nat_lit 0) .leaf) (nat_lit 16777488) (nat_lit 0) (.node .leaf (nat_lit 16777489) (nat_lit 0)
  .leaf)) (nat_lit 16777504) (nat_lit 0) (.node (.node .leaf (nat_lit 16781313) (nat_lit 0) .leaf)
  (nat_lit 16781314) (nat_lit 0) (.node .leaf (nat_lit 16781328) (nat_lit 0) .leaf))) (nat_lit
  16781329) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16781344) (nat_lit 0) .leaf) (nat_lit
  16781568) (nat_lit 0) (.node .leaf (nat_lit 16781569) (nat_lit 0) .leaf)) (nat_lit 16842753)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16842754) (nat_lit 0) .leaf) (nat_lit 16842768)
  (nat_lit 0) .leaf))))) (nat_lit 16842769) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0) (.node .leaf (nat_lit
  16843009) (nat_lit 0) .leaf)) (nat_lit 16843024) (nat_lit 0) (.node (.node .leaf (nat_lit
  16846848) (nat_lit 0) .leaf) (nat_lit 16846849) (nat_lit 0) (.node .leaf (nat_lit 16846864)
  (nat_lit 0) .leaf))) (nat_lit 16908289) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  16908304) (nat_lit 0) .leaf) (nat_lit 16908544) (nat_lit 0) (.node .leaf (nat_lit 16912384)
  (nat_lit 0) .leaf)) (nat_lit 17825793) (nat_lit 0) (.node (.node .leaf (nat_lit 17825794)
  (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0) (.node .leaf (nat_lit 17825809) (nat_lit 0)
  .leaf)))) (nat_lit 17825824) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 17826048)
  (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0) (.node .leaf (nat_lit 17826064) (nat_lit 0)
  .leaf)) (nat_lit 17829888) (nat_lit 0) (.node (.node .leaf (nat_lit 17829889) (nat_lit 0) .leaf)
  (nat_lit 17829904) (nat_lit 0) (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf))) (nat_lit
  17891329) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf) (nat_lit
  17891584) (nat_lit 0) (.node .leaf (nat_lit 17895424) (nat_lit 0) .leaf)) (nat_lit 17956864)
  (nat_lit 0) (.node (.node .leaf (nat_lit 18874369) (nat_lit 0) .leaf) (nat_lit 18874384)
  (nat_lit 0) .leaf)))) (nat_lit 18874624) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit 0) (.node .leaf (nat_lit
  33554433) (nat_lit 0) .leaf)) (nat_lit 33554434) (nat_lit 0) (.node (.node .leaf (nat_lit
  33554448) (nat_lit 0) .leaf) (nat_lit 33554449) (nat_lit 0) (.node .leaf (nat_lit 33554464)
  (nat_lit 0) .leaf))) (nat_lit 33554688) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  33554689) (nat_lit 0) .leaf) (nat_lit 33558528) (nat_lit 0) (.node .leaf (nat_lit 33558529)
  (nat_lit 0) .leaf)) (nat_lit 33558544) (nat_lit 0) (.node (.node .leaf (nat_lit 33619968)
  (nat_lit 0) .leaf) (nat_lit 33619969) (nat_lit 0) (.node .leaf (nat_lit 33619984) (nat_lit 0)
  .leaf)))) (nat_lit 33624064) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 33685504)
  (nat_lit 0) .leaf) (nat_lit 34603008) (nat_lit 0) (.node .leaf (nat_lit 34603009) (nat_lit 0)
  .leaf)) (nat_lit 34603024) (nat_lit 0) (.node (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf)
  (nat_lit 34668544) (nat_lit 0) (.node .leaf (nat_lit 35651584) (nat_lit 0) .leaf))) (nat_lit
  50331648) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit
  50331664) (nat_lit 0) (.node .leaf (nat_lit 50335744) (nat_lit 0) .leaf)) (nat_lit 50397184)
  (nat_lit 0) (.node (.node .leaf (nat_lit 51380224) (nat_lit 0) .leaf) (nat_lit 67108864)
  (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E37 : List (List ℕ) := (keysK tE37).map (digsK 7)
/-- The rows of the class 37, with the losses. -/
def U37 : List (List ℤ) := [[0, 0, -1, 0, 0, 0, 1], [0, 0, 0, -1, 0, 0, 1], [0, 0, 0, 1, 1, 0, -1,
  1], [0, 0, 1, 0, 0, 1,
  -1, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1,
  1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 37. -/
def S37 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 0, 1], [[0, 0, 1, 0, 0, 0, 1], [0,
  0, 1, 0, 0, 3, 1], [0, 0, 1, 0, 3, 0, 1],
  [0, 0, 1, 3, 0, 0, 1], [0, 3, 1, 0, 0, 0, 1], [3, 0, 1, 0, 0, 0, 1]]), ([0, 0, 1, 0, 0, 1, -1,
  1], [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 3, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 3, 0, 0, 0, 1, 1],
  [3, 0, 0, 0, 0, 1, 1]]), ([1, 1, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 1, 0, 3,
  1], [0, 0, 0, 1, 2, 1, 1], [0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 3, 1], [0, 1, 0, 0, 2, 1, 1],
  [1, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 3, 1], [1, 0, 0, 0, 2, 1, 1]]), ([1, 1, 1, 1, 0, 1, -2,
  1], [[0, 0, 1, 0, 0, 1, 1], [0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 1, 0, 0, 1], [0, 0, 1, 1, 2, 0, 1],
  [0, 1, 1, 0, 0, 0, 1], [0, 1, 1, 0, 2, 0, 1], [1, 0, 1, 0, 0, 0, 1], [1, 0, 1, 0, 2, 0, 1]]),
  ([0, 0, 0, -1, 0, 0, 1], [[0, 0, 1, 1, 0, 2, 1], [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 1, 0, 0, 1],
  [2, 0, 0, 1, 0, 1, 1], [2, 0, 1, 1, 0, 0, 1]]), ([0, 0, 0, 1, 1, 0, -1, 1], [[0, 0, 1, 0, 1, 1,
  1], [0, 0, 1, 0, 1, 2, 1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 1, 0, 1, 0, 1],
  [0, 2, 0, 0, 1, 1, 1], [0, 2, 1, 0, 1, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 1, 2, 1], [1,
  0, 1, 0, 1, 0, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 1, 0, 1, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1],
  [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 2, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [1,
  0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 0, 2, 1]]), ([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 1, 1, 0, 1, 1],
  [0, 0, 1, 1, 1, 0, 1], [0, 1, 1, 1, 0, 0, 1], [1, 0, 1, 1, 0, 0, 1]])]
theorem ok37 : FacetFamily.Ok 6 (A37.map fun a => (a, 1)) U37 ![24, 24, 26, 26, 38, 38] 47 4 S37 :=
  by decide +kernel
/-- The facet family of the class 37. -/
noncomputable def F37 : FacetFamily 6 := FacetFamily.ofCheck (A37.map fun a => (a, 1)) U37 _ _ 4
  S37 ok37
/-- The packed raises of the exponents. -/
def As37 : List ℕ := [(nat_lit 282643225772032), (nat_lit 564118488809472), (nat_lit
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
def Es37 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 282643225772032)), ((nat_lit 0), (nat_lit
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
  (nat_lit 281544000475649)), ((nat_lit 33554432), (nat_lit 17661209809409)), ((nat_lit 33554432),
  (nat_lit 4503599644217873)), ((nat_lit 33554432), (nat_lit 4785074907255313)), ((nat_lit
  33554432), (nat_lit 4521192116589073)), ((nat_lit 33554432), (nat_lit 4503668650021633)),
  ((nat_lit 33554432), (nat_lit 9007199556801297)), ((nat_lit 33554432), (nat_lit
  72057594039050513)), ((nat_lit 33554432), (nat_lit 72339069302087953)), ((nat_lit 33554432),
  (nat_lit 72075186511421713)), ((nat_lit 33554432), (nat_lit 72057663044854273)), ((nat_lit
  33554432), (nat_lit 76561193951633937)), ((nat_lit 33554432), (nat_lit 144115188346466577)),
  ((nat_lit 50331648), (nat_lit 17965585)), ((nat_lit 50331648), (nat_lit 281475281003025)),
  ((nat_lit 50331648), (nat_lit 17592490336785)), ((nat_lit 50331648), (nat_lit 69023769345)),
  ((nat_lit 50331648), (nat_lit 4503599930549009)), ((nat_lit 50331648), (nat_lit
  72057594325381649)), ((nat_lit 67108864), (nat_lit 304296721))]
/-- The packed raises of the exponents of numerators. -/
def Et37 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 282574506299408)), ((nat_lit 16777216),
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
  ((nat_lit 33554432), (nat_lit 17661209809409)), ((nat_lit 33554432), (nat_lit
  4503599644217873)), ((nat_lit 33554432), (nat_lit 4785074907255313)), ((nat_lit 33554432),
  (nat_lit 4521192116589073)), ((nat_lit 33554432), (nat_lit 4503668650021633)), ((nat_lit
  33554432), (nat_lit 9007199556801297)), ((nat_lit 33554432), (nat_lit 72057594039050513)),
  ((nat_lit 33554432), (nat_lit 72339069302087953)), ((nat_lit 33554432), (nat_lit
  72075186511421713)), ((nat_lit 33554432), (nat_lit 72057663044854273)), ((nat_lit 33554432),
  (nat_lit 76561193951633937)), ((nat_lit 33554432), (nat_lit 144115188346466577)), ((nat_lit
  50331648), (nat_lit 17965585)), ((nat_lit 50331648), (nat_lit 281475281003025)), ((nat_lit
  50331648), (nat_lit 17592490336785)), ((nat_lit 50331648), (nat_lit 69023769345)), ((nat_lit
  50331648), (nat_lit 4503599930549009)), ((nat_lit 50331648), (nat_lit 72057594325381649)),
  ((nat_lit 67108864), (nat_lit 304296721))]
/-- The rows as pairs of natural numbers. -/
def V37 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
def C37 : Cols := ⟨[(nat_lit 1329227995783708128829861652542259200), (nat_lit
  1298074213425962833187216344219648),
  (nat_lit 1267649392484155456090038861823), (nat_lit 1236732295211434867162086400), (nat_lit
  1361129467683752646109423357319917338624), (nat_lit
  1393796574908163945138237165172511811305472), (nat_lit 4832159195500454851118081), (nat_lit
  1181745669222511411200)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 281475263037440), (nat_lit 17592472371200),
  (nat_lit 1099797958655), (nat_lit 69005803760), (nat_lit 4503599912583424), (nat_lit
  72057594307416064), (nat_lit 0), (nat_lit 286331136)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 841027823), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
