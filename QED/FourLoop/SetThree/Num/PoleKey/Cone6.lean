/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 17 to 18 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleKey

/-! ### The class 17: 6 lines -/

/-- The exponents of the class 17. -/
noncomputable def A17 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65569), (nat_lit 65793),
  (nat_lit 65809), (nat_lit 66049), (nat_lit
  69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69904), (nat_lit 70144), (nat_lit 73744),
  (nat_lit 73984), (nat_lit 1048593), (nat_lit 1048609), (nat_lit 1048833), (nat_lit 1048849),
  (nat_lit 1049089), (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944),
  (nat_lit 1053184), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128),
  (nat_lit 1114129), (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384),
  (nat_lit 1114624), (nat_lit 1118208), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304),
  (nat_lit 2097169), (nat_lit 2097409), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689),
  (nat_lit 2162704), (nat_lit 2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 17 with the total power of the variables off the face, packed. -/
def tE17 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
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
  (nat_lit 0) .leaf))) (nat_lit 16777249) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16777473) (nat_lit 0) .leaf) (nat_lit 16777489) (nat_lit 0) (.node .leaf (nat_lit 16777729)
  (nat_lit 0) .leaf)) (nat_lit 16781328) (nat_lit 0) (.node (.node .leaf (nat_lit 16781344)
  (nat_lit 0) .leaf) (nat_lit 16781568) (nat_lit 0) (.node .leaf (nat_lit 16781584) (nat_lit 0)
  .leaf))) (nat_lit 16781824) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16785424) (nat_lit
  0) .leaf) (nat_lit 16785664) (nat_lit 0) (.node .leaf (nat_lit 16842753) (nat_lit 0) .leaf))
  (nat_lit 16842768) (nat_lit 0) (.node (.node .leaf (nat_lit 16842769) (nat_lit 0) .leaf)
  (nat_lit 16842784) (nat_lit 0) .leaf))))) (nat_lit 16843008) (nat_lit 0) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf) (nat_lit 16843024) (nat_lit 0)
  (.node .leaf (nat_lit 16843264) (nat_lit 0) .leaf)) (nat_lit 16846848) (nat_lit 0) (.node (.node
  .leaf (nat_lit 16846864) (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit 0) (.node .leaf (nat_lit
  16850944) (nat_lit 0) .leaf))) (nat_lit 17825793) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17825808) (nat_lit 0) .leaf) (nat_lit 17825809) (nat_lit 0) (.node .leaf (nat_lit
  17825824) (nat_lit 0) .leaf)) (nat_lit 17826048) (nat_lit 0) (.node (.node .leaf (nat_lit
  17826049) (nat_lit 0) .leaf) (nat_lit 17826064) (nat_lit 0) .leaf))) (nat_lit 17826304) (nat_lit
  0) (.node (.node (.node (.node .leaf (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829904)
  (nat_lit 0) (.node .leaf (nat_lit 17830144) (nat_lit 0) .leaf)) (nat_lit 17833984) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0) (.node
  .leaf (nat_lit 17891344) (nat_lit 0) .leaf))) (nat_lit 17891584) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit 18874369) (nat_lit 0) (.node .leaf
  (nat_lit 18874384) (nat_lit 0) .leaf)) (nat_lit 18874624) (nat_lit 0) (.node (.node .leaf
  (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit 0) .leaf)))) (nat_lit
  33554433) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 33554448) (nat_lit 0)
  .leaf) (nat_lit 33554449) (nat_lit 0) (.node .leaf (nat_lit 33554464) (nat_lit 0) .leaf))
  (nat_lit 33554688) (nat_lit 0) (.node (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf)
  (nat_lit 33554704) (nat_lit 0) (.node .leaf (nat_lit 33554944) (nat_lit 0) .leaf))) (nat_lit
  33558528) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33558544) (nat_lit 0) .leaf) (nat_lit
  33558784) (nat_lit 0) (.node .leaf (nat_lit 33562624) (nat_lit 0) .leaf)) (nat_lit 33619968)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf) (nat_lit 33619984)
  (nat_lit 0) .leaf))) (nat_lit 33620224) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  33624064) (nat_lit 0) .leaf) (nat_lit 34603008) (nat_lit 0) (.node .leaf (nat_lit 34603009)
  (nat_lit 0) .leaf)) (nat_lit 34603024) (nat_lit 0) (.node (.node .leaf (nat_lit 34603264)
  (nat_lit 0) .leaf) (nat_lit 34607104) (nat_lit 0) (.node .leaf (nat_lit 34668544) (nat_lit 0)
  .leaf))) (nat_lit 35651584) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331649) (nat_lit
  0) .leaf) (nat_lit 50331664) (nat_lit 0) (.node .leaf (nat_lit 50331904) (nat_lit 0) .leaf))
  (nat_lit 50335744) (nat_lit 0) (.node (.node .leaf (nat_lit 50397184) (nat_lit 0) .leaf)
  (nat_lit 51380224) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E17 : List (List ℕ) := (keysK tE17).map (digsK 7)
/-- The rows of the class 17, with the losses. -/
def U17 : List (List ℤ) := [[-2, 0, 0, -1, 0, 0, 2], [0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 1, 1, 0, 1, 0,
  -1, 1], [0, 1, 1, 0, 1, 1, -2, 1], [1, 0, 0, 1, 1, 0, -1, 1], [1, 0, 0, 1, 1, 1, -2, 1], [1, 1,
  1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0,
  0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 17. -/
def S17 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 1, 0, 1], [0,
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
theorem ok17 : FacetFamily.Ok 6 (A17.map fun a => (a, 1)) U17 ![16, 27, 27, 26, 28, 40] 44 4 S17 :=
  by decide +kernel
/-- The facet family of the class 17. -/
noncomputable def F17 : FacetFamily 6 := FacetFamily.ofCheck (A17.map fun a => (a, 1)) U17 _ _ 4
  S17 ok17
/-- The packed raises of the exponents. -/
def As17 : List ℕ := [(nat_lit 76562293446414336), (nat_lit 81065897637257216), (nat_lit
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
def Es17 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 76562293446414336)), ((nat_lit 0), (nat_lit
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
  (nat_lit 2305843013543400210)), ((nat_lit 50331648), (nat_lit 72057598906540560)), ((nat_lit
  50331648), (nat_lit 4503604478226962)), ((nat_lit 50331648), (nat_lit 281479827567122)),
  ((nat_lit 50331648), (nat_lit 17597054657041)), ((nat_lit 50331648), (nat_lit 1104380310274)),
  ((nat_lit 50331648), (nat_lit 1152921509206041362))]
/-- The packed raises of the exponents of numerators. -/
def Et17 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 76561193934786576)), ((nat_lit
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
  ((nat_lit 33554432), (nat_lit 2305843013543400210)), ((nat_lit 50331648), (nat_lit
  72057598906540560)), ((nat_lit 50331648), (nat_lit 4503604478226962)), ((nat_lit 50331648),
  (nat_lit 281479827567122)), ((nat_lit 50331648), (nat_lit 17597054657041)), ((nat_lit 50331648),
  (nat_lit 1104380310274)), ((nat_lit 50331648), (nat_lit 1152921509206041362))]
/-- The rows as pairs of natural numbers. -/
def V17 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
def C17 : Cols := ⟨[(nat_lit 1393796574908162709616050671942998794698750), (nat_lit
  1361129467682517123920624285899345100800), (nat_lit 1329227994548185940029663232552599552),
  (nat_lit 1298072977903775187035100282879999), (nat_lit 1266413870296509305073490197504),
  (nat_lit 1427247692705959879821554857136652094777851904), (nat_lit
  4948131016192464668031190018), (nat_lit 1210107565283851686117376)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  72057598619156478), (nat_lit 4503604190842880), (nat_lit 281479540183040), (nat_lit
  17596767272959), (nat_lit 1104092926192), (nat_lit 1152921508918657280), (nat_lit 0), (nat_lit
  4581298432)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 13456511214), (nat_lit 0)]⟩
/-! ### The class 18: 6 lines -/

/-- The exponents of the class 18. -/
noncomputable def A18 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65808), (nat_lit 65824),
  (nat_lit 66049), (nat_lit 66064), (nat_lit
  69633), (nat_lit 69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69904), (nat_lit 70144),
  (nat_lit 131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424),
  (nat_lit 1048833), (nat_lit 1048848), (nat_lit 1048864), (nat_lit 1049089), (nat_lit 1049104),
  (nat_lit 1052673), (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944),
  (nat_lit 1053184), (nat_lit 1114113), (nat_lit 1114128), (nat_lit 1114144), (nat_lit 1114369),
  (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464),
  (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1183744), (nat_lit 2097409), (nat_lit 2097424),
  (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704),
  (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 18 with the total power of the variables off the face, packed. -/
def tE18 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65793) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf)) (nat_lit 66049)
  (nat_lit 0) (.node (.node .leaf (nat_lit 66064) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0)
  (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf))) (nat_lit 69664) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) (.node .leaf
  (nat_lit 70144) (nat_lit 0) .leaf)) (nat_lit 131329) (nat_lit 0) (.node (.node .leaf (nat_lit
  131344) (nat_lit 0) .leaf) (nat_lit 135169) (nat_lit 0) .leaf))) (nat_lit 135184) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit
  0) (.node .leaf (nat_lit 1048848) (nat_lit 0) .leaf)) (nat_lit 1048864) (nat_lit 0) (.node
  (.node .leaf (nat_lit 1049089) (nat_lit 0) .leaf) (nat_lit 1049104) (nat_lit 0) (.node .leaf
  (nat_lit 1052673) (nat_lit 0) .leaf))) (nat_lit 1052688) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 1052704) (nat_lit 0) .leaf) (nat_lit 1052928) (nat_lit 0) (.node .leaf (nat_lit
  1052944) (nat_lit 0) .leaf)) (nat_lit 1053184) (nat_lit 0) (.node (.node .leaf (nat_lit 1114113)
  (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) .leaf)))) (nat_lit 1114144) (nat_lit 0) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit 1114384)
  (nat_lit 0) (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf)) (nat_lit 1118209) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) (.node
  .leaf (nat_lit 1179649) (nat_lit 0) .leaf))) (nat_lit 1179664) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) (.node .leaf (nat_lit
  2097424) (nat_lit 0) .leaf)) (nat_lit 2101249) (nat_lit 0) (.node (.node .leaf (nat_lit 2101264)
  (nat_lit 0) .leaf) (nat_lit 2101504) (nat_lit 0) .leaf))) (nat_lit 2162689) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit 2166784) (nat_lit 0)
  (.node .leaf (nat_lit 16777473) (nat_lit 0) .leaf)) (nat_lit 16777488) (nat_lit 0) (.node (.node
  .leaf (nat_lit 16777504) (nat_lit 0) .leaf) (nat_lit 16777729) (nat_lit 0) .leaf)) (nat_lit
  16777744) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16781313) (nat_lit 0) .leaf) (nat_lit
  16781328) (nat_lit 0) (.node .leaf (nat_lit 16781344) (nat_lit 0) .leaf)) (nat_lit 16781568)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16781584) (nat_lit 0) .leaf) (nat_lit 16781824)
  (nat_lit 0) .leaf))))) (nat_lit 16842753) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 16842768) (nat_lit 0) .leaf) (nat_lit 16842784) (nat_lit 0) (.node .leaf (nat_lit
  16843008) (nat_lit 0) .leaf)) (nat_lit 16843009) (nat_lit 0) (.node (.node .leaf (nat_lit
  16843024) (nat_lit 0) .leaf) (nat_lit 16843264) (nat_lit 0) (.node .leaf (nat_lit 16846849)
  (nat_lit 0) .leaf))) (nat_lit 16846864) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  16847104) (nat_lit 0) .leaf) (nat_lit 16908289) (nat_lit 0) (.node .leaf (nat_lit 16908304)
  (nat_lit 0) .leaf)) (nat_lit 16908544) (nat_lit 0) (.node (.node .leaf (nat_lit 17825793)
  (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0) .leaf))) (nat_lit 17825824) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0)
  (.node .leaf (nat_lit 17826064) (nat_lit 0) .leaf)) (nat_lit 17826304) (nat_lit 0) (.node (.node
  .leaf (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829889) (nat_lit 0) (.node .leaf (nat_lit
  17829904) (nat_lit 0) .leaf))) (nat_lit 17830144) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0) (.node .leaf (nat_lit
  17891344) (nat_lit 0) .leaf)) (nat_lit 17891584) (nat_lit 0) (.node (.node .leaf (nat_lit
  17895424) (nat_lit 0) .leaf) (nat_lit 17956864) (nat_lit 0) .leaf)))) (nat_lit 18874369)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 18874384) (nat_lit 0) .leaf)
  (nat_lit 18874624) (nat_lit 0) (.node .leaf (nat_lit 18878464) (nat_lit 0) .leaf)) (nat_lit
  18939904) (nat_lit 0) (.node (.node .leaf (nat_lit 33554433) (nat_lit 0) .leaf) (nat_lit
  33554448) (nat_lit 0) (.node .leaf (nat_lit 33554464) (nat_lit 0) .leaf))) (nat_lit 33554688)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf) (nat_lit 33554704)
  (nat_lit 0) (.node .leaf (nat_lit 33554944) (nat_lit 0) .leaf)) (nat_lit 33558529) (nat_lit 0)
  (.node (.node .leaf (nat_lit 33558544) (nat_lit 0) .leaf) (nat_lit 33558784) (nat_lit 0)
  .leaf))) (nat_lit 33619969) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 33619984)
  (nat_lit 0) .leaf) (nat_lit 33620224) (nat_lit 0) (.node .leaf (nat_lit 34603008) (nat_lit 0)
  .leaf)) (nat_lit 34603009) (nat_lit 0) (.node (.node .leaf (nat_lit 34603024) (nat_lit 0) .leaf)
  (nat_lit 34603264) (nat_lit 0) .leaf)) (nat_lit 34607104) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 34668544) (nat_lit 0) .leaf) (nat_lit 35651584) (nat_lit 0) (.node .leaf (nat_lit
  50331649) (nat_lit 0) .leaf)) (nat_lit 50331664) (nat_lit 0) (.node (.node .leaf (nat_lit
  50331904) (nat_lit 0) .leaf) (nat_lit 51380224) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E18 : List (List ℕ) := (keysK tE18).map (digsK 7)
/-- The rows of the class 18, with the losses. -/
def U18 : List (List ℤ) := [[-2, -1, -1, -2, 0, 0, 4], [-2, -1, 0, 0, 0, 0, 2], [0, 0, 0, -1, 0,
  0, 1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 0, 1, 1, 0, 1, -1, 1], [0, 0, 1, 1, 1, 0, -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1,
  0, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3,
  1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0,
  0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 18. -/
def S18 : List (List ℤ × List (List ℤ)) := [([-2, -1, -1, -2, 0, 0, 4], [[0, 0, 0, 2, 0, 0, 1],
  [0, 0, 0, 2, 0, 2, 1], [0, 0, 0, 2, 2, 0,
  1], [2, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 2, 1], [2, 0, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 0, 1,
  -2, 1], [[0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 0, 2, 2, 1], [0, 0, 2, 0, 0, 0, 1], [0, 0, 2, 0, 2, 0,
  1], [0, 2, 0, 0, 0, 0, 1], [0, 2, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 2, 0, 0,
  2, 1], [0, 2, 0, 0, 0, 2, 1]]), ([0, 0, 1, 1, 1, 1, -2, 1], [[0, 1, 0, 0, 1, 1, 1], [0, 2, 0, 1,
  0, 1, 1], [0, 2, 0, 1, 1, 0, 1], [0, 2, 2, 0, 0, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 2, 0, 0,
  0, 1]]), ([-2, -1, 0, 0, 0, 0, 2], [[1, 0, 0, 0, 1, 2, 1], [1, 0, 0, 0, 2, 1, 1], [1, 0, 0, 1,
  0, 1, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 0, 1, 2, 0, 1], [1, 0, 1, 0, 0,
  1, 1], [1, 0, 1, 0, 0, 2, 1], [1, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 2, 0, 1], [1, 0, 2, 0, 0, 1,
  1], [1, 0, 2, 0, 1, 0, 1]]), ([0, 0, 1, 1, 0, 1, -1, 1], [[0, 1, 0, 0, 2, 1, 1], [0, 1, 0, 1, 1,
  0, 1], [0, 1, 0, 1, 2, 0, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 2, 0, 1], [0, 2, 0, 0, 1, 1,
  1], [0, 2, 1, 0, 1, 0, 1]]), ([0, 0, 1, 1, 1, 0, -1, 1], [[0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 1, 0,
  1, 1], [0, 1, 0, 1, 0, 2, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 0, 2, 1], [0, 2, 1, 0, 0, 1,
  1]]), ([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 2, 0, 1, 1], [0, 0, 0, 2, 1,
  0, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 2, 0, 0, 1, 1], [0, 0, 2, 0, 1, 0, 1], [0, 0, 2, 1, 0, 0,
  1], [0, 0, 3, 0, 0, 0, 1], [0, 1, 1, 1, 0, 0, 1], [0, 1, 2, 0, 0, 0, 1], [0, 2, 0, 3, 0, 1, 2],
  [0, 2, 0, 3, 1, 0, 2]]), ([1, 1, 0, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 2, 1,
  1], [0, 0, 1, 1, 0, 1, 1], [0, 0, 1, 1, 0, 2, 1], [0, 0, 1, 1, 1, 0, 1], [0, 0, 1, 1, 2, 0, 1],
  [0, 0, 2, 1, 0, 1, 1], [0, 0, 2, 1, 1, 0, 1], [0, 1, 3, 0, 0, 0, 1]]), ([0, 0, 0, -1, 0, 0, 1],
  []), ([0, 0, 0, 0, 1, 1, -1, 1], [[0, 1, 2, 0, 0, 1, 1], [0, 1, 2, 0, 1, 0, 1]])]
theorem ok18 : FacetFamily.Ok 6 (A18.map fun a => (a, 1)) U18 ![15, 27, 31, 24, 39, 39] 47 4 S18 :=
  by decide +kernel
/-- The facet family of the class 18. -/
noncomputable def F18 : FacetFamily 6 := FacetFamily.ofCheck (A18.map fun a => (a, 1)) U18 _ _ 4
  S18 ok18
/-- The packed raises of the exponents. -/
def As18 : List ℕ := [(nat_lit 296305330352307568897), (nat_lit 19604169246664294674), (nat_lit
  38050914493168353537), (nat_lit 297458253029458379008), (nat_lit 20757091923815104785), (nat_lit
  295224466442007085056), (nat_lit 18523305336363810833), (nat_lit 36970050582867869696), (nat_lit
  1229482767010562081), (nat_lit 19676228013514620944), (nat_lit 2382405444161372192), (nat_lit
  296309835120183873793), (nat_lit 19608674014540599570), (nat_lit 295228971209883389952),
  (nat_lit 18527810104240115729), (nat_lit 1233987534886866977), (nat_lit 296301108163231416577),
  (nat_lit 19599947057588142354), (nat_lit 38046692304092201217), (nat_lit 297454030840382226688),
  (nat_lit 20752869734738952465), (nat_lit 295220244252930932736), (nat_lit 18519083147287658513),
  (nat_lit 36965828393791717376), (nat_lit 1225260577934409761), (nat_lit 19672005824438468624),
  (nat_lit 2378183255085219872), (nat_lit 295152690253956911362), (nat_lit 18451529148313637139),
  (nat_lit 36898274394817696002), (nat_lit 296305612931107721473), (nat_lit 19604451825464447250),
  (nat_lit 76842668659904546), (nat_lit 295224749020807237632), (nat_lit 18523587915163963409),
  (nat_lit 1229765345810714657), (nat_lit 295157195021833216258), (nat_lit 18456033916189942035),
  (nat_lit 81347436536209442), (nat_lit 296301390742031569153), (nat_lit 19600229636388294930),
  (nat_lit 295220526831731085312), (nat_lit 18519365726087811089), (nat_lit 1225543156734562337),
  (nat_lit 295152972832757063938), (nat_lit 18451811727113789715), (nat_lit 77125247460057122)]
/-- The packed raises of all exponents. -/
def Es18 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 296305330352307568897)), ((nat_lit 0), (nat_lit
  19604169246664294674)),
  ((nat_lit 0), (nat_lit 38050914493168353537)), ((nat_lit 0), (nat_lit 297458253029458379008)),
  ((nat_lit 0), (nat_lit 20757091923815104785)), ((nat_lit 0), (nat_lit 295224466442007085056)),
  ((nat_lit 0), (nat_lit 18523305336363810833)), ((nat_lit 0), (nat_lit 36970050582867869696)),
  ((nat_lit 0), (nat_lit 1229482767010562081)), ((nat_lit 0), (nat_lit 19676228013514620944)),
  ((nat_lit 0), (nat_lit 2382405444161372192)), ((nat_lit 0), (nat_lit 296309835120183873793)),
  ((nat_lit 0), (nat_lit 19608674014540599570)), ((nat_lit 0), (nat_lit 295228971209883389952)),
  ((nat_lit 0), (nat_lit 18527810104240115729)), ((nat_lit 0), (nat_lit 1233987534886866977)),
  ((nat_lit 0), (nat_lit 296301108163231416577)), ((nat_lit 0), (nat_lit 19599947057588142354)),
  ((nat_lit 0), (nat_lit 38046692304092201217)), ((nat_lit 0), (nat_lit 297454030840382226688)),
  ((nat_lit 0), (nat_lit 20752869734738952465)), ((nat_lit 0), (nat_lit 295220244252930932736)),
  ((nat_lit 0), (nat_lit 18519083147287658513)), ((nat_lit 0), (nat_lit 36965828393791717376)),
  ((nat_lit 0), (nat_lit 1225260577934409761)), ((nat_lit 0), (nat_lit 19672005824438468624)),
  ((nat_lit 0), (nat_lit 2378183255085219872)), ((nat_lit 0), (nat_lit 295152690253956911362)),
  ((nat_lit 0), (nat_lit 18451529148313637139)), ((nat_lit 0), (nat_lit 36898274394817696002)),
  ((nat_lit 0), (nat_lit 296305612931107721473)), ((nat_lit 0), (nat_lit 19604451825464447250)),
  ((nat_lit 0), (nat_lit 76842668659904546)), ((nat_lit 0), (nat_lit 295224749020807237632)),
  ((nat_lit 0), (nat_lit 18523587915163963409)), ((nat_lit 0), (nat_lit 1229765345810714657)),
  ((nat_lit 0), (nat_lit 295157195021833216258)), ((nat_lit 0), (nat_lit 18456033916189942035)),
  ((nat_lit 0), (nat_lit 81347436536209442)), ((nat_lit 0), (nat_lit 296301390742031569153)),
  ((nat_lit 0), (nat_lit 19600229636388294930)), ((nat_lit 0), (nat_lit 295220526831731085312)),
  ((nat_lit 0), (nat_lit 18519365726087811089)), ((nat_lit 0), (nat_lit 1225543156734562337)),
  ((nat_lit 0), (nat_lit 295152972832757063938)), ((nat_lit 0), (nat_lit 18451811727113789715)),
  ((nat_lit 0), (nat_lit 77125247460057122)), ((nat_lit 16777216), (nat_lit
  296300826757243666689)), ((nat_lit 16777216), (nat_lit 19599665651600392466)), ((nat_lit
  16777216), (nat_lit 38046410898104451329)), ((nat_lit 16777216), (nat_lit
  297453749434394476800)), ((nat_lit 16777216), (nat_lit 20752588328751202577)), ((nat_lit
  16777216), (nat_lit 295219962846943182848)), ((nat_lit 16777216), (nat_lit
  18518801741299908625)), ((nat_lit 16777216), (nat_lit 36965546987803967488)), ((nat_lit
  16777216), (nat_lit 1224979171946659873)), ((nat_lit 16777216), (nat_lit 19671724418450718736)),
  ((nat_lit 16777216), (nat_lit 2377901849097469984)), ((nat_lit 16777216), (nat_lit
  295152408847969161474)), ((nat_lit 16777216), (nat_lit 18451247742325887251)), ((nat_lit
  16777216), (nat_lit 36897992988829946114)), ((nat_lit 16777216), (nat_lit 1157425172972638499)),
  ((nat_lit 16777216), (nat_lit 296305331525119971585)), ((nat_lit 16777216), (nat_lit
  19604170419476697362)), ((nat_lit 16777216), (nat_lit 2310347850123448610)), ((nat_lit
  16777216), (nat_lit 295224467614819487744)), ((nat_lit 16777216), (nat_lit
  18523306509176213521)), ((nat_lit 16777216), (nat_lit 1229483939822964769)), ((nat_lit
  16777216), (nat_lit 295156913615845466370)), ((nat_lit 16777216), (nat_lit
  18455752510202192147)), ((nat_lit 16777216), (nat_lit 1161929940848943395)), ((nat_lit
  16777216), (nat_lit 295148186658893009154)), ((nat_lit 16777216), (nat_lit
  18447025553249734931)), ((nat_lit 16777216), (nat_lit 36893770799753793794)), ((nat_lit
  16777216), (nat_lit 1153202983896486179)), ((nat_lit 16777216), (nat_lit
  296301109336043819265)), ((nat_lit 16777216), (nat_lit 19599948230400545042)), ((nat_lit
  16777216), (nat_lit 2306125661047296290)), ((nat_lit 16777216), (nat_lit 72339073596002338)),
  ((nat_lit 16777216), (nat_lit 295220245425743335424)), ((nat_lit 16777216), (nat_lit
  18519084320100061201)), ((nat_lit 16777216), (nat_lit 1225261750746812449)), ((nat_lit
  16777216), (nat_lit 4785074621980964)), ((nat_lit 16777216), (nat_lit 295152691426769314050)),
  ((nat_lit 16777216), (nat_lit 18451530321126039827)), ((nat_lit 16777216), (nat_lit
  1157707751772791075)), ((nat_lit 16777216), (nat_lit 76843841472307234)), ((nat_lit 16777216),
  (nat_lit 9289842498285860)), ((nat_lit 16777216), (nat_lit 295148469237693161730)), ((nat_lit
  16777216), (nat_lit 18447308132049887507)), ((nat_lit 16777216), (nat_lit 1153485562696638755)),
  ((nat_lit 16777216), (nat_lit 72621652396154914)), ((nat_lit 16777216), (nat_lit
  5067653422133540)), ((nat_lit 33554432), (nat_lit 295147905252905259266)), ((nat_lit 33554432),
  (nat_lit 18446744147261985043)), ((nat_lit 33554432), (nat_lit 36893489393766043906)), ((nat_lit
  33554432), (nat_lit 1152921577908736291)), ((nat_lit 33554432), (nat_lit
  296300827930056069377)), ((nat_lit 33554432), (nat_lit 19599666824412795154)), ((nat_lit
  33554432), (nat_lit 2305844255059546402)), ((nat_lit 33554432), (nat_lit
  295219964019755585536)), ((nat_lit 33554432), (nat_lit 18518802914112311313)), ((nat_lit
  33554432), (nat_lit 1224980344759062561)), ((nat_lit 33554432), (nat_lit
  295152410020781564162)), ((nat_lit 33554432), (nat_lit 18451248915138289939)), ((nat_lit
  33554432), (nat_lit 1157426345785041187)), ((nat_lit 33554432), (nat_lit 281479558078756)),
  ((nat_lit 33554432), (nat_lit 295148187831705411842)), ((nat_lit 33554432), (nat_lit
  18447026726062137619)), ((nat_lit 33554432), (nat_lit 1153204156708888867)), ((nat_lit
  33554432), (nat_lit 72340246408405026)), ((nat_lit 33554432), (nat_lit 4786247434383652)),
  ((nat_lit 33554432), (nat_lit 564058358231332)), ((nat_lit 50331648), (nat_lit
  295147906425717661954)), ((nat_lit 50331648), (nat_lit 18446745320074387731)), ((nat_lit
  50331648), (nat_lit 1152922750721138979)), ((nat_lit 50331648), (nat_lit 282652370481444))]
/-- The packed raises of the exponents of numerators. -/
def Et18 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 296300826757243666689)), ((nat_lit
  16777216), (nat_lit
  19599665651600392466)), ((nat_lit 16777216), (nat_lit 38046410898104451329)), ((nat_lit
  16777216), (nat_lit 297453749434394476800)), ((nat_lit 16777216), (nat_lit
  20752588328751202577)), ((nat_lit 16777216), (nat_lit 295219962846943182848)), ((nat_lit
  16777216), (nat_lit 18518801741299908625)), ((nat_lit 16777216), (nat_lit
  36965546987803967488)), ((nat_lit 16777216), (nat_lit 1224979171946659873)), ((nat_lit
  16777216), (nat_lit 19671724418450718736)), ((nat_lit 16777216), (nat_lit 2377901849097469984)),
  ((nat_lit 16777216), (nat_lit 295152408847969161474)), ((nat_lit 16777216), (nat_lit
  18451247742325887251)), ((nat_lit 16777216), (nat_lit 36897992988829946114)), ((nat_lit
  16777216), (nat_lit 1157425172972638499)), ((nat_lit 16777216), (nat_lit
  296305331525119971585)), ((nat_lit 16777216), (nat_lit 19604170419476697362)), ((nat_lit
  16777216), (nat_lit 2310347850123448610)), ((nat_lit 16777216), (nat_lit
  295224467614819487744)), ((nat_lit 16777216), (nat_lit 18523306509176213521)), ((nat_lit
  16777216), (nat_lit 1229483939822964769)), ((nat_lit 16777216), (nat_lit
  295156913615845466370)), ((nat_lit 16777216), (nat_lit 18455752510202192147)), ((nat_lit
  16777216), (nat_lit 1161929940848943395)), ((nat_lit 16777216), (nat_lit
  295148186658893009154)), ((nat_lit 16777216), (nat_lit 18447025553249734931)), ((nat_lit
  16777216), (nat_lit 36893770799753793794)), ((nat_lit 16777216), (nat_lit 1153202983896486179)),
  ((nat_lit 16777216), (nat_lit 296301109336043819265)), ((nat_lit 16777216), (nat_lit
  19599948230400545042)), ((nat_lit 16777216), (nat_lit 2306125661047296290)), ((nat_lit
  16777216), (nat_lit 72339073596002338)), ((nat_lit 16777216), (nat_lit 295220245425743335424)),
  ((nat_lit 16777216), (nat_lit 18519084320100061201)), ((nat_lit 16777216), (nat_lit
  1225261750746812449)), ((nat_lit 16777216), (nat_lit 4785074621980964)), ((nat_lit 16777216),
  (nat_lit 295152691426769314050)), ((nat_lit 16777216), (nat_lit 18451530321126039827)),
  ((nat_lit 16777216), (nat_lit 1157707751772791075)), ((nat_lit 16777216), (nat_lit
  76843841472307234)), ((nat_lit 16777216), (nat_lit 9289842498285860)), ((nat_lit 16777216),
  (nat_lit 295148469237693161730)), ((nat_lit 16777216), (nat_lit 18447308132049887507)),
  ((nat_lit 16777216), (nat_lit 1153485562696638755)), ((nat_lit 16777216), (nat_lit
  72621652396154914)), ((nat_lit 16777216), (nat_lit 5067653422133540)), ((nat_lit 33554432),
  (nat_lit 295147905252905259266)), ((nat_lit 33554432), (nat_lit 18446744147261985043)),
  ((nat_lit 33554432), (nat_lit 36893489393766043906)), ((nat_lit 33554432), (nat_lit
  1152921577908736291)), ((nat_lit 33554432), (nat_lit 296300827930056069377)), ((nat_lit
  33554432), (nat_lit 19599666824412795154)), ((nat_lit 33554432), (nat_lit 2305844255059546402)),
  ((nat_lit 33554432), (nat_lit 295219964019755585536)), ((nat_lit 33554432), (nat_lit
  18518802914112311313)), ((nat_lit 33554432), (nat_lit 1224980344759062561)), ((nat_lit
  33554432), (nat_lit 295152410020781564162)), ((nat_lit 33554432), (nat_lit
  18451248915138289939)), ((nat_lit 33554432), (nat_lit 1157426345785041187)), ((nat_lit
  33554432), (nat_lit 281479558078756)), ((nat_lit 33554432), (nat_lit 295148187831705411842)),
  ((nat_lit 33554432), (nat_lit 18447026726062137619)), ((nat_lit 33554432), (nat_lit
  1153204156708888867)), ((nat_lit 33554432), (nat_lit 72340246408405026)), ((nat_lit 33554432),
  (nat_lit 4786247434383652)), ((nat_lit 33554432), (nat_lit 564058358231332)), ((nat_lit
  50331648), (nat_lit 295147906425717661954)), ((nat_lit 50331648), (nat_lit
  18446745320074387731)), ((nat_lit 50331648), (nat_lit 1152922750721138979)), ((nat_lit
  50331648), (nat_lit 282652370481444))]
/-- The rows as pairs of natural numbers. -/
def V18 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 4)],
  [(nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C18 : Cols := ⟨[(nat_lit 1496577676626844586943767943818140831012169030039550), (nat_lit
  1461501637330901621398359949383301904150038576127), (nat_lit
  1427247692704663075733401457030807417102794751), (nat_lit
  1393796573611358621462650564973520724426750), (nat_lit
  1361128170878427760415260126280180301824), (nat_lit 1327931189222091321198613167268167680),
  (nat_lit 5188491428435029831745470955784196), (nat_lit 1268889750375080065623287398400)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 295147906352147333086), (nat_lit 18446745246504058863), (nat_lit
  1152922677150810111), (nat_lit 72058766850326270), (nat_lit 4504767876304896), (nat_lit
  282578800152576), (nat_lit 0), (nat_lit 1172812402688)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3444866879196), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleKey
