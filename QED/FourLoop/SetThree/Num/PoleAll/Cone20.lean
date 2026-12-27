/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 51 to 52 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 51: 6 lines -/

/-- The exponents of the class 51. -/
noncomputable def A51 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit 8449),
  (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit 65808), (nat_lit 65809), (nat_lit
  65824), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 73984), (nat_lit 131329),
  (nat_lit 131344), (nat_lit 135424), (nat_lit 1052673), (nat_lit 1052674), (nat_lit 1052688),
  (nat_lit 1052689), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052929), (nat_lit 1052944),
  (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114114),
  (nat_lit 1114128), (nat_lit 1114129), (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369),
  (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464),
  (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744),
  (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704),
  (nat_lit 2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 51 with the total power of the variables off the face, packed. -/
def tE51 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) (.node .leaf (nat_lit 4369)
  (nat_lit 0) .leaf)) (nat_lit 4384) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 8449)
  (nat_lit 0) .leaf) (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) (.node .leaf
  (nat_lit 65794) (nat_lit 0) .leaf))) (nat_lit 65808) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 65809) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 69888)
  (nat_lit 0) (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf)) (nat_lit 69904) (nat_lit 0) (.node
  (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) (.node .leaf
  (nat_lit 131344) (nat_lit 0) .leaf)))) (nat_lit 135424) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf) (nat_lit 1052674) (nat_lit 0) .leaf) (nat_lit
  1052688) (nat_lit 0) (.node .leaf (nat_lit 1052689) (nat_lit 0) .leaf)) (nat_lit 1052704)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf) (nat_lit 1052929) (nat_lit
  0) (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf))) (nat_lit 1056769) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf) (nat_lit 1057024) (nat_lit 0)
  .leaf) (nat_lit 1114113) (nat_lit 0) (.node .leaf (nat_lit 1114114) (nat_lit 0) .leaf)) (nat_lit
  1114128) (nat_lit 0) (.node (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf) (nat_lit 1114144)
  (nat_lit 0) (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf))))) (nat_lit 1114369) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit
  1118208) (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0) (.node .leaf (nat_lit 1118224)
  (nat_lit 0) .leaf)) (nat_lit 1118464) (nat_lit 0) (.node (.node .leaf (nat_lit 1122304) (nat_lit
  0) .leaf) (nat_lit 1179649) (nat_lit 0) (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf)))
  (nat_lit 1179904) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1183744) (nat_lit 0)
  .leaf) (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0) (.node .leaf (nat_lit
  2101504) (nat_lit 0) .leaf)) (nat_lit 2162689) (nat_lit 0) (.node (.node .leaf (nat_lit 2162704)
  (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) (.node .leaf (nat_lit 2166784) (nat_lit 0)
  .leaf)))) (nat_lit 16777473) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  16777474) (nat_lit 0) .leaf) (nat_lit 16777488) (nat_lit 0) .leaf) (nat_lit 16777489) (nat_lit
  0) (.node .leaf (nat_lit 16777504) (nat_lit 0) .leaf)) (nat_lit 16781313) (nat_lit 0) (.node
  (.node .leaf (nat_lit 16781314) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) (.node .leaf
  (nat_lit 16781329) (nat_lit 0) .leaf))) (nat_lit 16781344) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 16781568) (nat_lit 0) .leaf) (nat_lit 16781569) (nat_lit 0) .leaf)
  (nat_lit 16781584) (nat_lit 0) (.node .leaf (nat_lit 16785409) (nat_lit 0) .leaf)) (nat_lit
  16785424) (nat_lit 0) (.node (.node .leaf (nat_lit 16785664) (nat_lit 0) .leaf) (nat_lit
  16842753) (nat_lit 0) (.node .leaf (nat_lit 16842754) (nat_lit 0) .leaf)))))) (nat_lit 16842768)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16842769) (nat_lit
  0) .leaf) (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0) (.node .leaf
  (nat_lit 16843009) (nat_lit 0) .leaf)) (nat_lit 16843024) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit 16846849) (nat_lit 0) (.node .leaf (nat_lit
  16846864) (nat_lit 0) .leaf))) (nat_lit 16847104) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 16850944) (nat_lit 0) .leaf) (nat_lit 16908289) (nat_lit 0) .leaf) (nat_lit 16908304)
  (nat_lit 0) (.node .leaf (nat_lit 16908544) (nat_lit 0) .leaf)) (nat_lit 16912384) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17825793) (nat_lit 0) .leaf) (nat_lit 17825794) (nat_lit 0) (.node
  .leaf (nat_lit 17825808) (nat_lit 0) .leaf)))) (nat_lit 17825809) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 17825824) (nat_lit 0) .leaf) (nat_lit 17826048) (nat_lit 0)
  .leaf) (nat_lit 17826049) (nat_lit 0) (.node .leaf (nat_lit 17826064) (nat_lit 0) .leaf))
  (nat_lit 17829888) (nat_lit 0) (.node (.node .leaf (nat_lit 17829889) (nat_lit 0) .leaf)
  (nat_lit 17829904) (nat_lit 0) (.node .leaf (nat_lit 17830144) (nat_lit 0) .leaf))) (nat_lit
  17833984) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf)
  (nat_lit 17891329) (nat_lit 0) .leaf) (nat_lit 17891344) (nat_lit 0) (.node .leaf (nat_lit
  17891584) (nat_lit 0) .leaf)) (nat_lit 17895424) (nat_lit 0) (.node (.node .leaf (nat_lit
  17956864) (nat_lit 0) .leaf) (nat_lit 18874369) (nat_lit 0) (.node .leaf (nat_lit 18874384)
  (nat_lit 0) .leaf))))) (nat_lit 18874624) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit 0) .leaf) (nat_lit
  33554433) (nat_lit 0) (.node .leaf (nat_lit 33554434) (nat_lit 0) .leaf)) (nat_lit 33554448)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33554449) (nat_lit 0) .leaf) (nat_lit 33554464)
  (nat_lit 0) (.node .leaf (nat_lit 33554688) (nat_lit 0) .leaf))) (nat_lit 33554689) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 33554704) (nat_lit 0) .leaf) (nat_lit 33558528)
  (nat_lit 0) .leaf) (nat_lit 33558529) (nat_lit 0) (.node .leaf (nat_lit 33558544) (nat_lit 0)
  .leaf)) (nat_lit 33558784) (nat_lit 0) (.node (.node .leaf (nat_lit 33562624) (nat_lit 0) .leaf)
  (nat_lit 33619968) (nat_lit 0) (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf)))) (nat_lit
  33619984) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 33620224) (nat_lit 0)
  .leaf) (nat_lit 33624064) (nat_lit 0) .leaf) (nat_lit 33685504) (nat_lit 0) (.node .leaf
  (nat_lit 34603008) (nat_lit 0) .leaf)) (nat_lit 34603009) (nat_lit 0) (.node (.node .leaf
  (nat_lit 34603024) (nat_lit 0) .leaf) (nat_lit 34603264) (nat_lit 0) (.node .leaf (nat_lit
  34607104) (nat_lit 0) .leaf))) (nat_lit 34668544) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 35651584) (nat_lit 0) .leaf) (nat_lit 50331648) (nat_lit 0) .leaf) (nat_lit 50331649)
  (nat_lit 0) (.node .leaf (nat_lit 50331664) (nat_lit 0) .leaf)) (nat_lit 50331904) (nat_lit 0)
  (.node (.node .leaf (nat_lit 50335744) (nat_lit 0) .leaf) (nat_lit 50397184) (nat_lit 0) (.node
  .leaf (nat_lit 51380224) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E51 : List (List ℕ) := (keysK tE51).map (digsK 7)
/-- The rows of the class 51, with the losses. -/
def U51 : List (List ℤ) := [[0, 0, -1, 0, 0, 0, 1], [0, 0, 0, 1, 1, 0, -1, 1], [0, 0, 1, 0, 0, 1,
  -1, 1], [1, 1, 1, 0, 1,
  0, -1, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1,
  1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1,
  0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0,
  0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 51. -/
def S51 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 0, 1], [[0, 0, 1, 0, 0, 0, 1], [0,
  0, 1, 0, 0, 3, 1], [0, 0, 1, 0, 3, 0, 1],
  [0, 0, 1, 3, 0, 0, 1], [0, 3, 1, 0, 0, 0, 1], [3, 0, 1, 0, 0, 0, 1]]), ([0, 0, 1, 0, 0, 1, -1,
  1], [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 3, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 3, 0, 0, 0, 1, 1],
  [3, 0, 0, 0, 0, 1, 1]]), ([1, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 3,
  1], [0, 0, 0, 2, 1, 1, 1], [0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 3, 1], [0, 1, 0, 2, 0, 1, 1],
  [1, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 3, 1], [1, 0, 0, 2, 0, 1, 1]]), ([1, 1, 1, 0, 1, 1, -2,
  1], [[0, 0, 1, 0, 0, 1, 1], [0, 0, 1, 0, 1, 0, 1], [0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 2, 1, 0, 1],
  [0, 1, 1, 0, 0, 0, 1], [0, 1, 1, 2, 0, 0, 1], [1, 0, 1, 0, 0, 0, 1], [1, 0, 1, 2, 0, 0, 1]]),
  ([1, 1, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 2, 1,
  1], [0, 1, 0, 0, 2, 1, 1], [1, 0, 0, 0, 2, 1, 1]]), ([1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 1, 0, 2,
  1, 1], [0, 0, 1, 1, 1, 0, 1], [0, 0, 1, 1, 2, 0, 1], [0, 1, 1, 0, 2, 0, 1], [1, 0, 1, 0, 2, 0,
  1]]), ([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 1, 0, 0, 2, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 1, 0,
  1, 1], [0, 1, 0, 0, 0, 2, 1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 1, 0, 1, 0,
  1], [0, 1, 1, 1, 0, 0, 1], [0, 2, 0, 0, 0, 1, 1], [0, 2, 1, 0, 0, 0, 1], [1, 0, 0, 0, 0, 2, 1],
  [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 1, 0, 1, 0, 1], [1, 0, 1, 1, 0, 0, 1], [2,
  0, 0, 0, 0, 1, 1], [2, 0, 1, 0, 0, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 1, 0, 1, 2, 1],
  [0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 1, 0, 2, 1], [0, 1, 1, 0, 0, 1, 1], [0,
  1, 1, 0, 0, 2, 1], [0, 2, 0, 0, 0, 2, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0,
  1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 2, 1], [2, 0, 0, 0, 0, 2, 1]]), ([0, 0, 0, 1, 1, 0, -1, 1], [[0,
  2, 0, 0, 1, 1, 1], [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 0, 1, 0, 1], [0, 2, 1, 1, 0, 0, 1], [2, 0,
  0, 0, 1, 1, 1], [2, 0, 0, 1, 0, 1, 1], [2, 0, 1, 0, 1, 0, 1], [2, 0, 1, 1, 0, 0, 1]])]
theorem ok51 : FacetFamily.Ok 6 (A51.map fun a => (a, 1)) U51 ![26, 26, 30, 40, 40, 42] 54 4 S51 :=
  by decide +kernel
/-- The facet family of the class 51. -/
noncomputable def F51 : FacetFamily 6 := FacetFamily.ofCheck (A51.map fun a => (a, 1)) U51 _ _ 4
  S51 ok51
/-- The packed raises of the exponents. -/
def As51 : List ℕ := [(nat_lit 72356661487996928), (nat_lit 144414260107223040), (nat_lit
  4802667077439488), (nat_lit
  76860265696665600), (nat_lit 9306271286108160), (nat_lit 72374258255269904), (nat_lit
  4820263844712464), (nat_lit 72340168795824128), (nat_lit 144397767415050240), (nat_lit
  4786174385266688), (nat_lit 76843773004492800), (nat_lit 9289778593935360), (nat_lit
  300166943870992), (nat_lit 72357765563097104), (nat_lit 4803771152539664), (nat_lit
  317763711143968), (nat_lit 72341272870924304), (nat_lit 4787278460366864), (nat_lit
  301271018971168), (nat_lit 1224996690848645121), (nat_lit 1297054289467871233), (nat_lit
  1157442696438087681), (nat_lit 1229500295057313793), (nat_lit 1161946300646756353), (nat_lit
  1153220571787428096), (nat_lit 1225278170406654208), (nat_lit 1157724175996096768), (nat_lit
  1225014287615918097), (nat_lit 1157460293205360657), (nat_lit 1153238168554701072), (nat_lit
  1224980198156472321), (nat_lit 1297037796775698433), (nat_lit 1157426203745914881), (nat_lit
  1229483802365140993), (nat_lit 1161929807954583553), (nat_lit 1153204079095255296), (nat_lit
  1225261677714481408), (nat_lit 1157707683303923968), (nat_lit 1152940196304519185), (nat_lit
  1224997794923745297), (nat_lit 1157443800513187857), (nat_lit 1153221675862528272), (nat_lit
  1152957793071792161), (nat_lit 1224981302231572497), (nat_lit 1157427307821015057), (nat_lit
  1153205183170355472), (nat_lit 1152941300379619361), (nat_lit 2377918199767302401), (nat_lit
  2310364205356744961), (nat_lit 2306142080706085376), (nat_lit 2377901707075129601), (nat_lit
  2310347712664572161), (nat_lit 2306125588013912576), (nat_lit 2305861705223176465)]
/-- The packed raises of all exponents. -/
def Es51 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 72356661487996928)), ((nat_lit 0), (nat_lit
  144414260107223040)),
  ((nat_lit 0), (nat_lit 4802667077439488)), ((nat_lit 0), (nat_lit 76860265696665600)), ((nat_lit
  0), (nat_lit 9306271286108160)), ((nat_lit 0), (nat_lit 72374258255269904)), ((nat_lit 0),
  (nat_lit 4820263844712464)), ((nat_lit 0), (nat_lit 72340168795824128)), ((nat_lit 0), (nat_lit
  144397767415050240)), ((nat_lit 0), (nat_lit 4786174385266688)), ((nat_lit 0), (nat_lit
  76843773004492800)), ((nat_lit 0), (nat_lit 9289778593935360)), ((nat_lit 0), (nat_lit
  300166943870992)), ((nat_lit 0), (nat_lit 72357765563097104)), ((nat_lit 0), (nat_lit
  4803771152539664)), ((nat_lit 0), (nat_lit 317763711143968)), ((nat_lit 0), (nat_lit
  72341272870924304)), ((nat_lit 0), (nat_lit 4787278460366864)), ((nat_lit 0), (nat_lit
  301271018971168)), ((nat_lit 0), (nat_lit 1224996690848645121)), ((nat_lit 0), (nat_lit
  1297054289467871233)), ((nat_lit 0), (nat_lit 1157442696438087681)), ((nat_lit 0), (nat_lit
  1229500295057313793)), ((nat_lit 0), (nat_lit 1161946300646756353)), ((nat_lit 0), (nat_lit
  1153220571787428096)), ((nat_lit 0), (nat_lit 1225278170406654208)), ((nat_lit 0), (nat_lit
  1157724175996096768)), ((nat_lit 0), (nat_lit 1225014287615918097)), ((nat_lit 0), (nat_lit
  1157460293205360657)), ((nat_lit 0), (nat_lit 1153238168554701072)), ((nat_lit 0), (nat_lit
  1224980198156472321)), ((nat_lit 0), (nat_lit 1297037796775698433)), ((nat_lit 0), (nat_lit
  1157426203745914881)), ((nat_lit 0), (nat_lit 1229483802365140993)), ((nat_lit 0), (nat_lit
  1161929807954583553)), ((nat_lit 0), (nat_lit 1153204079095255296)), ((nat_lit 0), (nat_lit
  1225261677714481408)), ((nat_lit 0), (nat_lit 1157707683303923968)), ((nat_lit 0), (nat_lit
  1152940196304519185)), ((nat_lit 0), (nat_lit 1224997794923745297)), ((nat_lit 0), (nat_lit
  1157443800513187857)), ((nat_lit 0), (nat_lit 1153221675862528272)), ((nat_lit 0), (nat_lit
  1152957793071792161)), ((nat_lit 0), (nat_lit 1224981302231572497)), ((nat_lit 0), (nat_lit
  1157427307821015057)), ((nat_lit 0), (nat_lit 1153205183170355472)), ((nat_lit 0), (nat_lit
  1152941300379619361)), ((nat_lit 0), (nat_lit 2377918199767302401)), ((nat_lit 0), (nat_lit
  2310364205356744961)), ((nat_lit 0), (nat_lit 2306142080706085376)), ((nat_lit 0), (nat_lit
  2377901707075129601)), ((nat_lit 0), (nat_lit 2310347712664572161)), ((nat_lit 0), (nat_lit
  2306125588013912576)), ((nat_lit 0), (nat_lit 2305861705223176465)), ((nat_lit 16777216),
  (nat_lit 72339069302022400)), ((nat_lit 16777216), (nat_lit 144396667921248512)), ((nat_lit
  16777216), (nat_lit 4785074891464960)), ((nat_lit 16777216), (nat_lit 76842673510691072)),
  ((nat_lit 16777216), (nat_lit 9288679100133632)), ((nat_lit 16777216), (nat_lit
  72075186511286289)), ((nat_lit 16777216), (nat_lit 144132785130512401)), ((nat_lit 16777216),
  (nat_lit 4521192100728849)), ((nat_lit 16777216), (nat_lit 76578790719954961)), ((nat_lit
  16777216), (nat_lit 9024796309397521)), ((nat_lit 16777216), (nat_lit 299067450069264)),
  ((nat_lit 16777216), (nat_lit 72356666069295376)), ((nat_lit 16777216), (nat_lit
  4802671658737936)), ((nat_lit 16777216), (nat_lit 72092783278559265)), ((nat_lit 16777216),
  (nat_lit 4538788868001825)), ((nat_lit 16777216), (nat_lit 316664217342240)), ((nat_lit
  16777216), (nat_lit 72058693819113489)), ((nat_lit 16777216), (nat_lit 144116292438339601)),
  ((nat_lit 16777216), (nat_lit 4504699408556049)), ((nat_lit 16777216), (nat_lit
  76562298027782161)), ((nat_lit 16777216), (nat_lit 9008303617224721)), ((nat_lit 16777216),
  (nat_lit 282574757896464)), ((nat_lit 16777216), (nat_lit 72340173377122576)), ((nat_lit
  16777216), (nat_lit 4786178966565136)), ((nat_lit 16777216), (nat_lit 18691967160353)),
  ((nat_lit 16777216), (nat_lit 72076290586386465)), ((nat_lit 16777216), (nat_lit
  4522296175829025)), ((nat_lit 16777216), (nat_lit 300171525169440)), ((nat_lit 16777216),
  (nat_lit 36288734433329)), ((nat_lit 16777216), (nat_lit 72059797894213665)), ((nat_lit
  16777216), (nat_lit 4505803483656225)), ((nat_lit 16777216), (nat_lit 283678832996640)),
  ((nat_lit 16777216), (nat_lit 19796042260529)), ((nat_lit 16777216), (nat_lit
  1224979098662670593)), ((nat_lit 16777216), (nat_lit 1297036697281896705)), ((nat_lit 16777216),
  (nat_lit 1157425104252113153)), ((nat_lit 16777216), (nat_lit 1229482702871339265)), ((nat_lit
  16777216), (nat_lit 1161928708460781825)), ((nat_lit 16777216), (nat_lit 1153202979601453568)),
  ((nat_lit 16777216), (nat_lit 1225260578220679680)), ((nat_lit 16777216), (nat_lit
  1157706583810122240)), ((nat_lit 16777216), (nat_lit 1152939096810717457)), ((nat_lit 16777216),
  (nat_lit 1224996695429943569)), ((nat_lit 16777216), (nat_lit 1157442701019386129)), ((nat_lit
  16777216), (nat_lit 1153220576368726544)), ((nat_lit 16777216), (nat_lit 1152956693577990433)),
  ((nat_lit 16777216), (nat_lit 1152922604118544657)), ((nat_lit 16777216), (nat_lit
  1224980202737770769)), ((nat_lit 16777216), (nat_lit 1157426208327213329)), ((nat_lit 16777216),
  (nat_lit 1153204083676553744)), ((nat_lit 16777216), (nat_lit 1152940200885817633)), ((nat_lit
  16777216), (nat_lit 1152923708193644833)), ((nat_lit 16777216), (nat_lit 2377900607581327873)),
  ((nat_lit 16777216), (nat_lit 2310346613170770433)), ((nat_lit 16777216), (nat_lit
  2306124488520110848)), ((nat_lit 16777216), (nat_lit 2305860605729374737)), ((nat_lit 16777216),
  (nat_lit 2305844113037201937)), ((nat_lit 33554432), (nat_lit 72057594325311761)), ((nat_lit
  33554432), (nat_lit 144115192944537873)), ((nat_lit 33554432), (nat_lit 4503599914754321)),
  ((nat_lit 33554432), (nat_lit 76561198533980433)), ((nat_lit 33554432), (nat_lit
  9007204123422993)), ((nat_lit 33554432), (nat_lit 281475264094736)), ((nat_lit 33554432),
  (nat_lit 72339073883320848)), ((nat_lit 33554432), (nat_lit 4785079472763408)), ((nat_lit
  33554432), (nat_lit 17592473358625)), ((nat_lit 33554432), (nat_lit 72075191092584737)),
  ((nat_lit 33554432), (nat_lit 4521196682027297)), ((nat_lit 33554432), (nat_lit
  299072031367712)), ((nat_lit 33554432), (nat_lit 35189240631601)), ((nat_lit 33554432), (nat_lit
  1099781185825)), ((nat_lit 33554432), (nat_lit 72058698400411937)), ((nat_lit 33554432),
  (nat_lit 4504703989854497)), ((nat_lit 33554432), (nat_lit 282579339194912)), ((nat_lit
  33554432), (nat_lit 18696548458801)), ((nat_lit 33554432), (nat_lit 2203856286001)), ((nat_lit
  33554432), (nat_lit 1152921504624742929)), ((nat_lit 33554432), (nat_lit 1224979103243969041)),
  ((nat_lit 33554432), (nat_lit 1157425108833411601)), ((nat_lit 33554432), (nat_lit
  1153202984182752016)), ((nat_lit 33554432), (nat_lit 1152939101392015905)), ((nat_lit 33554432),
  (nat_lit 1152922608699843105)), ((nat_lit 33554432), (nat_lit 2305843013543400209)), ((nat_lit
  50331648), (nat_lit 287384097)), ((nat_lit 50331648), (nat_lit 72057598906610209)), ((nat_lit
  50331648), (nat_lit 4503604496052769)), ((nat_lit 50331648), (nat_lit 281479845393184)),
  ((nat_lit 50331648), (nat_lit 17597054657073)), ((nat_lit 50331648), (nat_lit 1104362484273)),
  ((nat_lit 50331648), (nat_lit 1152921509206041377))]
/-- The packed raises of the exponents of numerators. -/
def Et51 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 72339069302022400)), ((nat_lit
  16777216), (nat_lit
  144396667921248512)), ((nat_lit 16777216), (nat_lit 4785074891464960)), ((nat_lit 16777216),
  (nat_lit 76842673510691072)), ((nat_lit 16777216), (nat_lit 9288679100133632)), ((nat_lit
  16777216), (nat_lit 72075186511286289)), ((nat_lit 16777216), (nat_lit 144132785130512401)),
  ((nat_lit 16777216), (nat_lit 4521192100728849)), ((nat_lit 16777216), (nat_lit
  76578790719954961)), ((nat_lit 16777216), (nat_lit 9024796309397521)), ((nat_lit 16777216),
  (nat_lit 299067450069264)), ((nat_lit 16777216), (nat_lit 72356666069295376)), ((nat_lit
  16777216), (nat_lit 4802671658737936)), ((nat_lit 16777216), (nat_lit 72092783278559265)),
  ((nat_lit 16777216), (nat_lit 4538788868001825)), ((nat_lit 16777216), (nat_lit
  316664217342240)), ((nat_lit 16777216), (nat_lit 72058693819113489)), ((nat_lit 16777216),
  (nat_lit 144116292438339601)), ((nat_lit 16777216), (nat_lit 4504699408556049)), ((nat_lit
  16777216), (nat_lit 76562298027782161)), ((nat_lit 16777216), (nat_lit 9008303617224721)),
  ((nat_lit 16777216), (nat_lit 282574757896464)), ((nat_lit 16777216), (nat_lit
  72340173377122576)), ((nat_lit 16777216), (nat_lit 4786178966565136)), ((nat_lit 16777216),
  (nat_lit 18691967160353)), ((nat_lit 16777216), (nat_lit 72076290586386465)), ((nat_lit
  16777216), (nat_lit 4522296175829025)), ((nat_lit 16777216), (nat_lit 300171525169440)),
  ((nat_lit 16777216), (nat_lit 36288734433329)), ((nat_lit 16777216), (nat_lit
  72059797894213665)), ((nat_lit 16777216), (nat_lit 4505803483656225)), ((nat_lit 16777216),
  (nat_lit 283678832996640)), ((nat_lit 16777216), (nat_lit 19796042260529)), ((nat_lit 16777216),
  (nat_lit 1224979098662670593)), ((nat_lit 16777216), (nat_lit 1297036697281896705)), ((nat_lit
  16777216), (nat_lit 1157425104252113153)), ((nat_lit 16777216), (nat_lit 1229482702871339265)),
  ((nat_lit 16777216), (nat_lit 1161928708460781825)), ((nat_lit 16777216), (nat_lit
  1153202979601453568)), ((nat_lit 16777216), (nat_lit 1225260578220679680)), ((nat_lit 16777216),
  (nat_lit 1157706583810122240)), ((nat_lit 16777216), (nat_lit 1152939096810717457)), ((nat_lit
  16777216), (nat_lit 1224996695429943569)), ((nat_lit 16777216), (nat_lit 1157442701019386129)),
  ((nat_lit 16777216), (nat_lit 1153220576368726544)), ((nat_lit 16777216), (nat_lit
  1152956693577990433)), ((nat_lit 16777216), (nat_lit 1152922604118544657)), ((nat_lit 16777216),
  (nat_lit 1224980202737770769)), ((nat_lit 16777216), (nat_lit 1157426208327213329)), ((nat_lit
  16777216), (nat_lit 1153204083676553744)), ((nat_lit 16777216), (nat_lit 1152940200885817633)),
  ((nat_lit 16777216), (nat_lit 1152923708193644833)), ((nat_lit 16777216), (nat_lit
  2377900607581327873)), ((nat_lit 16777216), (nat_lit 2310346613170770433)), ((nat_lit 16777216),
  (nat_lit 2306124488520110848)), ((nat_lit 16777216), (nat_lit 2305860605729374737)), ((nat_lit
  16777216), (nat_lit 2305844113037201937)), ((nat_lit 33554432), (nat_lit 72057594325311761)),
  ((nat_lit 33554432), (nat_lit 144115192944537873)), ((nat_lit 33554432), (nat_lit
  4503599914754321)), ((nat_lit 33554432), (nat_lit 76561198533980433)), ((nat_lit 33554432),
  (nat_lit 9007204123422993)), ((nat_lit 33554432), (nat_lit 281475264094736)), ((nat_lit
  33554432), (nat_lit 72339073883320848)), ((nat_lit 33554432), (nat_lit 4785079472763408)),
  ((nat_lit 33554432), (nat_lit 17592473358625)), ((nat_lit 33554432), (nat_lit
  72075191092584737)), ((nat_lit 33554432), (nat_lit 4521196682027297)), ((nat_lit 33554432),
  (nat_lit 299072031367712)), ((nat_lit 33554432), (nat_lit 35189240631601)), ((nat_lit 33554432),
  (nat_lit 1099781185825)), ((nat_lit 33554432), (nat_lit 72058698400411937)), ((nat_lit
  33554432), (nat_lit 4504703989854497)), ((nat_lit 33554432), (nat_lit 282579339194912)),
  ((nat_lit 33554432), (nat_lit 18696548458801)), ((nat_lit 33554432), (nat_lit 2203856286001)),
  ((nat_lit 33554432), (nat_lit 1152921504624742929)), ((nat_lit 33554432), (nat_lit
  1224979103243969041)), ((nat_lit 33554432), (nat_lit 1157425108833411601)), ((nat_lit 33554432),
  (nat_lit 1153202984182752016)), ((nat_lit 33554432), (nat_lit 1152939101392015905)), ((nat_lit
  33554432), (nat_lit 1152922608699843105)), ((nat_lit 33554432), (nat_lit 2305843013543400209)),
  ((nat_lit 50331648), (nat_lit 287384097)), ((nat_lit 50331648), (nat_lit 72057598906610209)),
  ((nat_lit 50331648), (nat_lit 4503604496052769)), ((nat_lit 50331648), (nat_lit
  281479845393184)), ((nat_lit 50331648), (nat_lit 17597054657073)), ((nat_lit 50331648), (nat_lit
  1104362484273)), ((nat_lit 50331648), (nat_lit 1152921509206041377))]
/-- The rows as pairs of natural numbers. -/
def V51 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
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
def C51 : Cols := ⟨[(nat_lit 1393796574908162709616050671944099380068352), (nat_lit
  1361129467682517123921778333303858790400), (nat_lit 1329227994548185941183710637067337727),
  (nat_lit 1298072977903775187035100282881024), (nat_lit 1266413870295355257668975461376),
  (nat_lit 1427247692705959879821554857136652094777851904), (nat_lit
  4948131016192464668031187969), (nat_lit 1210107565283851686118400)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  72057598619226112), (nat_lit 4503604208668672), (nat_lit 281479558009087), (nat_lit
  17596767272976), (nat_lit 1104075100176), (nat_lit 1152921508918657280), (nat_lit 0), (nat_lit
  4581298448)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 13456511247), (nat_lit 0)]⟩
/-! ### The class 52: 6 lines -/

/-- The exponents of the class 52. -/
noncomputable def A52 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65808), (nat_lit 65824),
  (nat_lit 66049), (nat_lit 66064), (nat_lit
  69633), (nat_lit 69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904),
  (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 131329), (nat_lit
  131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424), (nat_lit 1048833), (nat_lit
  1048848), (nat_lit 1048864), (nat_lit 1049089), (nat_lit 1049104), (nat_lit 1052673), (nat_lit
  1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit
  1053184), (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit
  1114128), (nat_lit 1114144), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1118208), (nat_lit
  1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649), (nat_lit
  1179664), (nat_lit 1183744), (nat_lit 2097409), (nat_lit 2097424), (nat_lit 2101249), (nat_lit
  2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2166784)].map (digsK
  6)
/-- The exponents of the class 52 with the total power of the variables off the face, packed. -/
def tE52 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) (.node .leaf (nat_lit 66049)
  (nat_lit 0) .leaf)) (nat_lit 66064) (nat_lit 0) (.node (.node .leaf (nat_lit 69633) (nat_lit 0)
  .leaf) (nat_lit 69648) (nat_lit 0) (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf))) (nat_lit
  69888) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit
  69904) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0) (.node .leaf (nat_lit 73729) (nat_lit 0)
  .leaf)) (nat_lit 73744) (nat_lit 0) (.node (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf)
  (nat_lit 131329) (nat_lit 0) (.node .leaf (nat_lit 131344) (nat_lit 0) .leaf)))) (nat_lit
  135169) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf)
  (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) (.node .leaf (nat_lit 1048848)
  (nat_lit 0) .leaf)) (nat_lit 1048864) (nat_lit 0) (.node (.node .leaf (nat_lit 1049089) (nat_lit
  0) .leaf) (nat_lit 1049104) (nat_lit 0) (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf)))
  (nat_lit 1052688) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1052704) (nat_lit 0)
  .leaf) (nat_lit 1052928) (nat_lit 0) .leaf) (nat_lit 1052929) (nat_lit 0) (.node .leaf (nat_lit
  1052944) (nat_lit 0) .leaf)) (nat_lit 1053184) (nat_lit 0) (.node (.node .leaf (nat_lit 1056769)
  (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) (.node .leaf (nat_lit 1057024) (nat_lit 0)
  .leaf))))) (nat_lit 1114113) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1114369)
  (nat_lit 0) (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf)) (nat_lit 1118208) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node
  .leaf (nat_lit 1118464) (nat_lit 0) .leaf))) (nat_lit 1122304) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit
  1183744) (nat_lit 0) (.node .leaf (nat_lit 2097409) (nat_lit 0) .leaf)) (nat_lit 2097424)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit
  0) (.node .leaf (nat_lit 2101504) (nat_lit 0) .leaf)))) (nat_lit 2162689) (nat_lit 0) (.node
  (.node (.node (.node (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit 2166784)
  (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) (.node .leaf (nat_lit 16777488) (nat_lit 0)
  .leaf)) (nat_lit 16777504) (nat_lit 0) (.node (.node .leaf (nat_lit 16777729) (nat_lit 0) .leaf)
  (nat_lit 16777744) (nat_lit 0) (.node .leaf (nat_lit 16781313) (nat_lit 0) .leaf))) (nat_lit
  16781328) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16781344) (nat_lit 0) .leaf)
  (nat_lit 16781568) (nat_lit 0) .leaf) (nat_lit 16781569) (nat_lit 0) (.node .leaf (nat_lit
  16781584) (nat_lit 0) .leaf)) (nat_lit 16781824) (nat_lit 0) (.node (.node .leaf (nat_lit
  16785409) (nat_lit 0) .leaf) (nat_lit 16785424) (nat_lit 0) (.node .leaf (nat_lit 16785664)
  (nat_lit 0) .leaf)))))) (nat_lit 16842753) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf) (nat_lit 16842784) (nat_lit 0) .leaf)
  (nat_lit 16843008) (nat_lit 0) (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf)) (nat_lit
  16843024) (nat_lit 0) (.node (.node .leaf (nat_lit 16843264) (nat_lit 0) .leaf) (nat_lit
  16846848) (nat_lit 0) (.node .leaf (nat_lit 16846849) (nat_lit 0) .leaf))) (nat_lit 16846864)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16847104) (nat_lit 0) .leaf) (nat_lit
  16850944) (nat_lit 0) .leaf) (nat_lit 16908289) (nat_lit 0) (.node .leaf (nat_lit 16908304)
  (nat_lit 0) .leaf)) (nat_lit 16908544) (nat_lit 0) (.node (.node .leaf (nat_lit 16912384)
  (nat_lit 0) .leaf) (nat_lit 17825793) (nat_lit 0) (.node .leaf (nat_lit 17825808) (nat_lit 0)
  .leaf)))) (nat_lit 17825824) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  17826048) (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit 17826064) (nat_lit
  0) (.node .leaf (nat_lit 17826304) (nat_lit 0) .leaf)) (nat_lit 17829888) (nat_lit 0) (.node
  (.node .leaf (nat_lit 17829889) (nat_lit 0) .leaf) (nat_lit 17829904) (nat_lit 0) (.node .leaf
  (nat_lit 17830144) (nat_lit 0) .leaf))) (nat_lit 17833984) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0) .leaf)
  (nat_lit 17891344) (nat_lit 0) (.node .leaf (nat_lit 17891584) (nat_lit 0) .leaf)) (nat_lit
  17895424) (nat_lit 0) (.node (.node .leaf (nat_lit 17956864) (nat_lit 0) .leaf) (nat_lit
  18874369) (nat_lit 0) (.node .leaf (nat_lit 18874384) (nat_lit 0) .leaf))))) (nat_lit 18874624)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 18878464) (nat_lit 0)
  .leaf) (nat_lit 18939904) (nat_lit 0) .leaf) (nat_lit 33554433) (nat_lit 0) (.node .leaf
  (nat_lit 33554448) (nat_lit 0) .leaf)) (nat_lit 33554464) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33554688) (nat_lit 0) .leaf) (nat_lit 33554689) (nat_lit 0) (.node .leaf (nat_lit
  33554704) (nat_lit 0) .leaf))) (nat_lit 33554944) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 33558528) (nat_lit 0) .leaf) (nat_lit 33558529) (nat_lit 0) .leaf) (nat_lit 33558544)
  (nat_lit 0) (.node .leaf (nat_lit 33558784) (nat_lit 0) .leaf)) (nat_lit 33562624) (nat_lit 0)
  (.node (.node .leaf (nat_lit 33619968) (nat_lit 0) .leaf) (nat_lit 33619969) (nat_lit 0) (.node
  .leaf (nat_lit 33619984) (nat_lit 0) .leaf)))) (nat_lit 33620224) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 33624064) (nat_lit 0) .leaf) (nat_lit 33685504) (nat_lit 0)
  .leaf) (nat_lit 34603008) (nat_lit 0) (.node .leaf (nat_lit 34603009) (nat_lit 0) .leaf))
  (nat_lit 34603024) (nat_lit 0) (.node (.node .leaf (nat_lit 34603264) (nat_lit 0) .leaf)
  (nat_lit 34607104) (nat_lit 0) (.node .leaf (nat_lit 34668544) (nat_lit 0) .leaf))) (nat_lit
  35651584) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 50331648) (nat_lit 0) .leaf)
  (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit 50331664) (nat_lit 0) (.node .leaf (nat_lit
  50331904) (nat_lit 0) .leaf)) (nat_lit 50335744) (nat_lit 0) (.node (.node .leaf (nat_lit
  50397184) (nat_lit 0) .leaf) (nat_lit 51380224) (nat_lit 0) (.node .leaf (nat_lit 67108864)
  (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E52 : List (List ℕ) := (keysK tE52).map (digsK 7)
/-- The rows of the class 52, with the losses. -/
def U52 : List (List ℤ) := [[-2, -1, 0, 0, 0, 0, 2], [0, 0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 1, 0, 1,
  -1, 1], [0, 0, 1, 1, 1,
  0, -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1, 1, 0, 0, 1, -1, 1], [1,
  1, 1, 0, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0,
  -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0,
  0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0,
  0, 0, 0]]
/-- The completeness of the rows of the class 52. -/
def S52 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 3, 1],
  [0, 0, 0, 0, 3, 0, 1], [0, 0, 0, 3, 0, 0,
  1], [0, 0, 3, 0, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1], [3, 0, 0, 0, 0, 0, 1]]), ([1, 1, 1, 0, 1, 1,
  -2, 1], [[0, 0, 0, 1, 0, 2, 1], [0, 0, 0, 1, 2, 0, 1], [0, 0, 0, 2, 0, 2, 1], [0, 0, 0, 2, 2, 0,
  1], [0, 0, 2, 1, 0, 0, 1], [0, 0, 2, 2, 0, 0, 1], [0, 2, 0, 1, 0, 0, 1], [0, 2, 0, 2, 0, 0, 1],
  [2, 0, 0, 1, 0, 0, 1], [2, 0, 0, 2, 0, 0, 1]]), ([1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 0, 1, 2,
  1], [0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 1, 0, 1], [0, 0, 2, 0, 1, 0, 1],
  [0, 0, 2, 0, 2, 0, 1], [0, 1, 0, 1, 1, 0, 1], [0, 2, 0, 0, 1, 0, 1], [0, 2, 0, 0, 2, 0, 1], [1,
  0, 0, 1, 1, 0, 1], [2, 0, 0, 0, 1, 0, 1], [2, 0, 0, 0, 2, 0, 1]]), ([1, 1, 1, 0, 0, 1, -1, 1],
  [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 1, 2, 0, 1], [0, 0, 1, 2, 1, 0, 1], [0,
  1, 0, 1, 2, 0, 1], [0, 1, 0, 2, 1, 0, 1], [1, 0, 0, 1, 2, 0, 1], [1, 0, 0, 2, 1, 0, 1]]), ([1,
  1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 0, 1, 3, 1], [0, 0, 1, 0, 0, 2, 1], [0, 0, 1, 0, 0, 3, 1], [0,
  0, 1, 1, 0, 1, 1], [0, 0, 1, 2, 0, 1, 1], [0, 1, 0, 0, 0, 2, 1], [0, 1, 0, 0, 0, 3, 1], [0, 1,
  0, 1, 0, 1, 1], [0, 1, 0, 2, 0, 1, 1], [1, 0, 0, 0, 0, 2, 1], [1, 0, 0, 0, 0, 3, 1], [1, 0, 0,
  1, 0, 1, 1], [1, 0, 0, 2, 0, 1, 1]]), ([-2, -1, 0, 0, 0, 0, 2], [[0, 2, 0, 0, 0, 1, 1], [0, 2,
  0, 0, 0, 2, 1], [0, 2, 1, 0, 0, 0, 1], [0, 2, 2, 0, 0, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0,
  0, 2, 1, 1], [1, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 2, 0, 1], [1, 0, 1, 1, 0, 0, 1], [1, 0, 1, 2,
  0, 0, 1], [1, 0, 2, 0, 0, 0, 1], [1, 0, 3, 0, 0, 0, 1]]), ([0, 0, 1, 1, 0, 1, -1, 1], [[0, 1, 0,
  0, 1, 1, 1], [0, 1, 0, 0, 2, 1, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 2, 0, 1], [0, 2, 0, 0,
  1, 1, 1], [0, 2, 0, 1, 1, 0, 1], [0, 2, 1, 0, 1, 0, 1]]), ([0, 0, 1, 1, 1, 1, -2, 1], [[0, 1, 1,
  1, 0, 0, 1], [0, 1, 2, 0, 0, 0, 1]]), ([0, 0, 1, 1, 1, 0, -1, 1], [[0, 1, 0, 1, 0, 2, 1], [0, 1,
  1, 0, 0, 1, 1], [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 0, 0, 1, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 0,
  1, 0, 2, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 2, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0,
  0, 1, 1, 2, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 1, 0, 2, 1], [0, 0, 2, 0, 0, 1, 1], [0, 0, 2,
  0, 0, 2, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 1, 0, 0, 2, 1]]), ([1, 1, 0, 1, 0, 0, -1, 1], [[0, 0,
  3, 1, 0, 0, 1], [0, 1, 3, 0, 0, 0, 1]]), ([0, 0, 0, 0, 1, 1, -1, 1], [[0, 0, 2, 1, 0, 1, 1], [0,
  0, 2, 1, 1, 0, 1], [0, 1, 2, 0, 0, 1, 1], [0, 1, 2, 0, 1, 0, 1], [1, 0, 2, 0, 0, 1, 1], [1, 0,
  2, 0, 1, 0, 1]])]
theorem ok52 : FacetFamily.Ok 6 (A52.map fun a => (a, 1)) U52 ![19, 29, 35, 40, 44, 44] 56 4 S52 :=
  by decide +kernel
/-- The facet family of the class 52. -/
noncomputable def F52 : FacetFamily 6 := FacetFamily.ofCheck (A52.map fun a => (a, 1)) U52 _ _ 4
  S52 ok52
/-- The packed raises of the exponents. -/
def As52 : List ℕ := [(nat_lit 4740885285641752940544), (nat_lit 313666707951460552705), (nat_lit
  608814631895811756032), (nat_lit 4759332048480459890944), (nat_lit 332113470790167503105),
  (nat_lit 4723591463068071104512), (nat_lit 296372885377778716673), (nat_lit
  591520809322129920000), (nat_lit 19671724272134463746), (nat_lit 4742038225906778054912),
  (nat_lit 314819648216485667073), (nat_lit 38118487110841414146), (nat_lit
  4724744403333096218880), (nat_lit 297525825642803831041), (nat_lit 20824664537159578114),
  (nat_lit 4740957361932052013072), (nat_lit 313738784241759625233), (nat_lit
  4723663539358370177040), (nat_lit 296444961668077789201), (nat_lit 19743800562433536274),
  (nat_lit 4740817730616298569984), (nat_lit 313599152926006182145), (nat_lit
  608747076870357385472), (nat_lit 4759264493455005520384), (nat_lit 332045915764713132545),
  (nat_lit 4723523908042616733952), (nat_lit 296305330352324346113), (nat_lit
  591453254296675549440), (nat_lit 19604169246680093186), (nat_lit 4741970670881323684352),
  (nat_lit 314752093191031296513), (nat_lit 38050932085387043586), (nat_lit
  4724676848307641848320), (nat_lit 297458270617349460481), (nat_lit 20757109511705207554),
  (nat_lit 4722443044067890692112), (nat_lit 295224466377598304273), (nat_lit
  590372390321949507600), (nat_lit 4740889806906597642512), (nat_lit 313671229216305254673),
  (nat_lit 1229482698272215314), (nat_lit 4723595984332915806480), (nat_lit
  296377406642623418641), (nat_lit 19676245536979165714), (nat_lit 2382422963297329682), (nat_lit
  4722515120358189764640), (nat_lit 295296542667897376801), (nat_lit 1301558988571287842),
  (nat_lit 4740822251881143271952), (nat_lit 313603674190850884113), (nat_lit
  4723528429307461435920), (nat_lit 296309851617169048081), (nat_lit 19608690511524795154),
  (nat_lit 4722447565332735394080), (nat_lit 295228987642443006241), (nat_lit
  1234003963116917282)]
/-- The packed raises of all exponents. -/
def Es52 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 4740885285641752940544)), ((nat_lit 0), (nat_lit
  313666707951460552705)), ((nat_lit 0), (nat_lit 608814631895811756032)), ((nat_lit 0), (nat_lit
  4759332048480459890944)), ((nat_lit 0), (nat_lit 332113470790167503105)), ((nat_lit 0), (nat_lit
  4723591463068071104512)), ((nat_lit 0), (nat_lit 296372885377778716673)), ((nat_lit 0), (nat_lit
  591520809322129920000)), ((nat_lit 0), (nat_lit 19671724272134463746)), ((nat_lit 0), (nat_lit
  4742038225906778054912)), ((nat_lit 0), (nat_lit 314819648216485667073)), ((nat_lit 0), (nat_lit
  38118487110841414146)), ((nat_lit 0), (nat_lit 4724744403333096218880)), ((nat_lit 0), (nat_lit
  297525825642803831041)), ((nat_lit 0), (nat_lit 20824664537159578114)), ((nat_lit 0), (nat_lit
  4740957361932052013072)), ((nat_lit 0), (nat_lit 313738784241759625233)), ((nat_lit 0), (nat_lit
  4723663539358370177040)), ((nat_lit 0), (nat_lit 296444961668077789201)), ((nat_lit 0), (nat_lit
  19743800562433536274)), ((nat_lit 0), (nat_lit 4740817730616298569984)), ((nat_lit 0), (nat_lit
  313599152926006182145)), ((nat_lit 0), (nat_lit 608747076870357385472)), ((nat_lit 0), (nat_lit
  4759264493455005520384)), ((nat_lit 0), (nat_lit 332045915764713132545)), ((nat_lit 0), (nat_lit
  4723523908042616733952)), ((nat_lit 0), (nat_lit 296305330352324346113)), ((nat_lit 0), (nat_lit
  591453254296675549440)), ((nat_lit 0), (nat_lit 19604169246680093186)), ((nat_lit 0), (nat_lit
  4741970670881323684352)), ((nat_lit 0), (nat_lit 314752093191031296513)), ((nat_lit 0), (nat_lit
  38050932085387043586)), ((nat_lit 0), (nat_lit 4724676848307641848320)), ((nat_lit 0), (nat_lit
  297458270617349460481)), ((nat_lit 0), (nat_lit 20757109511705207554)), ((nat_lit 0), (nat_lit
  4722443044067890692112)), ((nat_lit 0), (nat_lit 295224466377598304273)), ((nat_lit 0), (nat_lit
  590372390321949507600)), ((nat_lit 0), (nat_lit 4740889806906597642512)), ((nat_lit 0), (nat_lit
  313671229216305254673)), ((nat_lit 0), (nat_lit 1229482698272215314)), ((nat_lit 0), (nat_lit
  4723595984332915806480)), ((nat_lit 0), (nat_lit 296377406642623418641)), ((nat_lit 0), (nat_lit
  19676245536979165714)), ((nat_lit 0), (nat_lit 2382422963297329682)), ((nat_lit 0), (nat_lit
  4722515120358189764640)), ((nat_lit 0), (nat_lit 295296542667897376801)), ((nat_lit 0), (nat_lit
  1301558988571287842)), ((nat_lit 0), (nat_lit 4740822251881143271952)), ((nat_lit 0), (nat_lit
  313603674190850884113)), ((nat_lit 0), (nat_lit 4723528429307461435920)), ((nat_lit 0), (nat_lit
  296309851617169048081)), ((nat_lit 0), (nat_lit 19608690511524795154)), ((nat_lit 0), (nat_lit
  4722447565332735394080)), ((nat_lit 0), (nat_lit 295228987642443006241)), ((nat_lit 0), (nat_lit
  1234003963116917282)), ((nat_lit 16777216), (nat_lit 4740813228116452315392)), ((nat_lit
  16777216), (nat_lit 313594650426159927553)), ((nat_lit 16777216), (nat_lit
  608742574370511130880)), ((nat_lit 16777216), (nat_lit 4759259990955159265792)), ((nat_lit
  16777216), (nat_lit 332041413264866877953)), ((nat_lit 16777216), (nat_lit
  4723519405542770479360)), ((nat_lit 16777216), (nat_lit 296300827852478091521)), ((nat_lit
  16777216), (nat_lit 591448751796829294848)), ((nat_lit 16777216), (nat_lit
  19599666746833838594)), ((nat_lit 16777216), (nat_lit 4741966168381477429760)), ((nat_lit
  16777216), (nat_lit 314747590691185041921)), ((nat_lit 16777216), (nat_lit
  38046429585540788994)), ((nat_lit 16777216), (nat_lit 4724672345807795593728)), ((nat_lit
  16777216), (nat_lit 297453768117503205889)), ((nat_lit 16777216), (nat_lit
  20752607011858952962)), ((nat_lit 16777216), (nat_lit 4722438541568044437520)), ((nat_lit
  16777216), (nat_lit 295219963877752049681)), ((nat_lit 16777216), (nat_lit
  590367887822103253008)), ((nat_lit 16777216), (nat_lit 18518802772107796754)), ((nat_lit
  16777216), (nat_lit 4740885304406751387920)), ((nat_lit 16777216), (nat_lit
  313666726716459000081)), ((nat_lit 16777216), (nat_lit 36965565610814747154)), ((nat_lit
  16777216), (nat_lit 1224980198425960722)), ((nat_lit 16777216), (nat_lit
  4723591481833069551888)), ((nat_lit 16777216), (nat_lit 296372904142777164049)), ((nat_lit
  16777216), (nat_lit 19671743037132911122)), ((nat_lit 16777216), (nat_lit 2377920463451075090)),
  ((nat_lit 16777216), (nat_lit 4722510617858343510048)), ((nat_lit 16777216), (nat_lit
  295292040168051122209)), ((nat_lit 16777216), (nat_lit 18590879062406869282)), ((nat_lit
  16777216), (nat_lit 1297056488725033250)), ((nat_lit 16777216), (nat_lit
  4722370986542590066960)), ((nat_lit 16777216), (nat_lit 295152408852297679121)), ((nat_lit
  16777216), (nat_lit 590300332796648882448)), ((nat_lit 16777216), (nat_lit
  18451247746653426194)), ((nat_lit 16777216), (nat_lit 4740817749381297017360)), ((nat_lit
  16777216), (nat_lit 313599171691004629521)), ((nat_lit 16777216), (nat_lit
  36898010585360376594)), ((nat_lit 16777216), (nat_lit 1157425172971590162)), ((nat_lit
  16777216), (nat_lit 4723523926807615181328)), ((nat_lit 16777216), (nat_lit
  296305349117322793489)), ((nat_lit 16777216), (nat_lit 19604188011678540562)), ((nat_lit
  16777216), (nat_lit 2310365437996704530)), ((nat_lit 16777216), (nat_lit 76561198245548322)),
  ((nat_lit 16777216), (nat_lit 4722443062832889139488)), ((nat_lit 16777216), (nat_lit
  295224485142596751649)), ((nat_lit 16777216), (nat_lit 18523324036952498722)), ((nat_lit
  16777216), (nat_lit 1229501463270662690)), ((nat_lit 16777216), (nat_lit 148637488544620850)),
  ((nat_lit 16777216), (nat_lit 4722375507807434768928)), ((nat_lit 16777216), (nat_lit
  295156930117142381089)), ((nat_lit 16777216), (nat_lit 18455769011498128162)), ((nat_lit
  16777216), (nat_lit 1161946437816292130)), ((nat_lit 16777216), (nat_lit 81082463090250290)),
  ((nat_lit 33554432), (nat_lit 4722366484042743812368)), ((nat_lit 33554432), (nat_lit
  295147906352451424529)), ((nat_lit 33554432), (nat_lit 590295830296802627856)), ((nat_lit
  33554432), (nat_lit 18446745246807171602)), ((nat_lit 33554432), (nat_lit
  4740813246881450762768)), ((nat_lit 33554432), (nat_lit 313594669191158374929)), ((nat_lit
  33554432), (nat_lit 36893508085514122002)), ((nat_lit 33554432), (nat_lit 1152922673125335570)),
  ((nat_lit 33554432), (nat_lit 4723519424307768926736)), ((nat_lit 33554432), (nat_lit
  296300846617476538897)), ((nat_lit 33554432), (nat_lit 19599685511832285970)), ((nat_lit
  33554432), (nat_lit 2305862938150449938)), ((nat_lit 33554432), (nat_lit 72058698399293730)),
  ((nat_lit 33554432), (nat_lit 4722438560333042884896)), ((nat_lit 33554432), (nat_lit
  295219982642750497057)), ((nat_lit 33554432), (nat_lit 18518821537106244130)), ((nat_lit
  33554432), (nat_lit 1224998963424408098)), ((nat_lit 33554432), (nat_lit 144134988698366258)),
  ((nat_lit 33554432), (nat_lit 4503672944923170)), ((nat_lit 33554432), (nat_lit
  4722371005307588514336)), ((nat_lit 33554432), (nat_lit 295152427617296126497)), ((nat_lit
  33554432), (nat_lit 18451266511651873570)), ((nat_lit 33554432), (nat_lit 1157443937970037538)),
  ((nat_lit 33554432), (nat_lit 76579963243995698)), ((nat_lit 33554432), (nat_lit
  9024937789625138)), ((nat_lit 50331648), (nat_lit 1173098668578)), ((nat_lit 50331648), (nat_lit
  4722366502807742259744)), ((nat_lit 50331648), (nat_lit 295147925117449871905)), ((nat_lit
  50331648), (nat_lit 18446764011805618978)), ((nat_lit 50331648), (nat_lit 1152941438123782946)),
  ((nat_lit 50331648), (nat_lit 72077463397741106)), ((nat_lit 50331648), (nat_lit
  4522437943370546)), ((nat_lit 67108864), (nat_lit 19938097115954))]
/-- The packed raises of the exponents of numerators. -/
def Et52 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 4740813228116452315392)), ((nat_lit
  16777216), (nat_lit
  313594650426159927553)), ((nat_lit 16777216), (nat_lit 608742574370511130880)), ((nat_lit
  16777216), (nat_lit 4759259990955159265792)), ((nat_lit 16777216), (nat_lit
  332041413264866877953)), ((nat_lit 16777216), (nat_lit 4723519405542770479360)), ((nat_lit
  16777216), (nat_lit 296300827852478091521)), ((nat_lit 16777216), (nat_lit
  591448751796829294848)), ((nat_lit 16777216), (nat_lit 19599666746833838594)), ((nat_lit
  16777216), (nat_lit 4741966168381477429760)), ((nat_lit 16777216), (nat_lit
  314747590691185041921)), ((nat_lit 16777216), (nat_lit 38046429585540788994)), ((nat_lit
  16777216), (nat_lit 4724672345807795593728)), ((nat_lit 16777216), (nat_lit
  297453768117503205889)), ((nat_lit 16777216), (nat_lit 20752607011858952962)), ((nat_lit
  16777216), (nat_lit 4722438541568044437520)), ((nat_lit 16777216), (nat_lit
  295219963877752049681)), ((nat_lit 16777216), (nat_lit 590367887822103253008)), ((nat_lit
  16777216), (nat_lit 18518802772107796754)), ((nat_lit 16777216), (nat_lit
  4740885304406751387920)), ((nat_lit 16777216), (nat_lit 313666726716459000081)), ((nat_lit
  16777216), (nat_lit 36965565610814747154)), ((nat_lit 16777216), (nat_lit 1224980198425960722)),
  ((nat_lit 16777216), (nat_lit 4723591481833069551888)), ((nat_lit 16777216), (nat_lit
  296372904142777164049)), ((nat_lit 16777216), (nat_lit 19671743037132911122)), ((nat_lit
  16777216), (nat_lit 2377920463451075090)), ((nat_lit 16777216), (nat_lit
  4722510617858343510048)), ((nat_lit 16777216), (nat_lit 295292040168051122209)), ((nat_lit
  16777216), (nat_lit 18590879062406869282)), ((nat_lit 16777216), (nat_lit 1297056488725033250)),
  ((nat_lit 16777216), (nat_lit 4722370986542590066960)), ((nat_lit 16777216), (nat_lit
  295152408852297679121)), ((nat_lit 16777216), (nat_lit 590300332796648882448)), ((nat_lit
  16777216), (nat_lit 18451247746653426194)), ((nat_lit 16777216), (nat_lit
  4740817749381297017360)), ((nat_lit 16777216), (nat_lit 313599171691004629521)), ((nat_lit
  16777216), (nat_lit 36898010585360376594)), ((nat_lit 16777216), (nat_lit 1157425172971590162)),
  ((nat_lit 16777216), (nat_lit 4723523926807615181328)), ((nat_lit 16777216), (nat_lit
  296305349117322793489)), ((nat_lit 16777216), (nat_lit 19604188011678540562)), ((nat_lit
  16777216), (nat_lit 2310365437996704530)), ((nat_lit 16777216), (nat_lit 76561198245548322)),
  ((nat_lit 16777216), (nat_lit 4722443062832889139488)), ((nat_lit 16777216), (nat_lit
  295224485142596751649)), ((nat_lit 16777216), (nat_lit 18523324036952498722)), ((nat_lit
  16777216), (nat_lit 1229501463270662690)), ((nat_lit 16777216), (nat_lit 148637488544620850)),
  ((nat_lit 16777216), (nat_lit 4722375507807434768928)), ((nat_lit 16777216), (nat_lit
  295156930117142381089)), ((nat_lit 16777216), (nat_lit 18455769011498128162)), ((nat_lit
  16777216), (nat_lit 1161946437816292130)), ((nat_lit 16777216), (nat_lit 81082463090250290)),
  ((nat_lit 33554432), (nat_lit 4722366484042743812368)), ((nat_lit 33554432), (nat_lit
  295147906352451424529)), ((nat_lit 33554432), (nat_lit 590295830296802627856)), ((nat_lit
  33554432), (nat_lit 18446745246807171602)), ((nat_lit 33554432), (nat_lit
  4740813246881450762768)), ((nat_lit 33554432), (nat_lit 313594669191158374929)), ((nat_lit
  33554432), (nat_lit 36893508085514122002)), ((nat_lit 33554432), (nat_lit 1152922673125335570)),
  ((nat_lit 33554432), (nat_lit 4723519424307768926736)), ((nat_lit 33554432), (nat_lit
  296300846617476538897)), ((nat_lit 33554432), (nat_lit 19599685511832285970)), ((nat_lit
  33554432), (nat_lit 2305862938150449938)), ((nat_lit 33554432), (nat_lit 72058698399293730)),
  ((nat_lit 33554432), (nat_lit 4722438560333042884896)), ((nat_lit 33554432), (nat_lit
  295219982642750497057)), ((nat_lit 33554432), (nat_lit 18518821537106244130)), ((nat_lit
  33554432), (nat_lit 1224998963424408098)), ((nat_lit 33554432), (nat_lit 144134988698366258)),
  ((nat_lit 33554432), (nat_lit 4503672944923170)), ((nat_lit 33554432), (nat_lit
  4722371005307588514336)), ((nat_lit 33554432), (nat_lit 295152427617296126497)), ((nat_lit
  33554432), (nat_lit 18451266511651873570)), ((nat_lit 33554432), (nat_lit 1157443937970037538)),
  ((nat_lit 33554432), (nat_lit 76579963243995698)), ((nat_lit 33554432), (nat_lit
  9024937789625138)), ((nat_lit 50331648), (nat_lit 1173098668578)), ((nat_lit 50331648), (nat_lit
  4722366502807742259744)), ((nat_lit 50331648), (nat_lit 295147925117449871905)), ((nat_lit
  50331648), (nat_lit 18446764011805618978)), ((nat_lit 50331648), (nat_lit 1152941438123782946)),
  ((nat_lit 50331648), (nat_lit 72077463397741106)), ((nat_lit 50331648), (nat_lit
  4522437943370546)), ((nat_lit 67108864), (nat_lit 19938097115954))]
/-- The rows as pairs of natural numbers. -/
def V52 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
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
def C52 : Cols := ⟨[(nat_lit 1532495540865888857030418374469777392702129208687591422), (nat_lit
  1496577676626843260311920588169682895517761427996671), (nat_lit
  1461501637329574989551004300925365284943116107776), (nat_lit
  1427247691378031228376544070968729472280297472), (nat_lit
  1393795246979510027874151036004030270669824), (nat_lit
  1359801537763422720653759672799068161024), (nat_lit 5313015222716262802479367245297351682),
  (nat_lit 1299343104384081987198247370753024)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 4722366501634643591166),
  (nat_lit 295147923944351203327), (nat_lit 18446762838706950400), (nat_lit 1152940265025114368),
  (nat_lit 72076290299072528), (nat_lit 4521264844701968), (nat_lit 0), (nat_lit 18764998447376)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  55121896673550), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
