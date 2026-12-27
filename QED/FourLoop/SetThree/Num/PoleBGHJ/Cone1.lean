/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 0 to 5 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-! ### The class 0: 3 lines -/

/-- The exponents of the class 0. -/
noncomputable def A0 : List (List ℕ) := [(nat_lit 273), (nat_lit 274), (nat_lit 289), (nat_lit
  529)].map (digsK 3)
/-- The exponents of the class 0 with the total power of the variables off the face, packed. -/
def tE0 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 273) (nat_lit 0)
  .leaf) (nat_lit 274) (nat_lit
  0) (.node .leaf (nat_lit 289) (nat_lit 0) .leaf)) (nat_lit 529) (nat_lit 0) (.node (.node .leaf
  (nat_lit 4113) (nat_lit 0) .leaf) (nat_lit 4114) (nat_lit 0) (.node .leaf (nat_lit 4129)
  (nat_lit 0) .leaf))) (nat_lit 4353) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 4354)
  (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) (.node .leaf (nat_lit 4369) (nat_lit 0) .leaf))
  (nat_lit 4384) (nat_lit 0) (.node (.node .leaf (nat_lit 4609) (nat_lit 0) .leaf) (nat_lit 4624)
  (nat_lit 0) .leaf))) (nat_lit 8193) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 8194)
  (nat_lit 0) .leaf) (nat_lit 8208) (nat_lit 0) (.node .leaf (nat_lit 8209) (nat_lit 0) .leaf))
  (nat_lit 8224) (nat_lit 0) (.node (.node .leaf (nat_lit 8448) (nat_lit 0) .leaf) (nat_lit 8449)
  (nat_lit 0) .leaf)) (nat_lit 8464) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 8704)
  (nat_lit 0) .leaf) (nat_lit 12288) (nat_lit 0) (.node .leaf (nat_lit 12289) (nat_lit 0) .leaf))
  (nat_lit 12304) (nat_lit 0) (.node (.node .leaf (nat_lit 12544) (nat_lit 0) .leaf) (nat_lit
  16384) (nat_lit 0) .leaf))))
/-- The same exponents as lists. -/
noncomputable def E0 : List (List ℕ) := (keysK tE0).map (digsK 4)
/-- The rows of the class 0, with the losses. -/
def U0 : List (List ℤ) := [[0, 0, 1, -1, 1], [0, 1, 0, -1, 1], [1, 0, 0, -1, 1], [-1, -1, -1, 4],
  [1, 0, 0, 0], [0, 1, 0,
  0], [0, 0, 1, 0]]
/-- The completeness of the rows of the class 0. -/
def S0 : List (List ℤ × List (List ℤ)) := [([0, 0, 1, -1, 1], [[0, 0, 1, 1], [0, 3, 1, 1], [3, 0,
  1, 1]]), ([0, 1, 0, -1, 1], [[0, 1, 1,
  1], [0, 1, 3, 1], [2, 1, 1, 1]]), ([1, 0, 0, -1, 1], [[1, 1, 1, 1], [1, 1, 2, 1], [1, 2, 1,
  1]])]
theorem ok0 : FacetFamily.Ok 3 (A0.map fun a => (a, 1)) U0 ![5, 5, 5] 4 4 S0 := by decide +kernel
/-- The facet family of the class 0. -/
noncomputable def F0 : FacetFamily 3 := FacetFamily.ofCheck (A0.map fun a => (a, 1)) U0 _ _ 4 S0
  ok0
/-- The packed raises of the exponents. -/
def As0 : List ℕ := [(nat_lit 17891328), (nat_lit 17957120), (nat_lit 18939920), (nat_lit
  34668545)]
/-- The packed raises of all exponents. -/
def Es0 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 17891328)), ((nat_lit 0), (nat_lit 17957120)),
  ((nat_lit 0), (nat_lit
  18939920)), ((nat_lit 0), (nat_lit 34668545)), ((nat_lit 4096), (nat_lit 1114384)), ((nat_lit
  4096), (nat_lit 1180176)), ((nat_lit 4096), (nat_lit 2162976)), ((nat_lit 4096), (nat_lit
  16843009)), ((nat_lit 4096), (nat_lit 16908801)), ((nat_lit 4096), (nat_lit 17825809)),
  ((nat_lit 4096), (nat_lit 17891601)), ((nat_lit 4096), (nat_lit 18874401)), ((nat_lit 4096),
  (nat_lit 33620226)), ((nat_lit 4096), (nat_lit 34603026)), ((nat_lit 8192), (nat_lit 66065)),
  ((nat_lit 8192), (nat_lit 131857)), ((nat_lit 8192), (nat_lit 1048865)), ((nat_lit 8192),
  (nat_lit 1114657)), ((nat_lit 8192), (nat_lit 2097457)), ((nat_lit 8192), (nat_lit 16777490)),
  ((nat_lit 8192), (nat_lit 16843282)), ((nat_lit 8192), (nat_lit 17826082)), ((nat_lit 8192),
  (nat_lit 33554707)), ((nat_lit 12288), (nat_lit 546)), ((nat_lit 12288), (nat_lit 66338)),
  ((nat_lit 12288), (nat_lit 1049138)), ((nat_lit 12288), (nat_lit 16777763)), ((nat_lit 16384),
  (nat_lit 819))]
/-- The packed raises of the exponents of numerators. -/
def Et0 : List (ℕ × ℕ) := [((nat_lit 4096), (nat_lit 1114384)), ((nat_lit 4096), (nat_lit
  1180176)), ((nat_lit 4096),
  (nat_lit 2162976)), ((nat_lit 4096), (nat_lit 16843009)), ((nat_lit 4096), (nat_lit 16908801)),
  ((nat_lit 4096), (nat_lit 17825809)), ((nat_lit 4096), (nat_lit 17891601)), ((nat_lit 4096),
  (nat_lit 18874401)), ((nat_lit 4096), (nat_lit 33620226)), ((nat_lit 4096), (nat_lit 34603026)),
  ((nat_lit 8192), (nat_lit 66065)), ((nat_lit 8192), (nat_lit 131857)), ((nat_lit 8192), (nat_lit
  1048865)), ((nat_lit 8192), (nat_lit 1114657)), ((nat_lit 8192), (nat_lit 2097457)), ((nat_lit
  8192), (nat_lit 16777490)), ((nat_lit 8192), (nat_lit 16843282)), ((nat_lit 8192), (nat_lit
  17826082)), ((nat_lit 8192), (nat_lit 33554707)), ((nat_lit 12288), (nat_lit 546)), ((nat_lit
  12288), (nat_lit 66338)), ((nat_lit 12288), (nat_lit 1049138)), ((nat_lit 12288), (nat_lit
  16777763)), ((nat_lit 16384), (nat_lit 819))]
/-- The rows as pairs of natural numbers. -/
def V0 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C0 : Cols := ⟨[(nat_lit 1098438934528), (nat_lit 1125898833101824), (nat_lit
  1152921503533105153), (nat_lit
  4293917695), (nat_lit 1049601)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], [(nat_lit 65792), (nat_lit 1048592), (nat_lit 16777217), (nat_lit 0), (nat_lit 273)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 273), (nat_lit 0)]⟩
/-! ### The class 1: 4 lines -/

/-- The exponents of the class 1. -/
noncomputable def A1 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4368), (nat_lit 4384), (nat_lit
  4609), (nat_lit 4624), (nat_lit 8449),
  (nat_lit 8464)].map (digsK 4)
/-- The exponents of the class 1 with the total power of the variables off the face, packed. -/
def tE1 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4353)
  (nat_lit 0) .leaf) (nat_lit 4368)
  (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit 0) (.node (.node .leaf (nat_lit 4609) (nat_lit 0)
  .leaf) (nat_lit 4624) (nat_lit 0) .leaf)) (nat_lit 8449) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0)
  (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf))) (nat_lit 66049) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 66064) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0) .leaf)
  (nat_lit 69648) (nat_lit 0) (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf)) (nat_lit 69888)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904)
  (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0) (.node .leaf (nat_lit 73729) (nat_lit 0)
  .leaf)))) (nat_lit 73744) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 73984)
  (nat_lit 0) .leaf) (nat_lit 131073) (nat_lit 0) .leaf) (nat_lit 131088) (nat_lit 0) (.node .leaf
  (nat_lit 131104) (nat_lit 0) .leaf)) (nat_lit 131328) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) .leaf) (nat_lit 131584)
  (nat_lit 0) (.node .leaf (nat_lit 135168) (nat_lit 0) .leaf))) (nat_lit 135169) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit 135424) (nat_lit
  0) .leaf) (nat_lit 139264) (nat_lit 0) (.node .leaf (nat_lit 196608) (nat_lit 0) .leaf))
  (nat_lit 196609) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 196624) (nat_lit 0) .leaf)
  (nat_lit 196864) (nat_lit 0) .leaf) (nat_lit 200704) (nat_lit 0) (.node .leaf (nat_lit 262144)
  (nat_lit 0) .leaf)))))
/-- The same exponents as lists. -/
noncomputable def E1 : List (List ℕ) := (keysK tE1).map (digsK 5)
/-- The rows of the class 1, with the losses. -/
def U1 : List (List ℤ) := [[-2, -1, 0, 0, 2], [0, 0, 0, 1, -1, 1], [0, 0, 1, 0, -1, 1], [1, 1, 0,
  0, -1, 1], [-1, -1, -1,
  -1, 4], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 1. -/
def S1 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 1, -1, 1], [[0, 0, 0, 1, 1], [0, 0, 3, 1,
  1], [0, 3, 0, 1, 1], [3, 0, 0, 1, 1]]),
  ([0, 0, 1, 0, -1, 1], [[0, 0, 1, 1, 1], [0, 0, 1, 3, 1], [0, 2, 1, 1, 1], [2, 0, 1, 1, 1]]),
  ([-2, -1, 0, 0, 2], [[1, 0, 1, 1, 1], [1, 0, 1, 2, 1], [1, 0, 2, 1, 1]]), ([1, 1, 0, 0, -1, 1],
  [[0, 1, 1, 1, 1], [0, 1, 1, 2, 1], [0, 1, 2, 1, 1]])]
theorem ok1 : FacetFamily.Ok 4 (A1.map fun a => (a, 1)) U1 ![3, 5, 9, 9] 7 4 S1 :=
  by decide +kernel
/-- The facet family of the class 1. -/
noncomputable def F1 : FacetFamily 4 := FacetFamily.ofCheck (A1.map fun a => (a, 1)) U1 _ _ 4 S1
  ok1
/-- The packed raises of the exponents. -/
def As1 : List ℕ := [(nat_lit 4564451328), (nat_lit 4580179969), (nat_lit 4596961280), (nat_lit
  4832887040),
  (nat_lit 4848615681), (nat_lit 8859418640), (nat_lit 8875147281)]
/-- The packed raises of all exponents. -/
def Es1 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 4564451328)), ((nat_lit 0), (nat_lit
  4580179969)), ((nat_lit 0),
  (nat_lit 4596961280)), ((nat_lit 0), (nat_lit 4832887040)), ((nat_lit 0), (nat_lit 4848615681)),
  ((nat_lit 0), (nat_lit 8859418640)), ((nat_lit 0), (nat_lit 8875147281)), ((nat_lit 65536),
  (nat_lit 269488384)), ((nat_lit 65536), (nat_lit 285217025)), ((nat_lit 65536), (nat_lit
  301998336)), ((nat_lit 65536), (nat_lit 537924096)), ((nat_lit 65536), (nat_lit 553652737)),
  ((nat_lit 65536), (nat_lit 4296019984)), ((nat_lit 65536), (nat_lit 4311748625)), ((nat_lit
  65536), (nat_lit 4328529936)), ((nat_lit 65536), (nat_lit 4563403026)), ((nat_lit 65536),
  (nat_lit 4564455696)), ((nat_lit 65536), (nat_lit 4580184337)), ((nat_lit 65536), (nat_lit
  4831838738)), ((nat_lit 65536), (nat_lit 8590987296)), ((nat_lit 65536), (nat_lit 8606715937)),
  ((nat_lit 65536), (nat_lit 8858370338)), ((nat_lit 131072), (nat_lit 1057040)), ((nat_lit
  131072), (nat_lit 16785681)), ((nat_lit 131072), (nat_lit 33566992)), ((nat_lit 131072),
  (nat_lit 268440082)), ((nat_lit 131072), (nat_lit 269492752)), ((nat_lit 131072), (nat_lit
  285221393)), ((nat_lit 131072), (nat_lit 536875794)), ((nat_lit 131072), (nat_lit 4294971682)),
  ((nat_lit 131072), (nat_lit 4296024352)), ((nat_lit 131072), (nat_lit 4311752993)), ((nat_lit
  131072), (nat_lit 4563407394)), ((nat_lit 131072), (nat_lit 8589938994)), ((nat_lit 196608),
  (nat_lit 8738)), ((nat_lit 196608), (nat_lit 1061408)), ((nat_lit 196608), (nat_lit 16790049)),
  ((nat_lit 196608), (nat_lit 268444450)), ((nat_lit 196608), (nat_lit 4294976050)), ((nat_lit
  262144), (nat_lit 13106))]
/-- The packed raises of the exponents of numerators. -/
def Et1 : List (ℕ × ℕ) := [((nat_lit 65536), (nat_lit 269488384)), ((nat_lit 65536), (nat_lit
  285217025)), ((nat_lit
  65536), (nat_lit 301998336)), ((nat_lit 65536), (nat_lit 537924096)), ((nat_lit 65536), (nat_lit
  553652737)), ((nat_lit 65536), (nat_lit 4296019984)), ((nat_lit 65536), (nat_lit 4311748625)),
  ((nat_lit 65536), (nat_lit 4328529936)), ((nat_lit 65536), (nat_lit 4563403026)), ((nat_lit
  65536), (nat_lit 4564455696)), ((nat_lit 65536), (nat_lit 4580184337)), ((nat_lit 65536),
  (nat_lit 4831838738)), ((nat_lit 65536), (nat_lit 8590987296)), ((nat_lit 65536), (nat_lit
  8606715937)), ((nat_lit 65536), (nat_lit 8858370338)), ((nat_lit 131072), (nat_lit 1057040)),
  ((nat_lit 131072), (nat_lit 16785681)), ((nat_lit 131072), (nat_lit 33566992)), ((nat_lit
  131072), (nat_lit 268440082)), ((nat_lit 131072), (nat_lit 269492752)), ((nat_lit 131072),
  (nat_lit 285221393)), ((nat_lit 131072), (nat_lit 536875794)), ((nat_lit 131072), (nat_lit
  4294971682)), ((nat_lit 131072), (nat_lit 4296024352)), ((nat_lit 131072), (nat_lit
  4311752993)), ((nat_lit 131072), (nat_lit 4563407394)), ((nat_lit 131072), (nat_lit
  8589938994)), ((nat_lit 196608), (nat_lit 8738)), ((nat_lit 196608), (nat_lit 1061408)),
  ((nat_lit 196608), (nat_lit 16790049)), ((nat_lit 196608), (nat_lit 268444450)), ((nat_lit
  196608), (nat_lit 4294976050)), ((nat_lit 262144), (nat_lit 13106))]
/-- The rows as pairs of natural numbers. -/
def V1 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C1 : Cols := ⟨[(nat_lit 1124801468956670), (nat_lit 1152920406168961023), (nat_lit
  1180591619617900724224),
  (nat_lit 1208925819613529663079424), (nat_lit 4396971719682), (nat_lit 1074791424)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 1052670),
  (nat_lit 16781311), (nat_lit 268435712), (nat_lit 4294967312), (nat_lit 0), (nat_lit 4368)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 4366), (nat_lit 0)]⟩
/-! ### The class 2: 4 lines -/

/-- The exponents of the class 2. -/
noncomputable def A2 : List (List ℕ) := [(nat_lit 4113), (nat_lit 4353), (nat_lit 4368), (nat_lit
  4609), (nat_lit 4624), (nat_lit 8209),
  (nat_lit 8449), (nat_lit 8464)].map (digsK 4)
/-- The exponents of the class 2 with the total power of the variables off the face, packed. -/
def tE2 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4113)
  (nat_lit 0) .leaf) (nat_lit 4353)
  (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) (.node (.node .leaf (nat_lit 4609) (nat_lit 0)
  .leaf) (nat_lit 4624) (nat_lit 0) .leaf)) (nat_lit 8209) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 8449) (nat_lit 0) .leaf) (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65553) (nat_lit 0)
  (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf))) (nat_lit 65808) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 66049) (nat_lit 0) .leaf) (nat_lit 66064) (nat_lit 0) .leaf)
  (nat_lit 69633) (nat_lit 0) (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf)) (nat_lit 69649)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 69889)
  (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) (.node .leaf (nat_lit 70144) (nat_lit 0)
  .leaf)))) (nat_lit 73729) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 73744)
  (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) .leaf) (nat_lit 131073) (nat_lit 0) (.node (.node
  .leaf (nat_lit 131088) (nat_lit 0) .leaf) (nat_lit 131089) (nat_lit 0) .leaf)) (nat_lit 131328)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 131344)
  (nat_lit 0) .leaf) (nat_lit 131584) (nat_lit 0) (.node .leaf (nat_lit 135168) (nat_lit 0)
  .leaf))) (nat_lit 135169) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 135184)
  (nat_lit 0) .leaf) (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit 139264) (nat_lit 0) (.node .leaf
  (nat_lit 196608) (nat_lit 0) .leaf)) (nat_lit 196609) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 196624) (nat_lit 0) .leaf) (nat_lit 196864) (nat_lit 0) .leaf) (nat_lit 200704)
  (nat_lit 0) (.node .leaf (nat_lit 262144) (nat_lit 0) .leaf)))))
/-- The same exponents as lists. -/
noncomputable def E2 : List (List ℕ) := (keysK tE2).map (digsK 5)
/-- The rows of the class 2, with the losses. -/
def U2 : List (List ℤ) := [[-2, -2, -1, 0, 4], [-1, 0, 0, 0, 1], [0, -1, 0, 0, 1], [0, 0, 0, 1,
  -1, 1], [1, 1, 0, 0, -1,
  1], [1, 1, 1, 0, -2, 1], [-1, -1, -1, -1, 4], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0],
  [0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 2. -/
def S2 : List (List ℤ × List (List ℤ)) := [([-2, -2, -1, 0, 4], [[0, 2, 0, 0, 1], [0, 2, 0, 2, 1],
  [2, 0, 0, 0, 1], [2, 0, 0, 2, 1]]),
  ([1, 1, 1, 0, -2, 1], [[0, 0, 2, 0, 1], [0, 0, 2, 2, 1]]), ([-1, 0, 0, 0, 1], [[1, 0, 1, 0, 1],
  [1, 0, 1, 2, 1], [1, 0, 2, 0, 1], [1, 0, 2, 1, 1], [1, 1, 0, 0, 1], [1, 1, 0, 2, 1]]), ([1, 1,
  0, 0, -1, 1], [[0, 1, 1, 0, 1], [0, 1, 1, 2, 1], [0, 1, 2, 0, 1], [0, 1, 2, 1, 1]]), ([0, -1, 0,
  0, 1], []), ([0, 0, 0, 1, -1, 1], [[0, 1, 1, 1, 1], [1, 0, 1, 1, 1], [1, 1, 0, 1, 1]])]
theorem ok2 : FacetFamily.Ok 4 (A2.map fun a => (a, 1)) U2 ![5, 5, 8, 11] 8 4 S2 :=
  by decide +kernel
/-- The facet family of the class 2. -/
noncomputable def F2 : FacetFamily 4 := FacetFamily.ofCheck (A2.map fun a => (a, 1)) U2 _ _ 4 S2
  ok2
/-- The packed raises of the exponents. -/
def As2 : List ℕ := [(nat_lit 1104075096064), (nat_lit 1168499540225), (nat_lit 1172526071825),
  (nat_lit
  1237220065536), (nat_lit 1241246597136), (nat_lit 2203586727936), (nat_lit 2268011172097),
  (nat_lit 2272037703697)]
/-- The packed raises of all exponents. -/
def Es2 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1104075096064)), ((nat_lit 0), (nat_lit
  1168499540225)), ((nat_lit 0),
  (nat_lit 1172526071825)), ((nat_lit 0), (nat_lit 1237220065536)), ((nat_lit 0), (nat_lit
  1241246597136)), ((nat_lit 0), (nat_lit 2203586727936)), ((nat_lit 0), (nat_lit 2268011172097)),
  ((nat_lit 0), (nat_lit 2272037703697)), ((nat_lit 65536), (nat_lit 4564582400)), ((nat_lit
  65536), (nat_lit 68989026561)), ((nat_lit 65536), (nat_lit 73015558161)), ((nat_lit 65536),
  (nat_lit 137709551872)), ((nat_lit 65536), (nat_lit 141736083472)), ((nat_lit 65536), (nat_lit
  1099780133122)), ((nat_lit 65536), (nat_lit 1103806664722)), ((nat_lit 65536), (nat_lit
  1104076214272)), ((nat_lit 65536), (nat_lit 1168231108883)), ((nat_lit 65536), (nat_lit
  1168500658433)), ((nat_lit 65536), (nat_lit 1172527190033)), ((nat_lit 65536), (nat_lit
  1236951634194)), ((nat_lit 65536), (nat_lit 2199291764994)), ((nat_lit 65536), (nat_lit
  2203318296594)), ((nat_lit 65536), (nat_lit 2267742740755)), ((nat_lit 131072), (nat_lit
  269619458)), ((nat_lit 131072), (nat_lit 4296151058)), ((nat_lit 131072), (nat_lit 4565700608)),
  ((nat_lit 131072), (nat_lit 68720595219)), ((nat_lit 131072), (nat_lit 68990144769)), ((nat_lit
  131072), (nat_lit 73016676369)), ((nat_lit 131072), (nat_lit 137441120530)), ((nat_lit 131072),
  (nat_lit 1099511701780)), ((nat_lit 131072), (nat_lit 1099781251330)), ((nat_lit 131072),
  (nat_lit 1103807782930)), ((nat_lit 131072), (nat_lit 1168232227091)), ((nat_lit 131072),
  (nat_lit 2199023333652)), ((nat_lit 196608), (nat_lit 1188116)), ((nat_lit 196608), (nat_lit
  270737666)), ((nat_lit 196608), (nat_lit 4297269266)), ((nat_lit 196608), (nat_lit
  68721713427)), ((nat_lit 196608), (nat_lit 1099512819988)), ((nat_lit 262144), (nat_lit
  2306324))]
/-- The packed raises of the exponents of numerators. -/
def Et2 : List (ℕ × ℕ) := [((nat_lit 65536), (nat_lit 4564582400)), ((nat_lit 65536), (nat_lit
  68989026561)), ((nat_lit
  65536), (nat_lit 73015558161)), ((nat_lit 65536), (nat_lit 137709551872)), ((nat_lit 65536),
  (nat_lit 141736083472)), ((nat_lit 65536), (nat_lit 1099780133122)), ((nat_lit 65536), (nat_lit
  1103806664722)), ((nat_lit 65536), (nat_lit 1104076214272)), ((nat_lit 65536), (nat_lit
  1168231108883)), ((nat_lit 65536), (nat_lit 1168500658433)), ((nat_lit 65536), (nat_lit
  1172527190033)), ((nat_lit 65536), (nat_lit 1236951634194)), ((nat_lit 65536), (nat_lit
  2199291764994)), ((nat_lit 65536), (nat_lit 2203318296594)), ((nat_lit 65536), (nat_lit
  2267742740755)), ((nat_lit 131072), (nat_lit 269619458)), ((nat_lit 131072), (nat_lit
  4296151058)), ((nat_lit 131072), (nat_lit 4565700608)), ((nat_lit 131072), (nat_lit
  68720595219)), ((nat_lit 131072), (nat_lit 68990144769)), ((nat_lit 131072), (nat_lit
  73016676369)), ((nat_lit 131072), (nat_lit 137441120530)), ((nat_lit 131072), (nat_lit
  1099511701780)), ((nat_lit 131072), (nat_lit 1099781251330)), ((nat_lit 131072), (nat_lit
  1103807782930)), ((nat_lit 131072), (nat_lit 1168232227091)), ((nat_lit 131072), (nat_lit
  2199023333652)), ((nat_lit 196608), (nat_lit 1188116)), ((nat_lit 196608), (nat_lit 270737666)),
  ((nat_lit 196608), (nat_lit 4297269266)), ((nat_lit 196608), (nat_lit 68721713427)), ((nat_lit
  196608), (nat_lit 1099512819988)), ((nat_lit 262144), (nat_lit 2306324))]
/-- The rows as pairs of natural numbers. -/
def V2 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 4)], [(nat_lit 2), (nat_lit 2),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C2 : Cols := ⟨[(nat_lit 1179439826212222925822), (nat_lit 1208924667820123985281022), (nat_lit
  1237940038133584670199119871), (nat_lit 1267650600227076479993170100224), (nat_lit
  4609433118029382660), (nat_lit 1127000492212224)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 269549550), (nat_lit 4296081150), (nat_lit
  68720525311), (nat_lit 1099511631872), (nat_lit 0), (nat_lit 1118208)], [(nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 2166508), (nat_lit 0)]⟩
/-! ### The class 3: 4 lines -/

/-- The exponents of the class 3. -/
noncomputable def A3 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit 4609),
  (nat_lit 4624), (nat_lit 8449), (nat_lit 8464)].map (digsK 4)
/-- The exponents of the class 3 with the total power of the variables off the face, packed. -/
def tE3 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4353)
  (nat_lit 0) .leaf) (nat_lit 4354)
  (nat_lit 0) (.node .leaf (nat_lit 4368) (nat_lit 0) .leaf)) (nat_lit 4369) (nat_lit 0) (.node
  (.node .leaf (nat_lit 4384) (nat_lit 0) .leaf) (nat_lit 4609) (nat_lit 0) .leaf)) (nat_lit 4624)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 8449) (nat_lit 0) .leaf) (nat_lit 8464) (nat_lit
  0) .leaf) (nat_lit 65793) (nat_lit 0) (.node (.node .leaf (nat_lit 65794) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) .leaf))) (nat_lit 65809) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 66049) (nat_lit 0) .leaf) (nat_lit 66064)
  (nat_lit 0) (.node (.node .leaf (nat_lit 69633) (nat_lit 0) .leaf) (nat_lit 69634) (nat_lit 0)
  .leaf)) (nat_lit 69648) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69649) (nat_lit 0)
  .leaf) (nat_lit 69664) (nat_lit 0) .leaf) (nat_lit 69888) (nat_lit 0) (.node (.node .leaf
  (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) .leaf)))) (nat_lit 70144)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 73729) (nat_lit 0) .leaf) (nat_lit
  73744) (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) (.node (.node .leaf (nat_lit 131073)
  (nat_lit 0) .leaf) (nat_lit 131074) (nat_lit 0) .leaf)) (nat_lit 131088) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 131089) (nat_lit 0) .leaf) (nat_lit 131104) (nat_lit 0) .leaf)
  (nat_lit 131328) (nat_lit 0) (.node (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit
  131344) (nat_lit 0) .leaf))) (nat_lit 131584) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 135168) (nat_lit 0) .leaf) (nat_lit 135169) (nat_lit 0) .leaf) (nat_lit 135184)
  (nat_lit 0) (.node (.node .leaf (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit 139264) (nat_lit 0)
  .leaf)) (nat_lit 196608) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 196609) (nat_lit 0)
  .leaf) (nat_lit 196624) (nat_lit 0) .leaf) (nat_lit 196864) (nat_lit 0) (.node (.node .leaf
  (nat_lit 200704) (nat_lit 0) .leaf) (nat_lit 262144) (nat_lit 0) .leaf)))))
/-- The same exponents as lists. -/
noncomputable def E3 : List (List ℕ) := (keysK tE3).map (digsK 5)
/-- The rows of the class 3, with the losses. -/
def U3 : List (List ℤ) := [[0, 0, 0, 1, -1, 1], [0, 0, 1, 0, -1, 1], [1, 1, 0, 0, -1, 1], [-1, -1,
  -1, -1, 4], [0, 1, 0,
  0, 0], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 3. -/
def S3 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 1, -1, 1], [[0, 0, 0, 1, 1], [0, 0, 3, 1,
  1], [0, 3, 0, 1, 1], [3, 0, 0, 1, 1]]),
  ([0, 0, 1, 0, -1, 1], [[0, 0, 1, 1, 1], [0, 0, 1, 3, 1], [0, 2, 1, 1, 1], [2, 0, 1, 1, 1]]),
  ([1, 1, 0, 0, -1, 1], [[0, 1, 1, 1, 1], [0, 1, 1, 2, 1], [0, 1, 2, 1, 1], [1, 0, 1, 1, 1], [1,
  0, 1, 2, 1], [1, 0, 2, 1, 1]])]
theorem ok3 : FacetFamily.Ok 4 (A3.map fun a => (a, 1)) U3 ![6, 6, 11, 11] 9 4 S3 :=
  by decide +kernel
/-- The facet family of the class 3. -/
noncomputable def F3 : FacetFamily 4 := FacetFamily.ofCheck (A3.map fun a => (a, 1)) U3 _ _ 4 S3
  ok3
/-- The packed raises of the exponents. -/
def As3 : List ℕ := [(nat_lit 286261248), (nat_lit 287310080), (nat_lit 285278208), (nat_lit
  286327040), (nat_lit
  285344000), (nat_lit 303038480), (nat_lit 302055440), (nat_lit 554696705), (nat_lit 553713665)]
/-- The packed raises of all exponents. -/
def Es3 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 286261248)), ((nat_lit 0), (nat_lit 287310080)),
  ((nat_lit 0), (nat_lit
  285278208)), ((nat_lit 0), (nat_lit 286327040)), ((nat_lit 0), (nat_lit 285344000)), ((nat_lit
  0), (nat_lit 303038480)), ((nat_lit 0), (nat_lit 302055440)), ((nat_lit 0), (nat_lit
  554696705)), ((nat_lit 0), (nat_lit 553713665)), ((nat_lit 65536), (nat_lit 17826064)),
  ((nat_lit 65536), (nat_lit 18874896)), ((nat_lit 65536), (nat_lit 16843024)), ((nat_lit 65536),
  (nat_lit 17891856)), ((nat_lit 65536), (nat_lit 16908816)), ((nat_lit 65536), (nat_lit
  34603296)), ((nat_lit 65536), (nat_lit 33620256)), ((nat_lit 65536), (nat_lit 269484289)),
  ((nat_lit 65536), (nat_lit 270533121)), ((nat_lit 65536), (nat_lit 268501249)), ((nat_lit
  65536), (nat_lit 269550081)), ((nat_lit 65536), (nat_lit 268567041)), ((nat_lit 65536), (nat_lit
  285212689)), ((nat_lit 65536), (nat_lit 286261521)), ((nat_lit 65536), (nat_lit 285278481)),
  ((nat_lit 65536), (nat_lit 301989921)), ((nat_lit 65536), (nat_lit 537919746)), ((nat_lit
  65536), (nat_lit 536936706)), ((nat_lit 65536), (nat_lit 553648146)), ((nat_lit 131072),
  (nat_lit 1049105)), ((nat_lit 131072), (nat_lit 2097937)), ((nat_lit 131072), (nat_lit 66065)),
  ((nat_lit 131072), (nat_lit 1114897)), ((nat_lit 131072), (nat_lit 131857)), ((nat_lit 131072),
  (nat_lit 16777505)), ((nat_lit 131072), (nat_lit 17826337)), ((nat_lit 131072), (nat_lit
  16843297)), ((nat_lit 131072), (nat_lit 33554737)), ((nat_lit 131072), (nat_lit 268435730)),
  ((nat_lit 131072), (nat_lit 269484562)), ((nat_lit 131072), (nat_lit 268501522)), ((nat_lit
  131072), (nat_lit 285212962)), ((nat_lit 131072), (nat_lit 536871187)), ((nat_lit 196608),
  (nat_lit 546)), ((nat_lit 196608), (nat_lit 1049378)), ((nat_lit 196608), (nat_lit 66338)),
  ((nat_lit 196608), (nat_lit 16777778)), ((nat_lit 196608), (nat_lit 268436003)), ((nat_lit
  262144), (nat_lit 819))]
/-- The packed raises of the exponents of numerators. -/
def Et3 : List (ℕ × ℕ) := [((nat_lit 65536), (nat_lit 17826064)), ((nat_lit 65536), (nat_lit
  18874896)), ((nat_lit 65536),
  (nat_lit 16843024)), ((nat_lit 65536), (nat_lit 17891856)), ((nat_lit 65536), (nat_lit
  16908816)), ((nat_lit 65536), (nat_lit 34603296)), ((nat_lit 65536), (nat_lit 33620256)),
  ((nat_lit 65536), (nat_lit 269484289)), ((nat_lit 65536), (nat_lit 270533121)), ((nat_lit
  65536), (nat_lit 268501249)), ((nat_lit 65536), (nat_lit 269550081)), ((nat_lit 65536), (nat_lit
  268567041)), ((nat_lit 65536), (nat_lit 285212689)), ((nat_lit 65536), (nat_lit 286261521)),
  ((nat_lit 65536), (nat_lit 285278481)), ((nat_lit 65536), (nat_lit 301989921)), ((nat_lit
  65536), (nat_lit 537919746)), ((nat_lit 65536), (nat_lit 536936706)), ((nat_lit 65536), (nat_lit
  553648146)), ((nat_lit 131072), (nat_lit 1049105)), ((nat_lit 131072), (nat_lit 2097937)),
  ((nat_lit 131072), (nat_lit 66065)), ((nat_lit 131072), (nat_lit 1114897)), ((nat_lit 131072),
  (nat_lit 131857)), ((nat_lit 131072), (nat_lit 16777505)), ((nat_lit 131072), (nat_lit
  17826337)), ((nat_lit 131072), (nat_lit 16843297)), ((nat_lit 131072), (nat_lit 33554737)),
  ((nat_lit 131072), (nat_lit 268435730)), ((nat_lit 131072), (nat_lit 269484562)), ((nat_lit
  131072), (nat_lit 268501522)), ((nat_lit 131072), (nat_lit 285212962)), ((nat_lit 131072),
  (nat_lit 536871187)), ((nat_lit 196608), (nat_lit 546)), ((nat_lit 196608), (nat_lit 1049378)),
  ((nat_lit 196608), (nat_lit 66338)), ((nat_lit 196608), (nat_lit 16777778)), ((nat_lit 196608),
  (nat_lit 268436003)), ((nat_lit 262144), (nat_lit 819))]
/-- The rows as pairs of natural numbers. -/
def V3 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C3 : Cols := ⟨[(nat_lit 1125898834149376), (nat_lit 1098438934528), (nat_lit
  1152921503533106176), (nat_lit
  1180591620716337561601), (nat_lit 4293917695), (nat_lit 1049601)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 1048832), (nat_lit 65792),
  (nat_lit 16777232), (nat_lit 268435457), (nat_lit 0), (nat_lit 273)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 273), (nat_lit 0)]⟩
/-! ### The class 4: 4 lines -/

/-- The exponents of the class 4. -/
noncomputable def A4 : List (List ℕ) := [(nat_lit 4113), (nat_lit 4129), (nat_lit 4353), (nat_lit
  4368), (nat_lit 4369), (nat_lit 4384),
  (nat_lit 4609), (nat_lit 4624), (nat_lit 8209), (nat_lit 8449), (nat_lit 8464)].map (digsK 4)
/-- The exponents of the class 4 with the total power of the variables off the face, packed. -/
def tE4 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4113)
  (nat_lit 0) .leaf) (nat_lit 4129)
  (nat_lit 0) (.node .leaf (nat_lit 4353) (nat_lit 0) .leaf)) (nat_lit 4368) (nat_lit 0) (.node
  (.node .leaf (nat_lit 4369) (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit 0) .leaf)) (nat_lit 4609)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 4624) (nat_lit 0) .leaf) (nat_lit 8209) (nat_lit
  0) .leaf) (nat_lit 8449) (nat_lit 0) (.node (.node .leaf (nat_lit 8464) (nat_lit 0) .leaf)
  (nat_lit 65553) (nat_lit 0) .leaf))) (nat_lit 65569) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 65793) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) .leaf) (nat_lit 65809)
  (nat_lit 0) (.node (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 66049) (nat_lit 0)
  .leaf)) (nat_lit 66064) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69633) (nat_lit 0)
  .leaf) (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit 69649) (nat_lit 0) (.node (.node .leaf
  (nat_lit 69664) (nat_lit 0) .leaf) (nat_lit 69888) (nat_lit 0) .leaf)))) (nat_lit 69889)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit
  70144) (nat_lit 0) (.node .leaf (nat_lit 73729) (nat_lit 0) .leaf)) (nat_lit 73744) (nat_lit 0)
  (.node (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf) (nat_lit 131073) (nat_lit 0) .leaf))
  (nat_lit 131088) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 131089) (nat_lit 0) .leaf)
  (nat_lit 131104) (nat_lit 0) .leaf) (nat_lit 131328) (nat_lit 0) (.node (.node .leaf (nat_lit
  131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) .leaf))) (nat_lit 131584) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 135168) (nat_lit 0) .leaf) (nat_lit 135169) (nat_lit
  0) .leaf) (nat_lit 135184) (nat_lit 0) (.node (.node .leaf (nat_lit 135424) (nat_lit 0) .leaf)
  (nat_lit 139264) (nat_lit 0) .leaf)) (nat_lit 196608) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 196609) (nat_lit 0) .leaf) (nat_lit 196624) (nat_lit 0) .leaf) (nat_lit 196864)
  (nat_lit 0) (.node (.node .leaf (nat_lit 200704) (nat_lit 0) .leaf) (nat_lit 262144) (nat_lit 0)
  .leaf)))))
/-- The same exponents as lists. -/
noncomputable def E4 : List (List ℕ) := (keysK tE4).map (digsK 5)
/-- The rows of the class 4, with the losses. -/
def U4 : List (List ℤ) := [[-1, 0, 0, 0, 1], [0, 0, 0, 1, -1, 1], [1, 0, 1, 0, -1, 1], [1, 1, 0,
  0, -1, 1], [1, 1, 1, 0,
  -2, 1], [-1, -1, -1, -1, 4], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 4. -/
def S4 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 1], [[1, 0, 0, 0, 1], [1, 0, 0, 3, 1],
  [1, 0, 3, 0, 1], [1, 3, 0, 0, 1]]), ([1,
  0, 1, 0, -1, 1], [[0, 0, 1, 0, 1], [0, 0, 1, 3, 1], [0, 3, 1, 0, 1]]), ([1, 1, 0, 0, -1, 1],
  [[0, 1, 1, 0, 1], [0, 1, 1, 2, 1], [0, 1, 3, 0, 1]]), ([1, 1, 1, 0, -2, 1], [[1, 0, 1, 0, 1],
  [1, 0, 1, 2, 1], [1, 1, 0, 0, 1], [1, 1, 0, 2, 1]]), ([0, 0, 0, 1, -1, 1], [[0, 1, 1, 1, 1], [0,
  1, 2, 1, 1], [0, 2, 1, 1, 1], [1, 0, 1, 1, 1], [1, 0, 2, 1, 1], [1, 1, 0, 1, 1], [1, 2, 0, 1,
  1]])]
theorem ok4 : FacetFamily.Ok 4 (A4.map fun a => (a, 1)) U4 ![7, 10, 10, 14] 11 4 S4 :=
  by decide +kernel
/-- The facet family of the class 4. -/
noncomputable def F4 : FacetFamily 4 := FacetFamily.ofCheck (A4.map fun a => (a, 1)) U4 _ _ 4 S4
  ok4
/-- The packed raises of the exponents. -/
def As4 : List ℕ := [(nat_lit 69004693504), (nat_lit 69273198592), (nat_lit 73031221504), (nat_lit
  73282879489),
  (nat_lit 73299726592), (nat_lit 73551384577), (nat_lit 77326254592), (nat_lit 77577912577),
  (nat_lit 137724170256), (nat_lit 141750698256), (nat_lit 142002356241)]
/-- The packed raises of all exponents. -/
def Es4 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 69004693504)), ((nat_lit 0), (nat_lit
  69273198592)), ((nat_lit 0),
  (nat_lit 73031221504)), ((nat_lit 0), (nat_lit 73282879489)), ((nat_lit 0), (nat_lit
  73299726592)), ((nat_lit 0), (nat_lit 73551384577)), ((nat_lit 0), (nat_lit 77326254592)),
  ((nat_lit 0), (nat_lit 77577912577)), ((nat_lit 0), (nat_lit 137724170256)), ((nat_lit 0),
  (nat_lit 141750698256)), ((nat_lit 0), (nat_lit 142002356241)), ((nat_lit 65536), (nat_lit
  285286656)), ((nat_lit 65536), (nat_lit 553791744)), ((nat_lit 65536), (nat_lit 4311814656)),
  ((nat_lit 65536), (nat_lit 4563472641)), ((nat_lit 65536), (nat_lit 4580319744)), ((nat_lit
  65536), (nat_lit 4831977729)), ((nat_lit 65536), (nat_lit 8606847744)), ((nat_lit 65536),
  (nat_lit 8858505729)), ((nat_lit 65536), (nat_lit 68736258320)), ((nat_lit 65536), (nat_lit
  68987916305)), ((nat_lit 65536), (nat_lit 69004763408)), ((nat_lit 65536), (nat_lit
  69256421393)), ((nat_lit 65536), (nat_lit 73014444305)), ((nat_lit 65536), (nat_lit
  73031291408)), ((nat_lit 65536), (nat_lit 73282949393)), ((nat_lit 65536), (nat_lit
  77309477393)), ((nat_lit 65536), (nat_lit 137455735072)), ((nat_lit 65536), (nat_lit
  137707393057)), ((nat_lit 65536), (nat_lit 141733921057)), ((nat_lit 131072), (nat_lit
  16851472)), ((nat_lit 131072), (nat_lit 268509457)), ((nat_lit 131072), (nat_lit 285356560)),
  ((nat_lit 131072), (nat_lit 537014545)), ((nat_lit 131072), (nat_lit 4295037457)), ((nat_lit
  131072), (nat_lit 4311884560)), ((nat_lit 131072), (nat_lit 4563542545)), ((nat_lit 131072),
  (nat_lit 8590070545)), ((nat_lit 131072), (nat_lit 68719481121)), ((nat_lit 131072), (nat_lit
  68736328224)), ((nat_lit 131072), (nat_lit 68987986209)), ((nat_lit 131072), (nat_lit
  73014514209)), ((nat_lit 131072), (nat_lit 137438957873)), ((nat_lit 196608), (nat_lit 74273)),
  ((nat_lit 196608), (nat_lit 16921376)), ((nat_lit 196608), (nat_lit 268579361)), ((nat_lit
  196608), (nat_lit 4295107361)), ((nat_lit 196608), (nat_lit 68719551025)), ((nat_lit 262144),
  (nat_lit 144177))]
/-- The packed raises of the exponents of numerators. -/
def Et4 : List (ℕ × ℕ) := [((nat_lit 65536), (nat_lit 285286656)), ((nat_lit 65536), (nat_lit
  553791744)), ((nat_lit
  65536), (nat_lit 4311814656)), ((nat_lit 65536), (nat_lit 4563472641)), ((nat_lit 65536),
  (nat_lit 4580319744)), ((nat_lit 65536), (nat_lit 4831977729)), ((nat_lit 65536), (nat_lit
  8606847744)), ((nat_lit 65536), (nat_lit 8858505729)), ((nat_lit 65536), (nat_lit 68736258320)),
  ((nat_lit 65536), (nat_lit 68987916305)), ((nat_lit 65536), (nat_lit 69004763408)), ((nat_lit
  65536), (nat_lit 69256421393)), ((nat_lit 65536), (nat_lit 73014444305)), ((nat_lit 65536),
  (nat_lit 73031291408)), ((nat_lit 65536), (nat_lit 73282949393)), ((nat_lit 65536), (nat_lit
  77309477393)), ((nat_lit 65536), (nat_lit 137455735072)), ((nat_lit 65536), (nat_lit
  137707393057)), ((nat_lit 65536), (nat_lit 141733921057)), ((nat_lit 131072), (nat_lit
  16851472)), ((nat_lit 131072), (nat_lit 268509457)), ((nat_lit 131072), (nat_lit 285356560)),
  ((nat_lit 131072), (nat_lit 537014545)), ((nat_lit 131072), (nat_lit 4295037457)), ((nat_lit
  131072), (nat_lit 4311884560)), ((nat_lit 131072), (nat_lit 4563542545)), ((nat_lit 131072),
  (nat_lit 8590070545)), ((nat_lit 131072), (nat_lit 68719481121)), ((nat_lit 131072), (nat_lit
  68736328224)), ((nat_lit 131072), (nat_lit 68987986209)), ((nat_lit 131072), (nat_lit
  73014514209)), ((nat_lit 131072), (nat_lit 137438957873)), ((nat_lit 196608), (nat_lit 74273)),
  ((nat_lit 196608), (nat_lit 16921376)), ((nat_lit 196608), (nat_lit 268579361)), ((nat_lit
  196608), (nat_lit 4295107361)), ((nat_lit 196608), (nat_lit 68719551025)), ((nat_lit 262144),
  (nat_lit 144177))]
/-- The rows as pairs of natural numbers. -/
def V4 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C4 : Cols := ⟨[(nat_lit 1151796705286422527), (nat_lit 1180590495918089830400), (nat_lit
  1208925818489828780539904), (nat_lit 1237940039284254374992282624), (nat_lit 4501399529323521),
  (nat_lit 1100586419200)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 16847103), (nat_lit 268505088), (nat_lit 4295033088), (nat_lit
  68719476752), (nat_lit 0), (nat_lit 69904)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 135439), (nat_lit 0)]⟩
/-! ### The class 5: 4 lines -/

/-- The exponents of the class 5. -/
noncomputable def A5 : List (List ℕ) := [(nat_lit 273), (nat_lit 529), (nat_lit 4113), (nat_lit
  4353), (nat_lit 4368), (nat_lit 4369),
  (nat_lit 4609), (nat_lit 4624), (nat_lit 8209), (nat_lit 8449), (nat_lit 8464)].map (digsK 4)
/-- The exponents of the class 5 with the total power of the variables off the face, packed. -/
def tE5 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 273)
  (nat_lit 0) .leaf) (nat_lit 529)
  (nat_lit 0) .leaf) (nat_lit 4113) (nat_lit 0) (.node (.node .leaf (nat_lit 4353) (nat_lit 0)
  .leaf) (nat_lit 4368) (nat_lit 0) .leaf)) (nat_lit 4369) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 4609) (nat_lit 0) .leaf) (nat_lit 4624) (nat_lit 0) .leaf) (nat_lit 8209) (nat_lit 0)
  (.node (.node .leaf (nat_lit 8449) (nat_lit 0) .leaf) (nat_lit 8464) (nat_lit 0) .leaf)))
  (nat_lit 65553) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) .leaf) (nat_lit 65809) (nat_lit 0) (.node (.node .leaf (nat_lit
  66049) (nat_lit 0) .leaf) (nat_lit 66064) (nat_lit 0) .leaf)) (nat_lit 69633) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit 69649) (nat_lit 0) .leaf)
  (nat_lit 69888) (nat_lit 0) (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf)))) (nat_lit 69904)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 70144) (nat_lit 0) .leaf) (nat_lit
  73729) (nat_lit 0) .leaf) (nat_lit 73744) (nat_lit 0) (.node (.node .leaf (nat_lit 73984)
  (nat_lit 0) .leaf) (nat_lit 131073) (nat_lit 0) .leaf)) (nat_lit 131088) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 131089) (nat_lit 0) .leaf) (nat_lit 131328) (nat_lit 0) .leaf)
  (nat_lit 131329) (nat_lit 0) (.node (.node .leaf (nat_lit 131344) (nat_lit 0) .leaf) (nat_lit
  131584) (nat_lit 0) .leaf))) (nat_lit 135168) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 135169) (nat_lit 0) .leaf) (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit 135424)
  (nat_lit 0) (.node (.node .leaf (nat_lit 139264) (nat_lit 0) .leaf) (nat_lit 196608) (nat_lit 0)
  .leaf)) (nat_lit 196609) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 196624) (nat_lit 0)
  .leaf) (nat_lit 196864) (nat_lit 0) .leaf) (nat_lit 200704) (nat_lit 0) (.node .leaf (nat_lit
  262144) (nat_lit 0) .leaf)))))
/-- The same exponents as lists. -/
noncomputable def E5 : List (List ℕ) := (keysK tE5).map (digsK 5)
/-- The rows of the class 5, with the losses. -/
def U5 : List (List ℤ) := [[-1, 0, 0, 0, 1], [0, -1, 0, 0, 1], [1, 1, 0, 0, -1, 1], [1, 1, 0, 1,
  -2, 1], [1, 1, 1, 0, -2,
  1], [1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, 4], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0],
  [0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 5. -/
def S5 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 1], [[1, 0, 0, 0, 1], [1, 0, 0, 3, 1],
  [1, 0, 3, 0, 1], [1, 3, 0, 0, 1]]), ([1,
  1, 0, 0, -1, 1], [[0, 1, 0, 0, 1], [0, 1, 0, 3, 1], [0, 1, 3, 0, 1]]), ([0, -1, 0, 0, 1], [[1,
  1, 0, 0, 1], [1, 1, 0, 2, 1], [1, 1, 2, 0, 1]]), ([1, 1, 0, 1, -2, 1], [[0, 1, 0, 1, 1], [0, 1,
  2, 1, 1], [1, 0, 0, 1, 1], [1, 0, 2, 1, 1]]), ([1, 1, 1, 0, -2, 1], [[0, 1, 1, 1, 1], [0, 1, 1,
  2, 1], [1, 0, 1, 1, 1], [1, 0, 1, 2, 1]]), ([1, 1, 1, 1, -3, 1], [[1, 1, 0, 1, 1], [1, 1, 1, 0,
  1]])]
theorem ok5 : FacetFamily.Ok 4 (A5.map fun a => (a, 1)) U5 ![8, 8, 12, 12] 11 4 S5 :=
  by decide +kernel
/-- The facet family of the class 5. -/
noncomputable def F5 : FacetFamily 4 := FacetFamily.ofCheck (A5.map fun a => (a, 1)) U5 _ _ 4 S5
  ok5
/-- The packed raises of the exponents. -/
def As5 : List ℕ := [(nat_lit 73282945280), (nat_lit 142003536128), (nat_lit 1104075034880),
  (nat_lit
  1168499539984), (nat_lit 1172526071809), (nat_lit 1172795625728), (nat_lit 1237220130832),
  (nat_lit 1241246662657), (nat_lit 2203587715328), (nat_lit 2268012220432), (nat_lit
  2272038752257)]
/-- The packed raises of all exponents. -/
def Es5 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 73282945280)), ((nat_lit 0), (nat_lit
  142003536128)), ((nat_lit 0),
  (nat_lit 1104075034880)), ((nat_lit 0), (nat_lit 1168499539984)), ((nat_lit 0), (nat_lit
  1172526071809)), ((nat_lit 0), (nat_lit 1172795625728)), ((nat_lit 0), (nat_lit 1237220130832)),
  ((nat_lit 0), (nat_lit 1241246662657)), ((nat_lit 0), (nat_lit 2203587715328)), ((nat_lit 0),
  (nat_lit 2268012220432)), ((nat_lit 0), (nat_lit 2272038752257)), ((nat_lit 65536), (nat_lit
  4563472896)), ((nat_lit 65536), (nat_lit 68987978000)), ((nat_lit 65536), (nat_lit
  73014509825)), ((nat_lit 65536), (nat_lit 73284063744)), ((nat_lit 65536), (nat_lit
  137708568848)), ((nat_lit 65536), (nat_lit 141735100673)), ((nat_lit 65536), (nat_lit
  1099780067600)), ((nat_lit 65536), (nat_lit 1103806599425)), ((nat_lit 65536), (nat_lit
  1104076153344)), ((nat_lit 65536), (nat_lit 1168231104529)), ((nat_lit 65536), (nat_lit
  1168500658448)), ((nat_lit 65536), (nat_lit 1172527190273)), ((nat_lit 65536), (nat_lit
  1236951695377)), ((nat_lit 65536), (nat_lit 2199292748048)), ((nat_lit 65536), (nat_lit
  2203319279873)), ((nat_lit 65536), (nat_lit 2267743784977)), ((nat_lit 131072), (nat_lit
  268505616)), ((nat_lit 131072), (nat_lit 4295037441)), ((nat_lit 131072), (nat_lit 4564591360)),
  ((nat_lit 131072), (nat_lit 68719542545)), ((nat_lit 131072), (nat_lit 68989096464)), ((nat_lit
  131072), (nat_lit 73015628289)), ((nat_lit 131072), (nat_lit 137440133393)), ((nat_lit 131072),
  (nat_lit 1099511632145)), ((nat_lit 131072), (nat_lit 1099781186064)), ((nat_lit 131072),
  (nat_lit 1103807717889)), ((nat_lit 131072), (nat_lit 1168232222993)), ((nat_lit 131072),
  (nat_lit 2199024312593)), ((nat_lit 196608), (nat_lit 70161)), ((nat_lit 196608), (nat_lit
  269624080)), ((nat_lit 196608), (nat_lit 4296155905)), ((nat_lit 196608), (nat_lit
  68720661009)), ((nat_lit 196608), (nat_lit 1099512750609)), ((nat_lit 262144), (nat_lit
  1188625))]
/-- The packed raises of the exponents of numerators. -/
def Et5 : List (ℕ × ℕ) := [((nat_lit 65536), (nat_lit 4563472896)), ((nat_lit 65536), (nat_lit
  68987978000)), ((nat_lit
  65536), (nat_lit 73014509825)), ((nat_lit 65536), (nat_lit 73284063744)), ((nat_lit 65536),
  (nat_lit 137708568848)), ((nat_lit 65536), (nat_lit 141735100673)), ((nat_lit 65536), (nat_lit
  1099780067600)), ((nat_lit 65536), (nat_lit 1103806599425)), ((nat_lit 65536), (nat_lit
  1104076153344)), ((nat_lit 65536), (nat_lit 1168231104529)), ((nat_lit 65536), (nat_lit
  1168500658448)), ((nat_lit 65536), (nat_lit 1172527190273)), ((nat_lit 65536), (nat_lit
  1236951695377)), ((nat_lit 65536), (nat_lit 2199292748048)), ((nat_lit 65536), (nat_lit
  2203319279873)), ((nat_lit 65536), (nat_lit 2267743784977)), ((nat_lit 131072), (nat_lit
  268505616)), ((nat_lit 131072), (nat_lit 4295037441)), ((nat_lit 131072), (nat_lit 4564591360)),
  ((nat_lit 131072), (nat_lit 68719542545)), ((nat_lit 131072), (nat_lit 68989096464)), ((nat_lit
  131072), (nat_lit 73015628289)), ((nat_lit 131072), (nat_lit 137440133393)), ((nat_lit 131072),
  (nat_lit 1099511632145)), ((nat_lit 131072), (nat_lit 1099781186064)), ((nat_lit 131072),
  (nat_lit 1103807717889)), ((nat_lit 131072), (nat_lit 1168232222993)), ((nat_lit 131072),
  (nat_lit 2199024312593)), ((nat_lit 196608), (nat_lit 70161)), ((nat_lit 196608), (nat_lit
  269624080)), ((nat_lit 196608), (nat_lit 4296155905)), ((nat_lit 196608), (nat_lit
  68720661009)), ((nat_lit 196608), (nat_lit 1099512750609)), ((nat_lit 262144), (nat_lit
  1188625))]
/-- The rows as pairs of natural numbers. -/
def V5 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C5 : Cols := ⟨[(nat_lit 1179439826213297717247), (nat_lit 1208924667820125061118976), (nat_lit
  1237940038133585769710747648), (nat_lit 1267650600227077605893076942848), (nat_lit
  4608306117535073281), (nat_lit 1127000493260800)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 269553919), (nat_lit 4296085744), (nat_lit
  68720590848), (nat_lit 1099512680448), (nat_lit 0), (nat_lit 1118464)], [(nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 3285231), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
