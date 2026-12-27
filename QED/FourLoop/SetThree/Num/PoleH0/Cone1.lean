/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleCodes

/-!
# Classes of faces: exponents and rows

For the classes 0 to 6 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleH0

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
/-! ### The class 1: 4 lines -/

/-- The exponents of the class 1. -/
noncomputable def A1 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit 4609),
  (nat_lit 4624), (nat_lit 8449), (nat_lit 8464)].map (digsK 4)
/-- The exponents of the class 1 with the total power of the variables off the face, packed. -/
def tE1 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4353)
  (nat_lit 0) .leaf) (nat_lit 4354)
  (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) (.node (.node .leaf (nat_lit 4369) (nat_lit 0)
  .leaf) (nat_lit 4384) (nat_lit 0) .leaf)) (nat_lit 4609) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 4624) (nat_lit 0) .leaf) (nat_lit 8449) (nat_lit 0) .leaf) (nat_lit 8464) (nat_lit 0)
  (.node (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf) (nat_lit 65794) (nat_lit 0) .leaf)))
  (nat_lit 65808) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 65809) (nat_lit 0) .leaf)
  (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 66049) (nat_lit 0) (.node (.node .leaf (nat_lit
  66064) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0) .leaf)) (nat_lit 69634) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit 69649) (nat_lit 0) .leaf)
  (nat_lit 69664) (nat_lit 0) (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf)))) (nat_lit 69889)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit
  70144) (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit 0) (.node (.node .leaf (nat_lit 73744)
  (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) .leaf)) (nat_lit 131073) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 131074) (nat_lit 0) .leaf) (nat_lit 131088) (nat_lit 0) .leaf)
  (nat_lit 131089) (nat_lit 0) (.node .leaf (nat_lit 131104) (nat_lit 0) .leaf))) (nat_lit 131328)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit
  131344) (nat_lit 0) .leaf) (nat_lit 131584) (nat_lit 0) (.node (.node .leaf (nat_lit 135168)
  (nat_lit 0) .leaf) (nat_lit 135169) (nat_lit 0) .leaf)) (nat_lit 135184) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit 139264) (nat_lit 0) .leaf)
  (nat_lit 196608) (nat_lit 0) (.node .leaf (nat_lit 196609) (nat_lit 0) .leaf)))))
/-- The same exponents as lists. -/
noncomputable def E1 : List (List ℕ) := (keysK tE1).map (digsK 5)
/-- The rows of the class 1, with the losses. -/
def U1 : List (List ℤ) := [[0, 0, 0, 1, -1, 1], [0, 0, 1, 0, -1, 1], [1, 1, 0, 0, -1, 1], [-1, -1,
  -1, -1, 4], [0, 1, 0,
  0, 0], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 1. -/
def S1 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 1, -1, 1], [[0, 0, 0, 1, 1], [0, 0, 3, 1,
  1], [0, 3, 0, 1, 1], [3, 0, 0, 1, 1]]),
  ([0, 0, 1, 0, -1, 1], [[0, 0, 1, 1, 1], [0, 0, 1, 3, 1], [0, 2, 1, 1, 1], [2, 0, 1, 1, 1]]),
  ([1, 1, 0, 0, -1, 1], [[0, 1, 1, 1, 1], [0, 1, 1, 2, 1], [0, 1, 2, 1, 1], [1, 0, 1, 1, 1], [1,
  0, 1, 2, 1], [1, 0, 2, 1, 1]])]
theorem ok1 : FacetFamily.Ok 4 (A1.map fun a => (a, 1)) U1 ![6, 6, 11, 11] 9 4 S1 :=
  by decide +kernel
/-- The facet family of the class 1. -/
noncomputable def F1 : FacetFamily 4 := FacetFamily.ofCheck (A1.map fun a => (a, 1)) U1 _ _ 4 S1
  ok1
/-! ### The class 2: 4 lines -/

/-- The exponents of the class 2. -/
noncomputable def A2 : List (List ℕ) := [(nat_lit 4113), (nat_lit 4129), (nat_lit 4353), (nat_lit
  4368), (nat_lit 4369), (nat_lit 4384),
  (nat_lit 4609), (nat_lit 4624), (nat_lit 8209), (nat_lit 8449), (nat_lit 8464)].map (digsK 4)
/-- The exponents of the class 2 with the total power of the variables off the face, packed. -/
def tE2 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4113)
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
noncomputable def E2 : List (List ℕ) := (keysK tE2).map (digsK 5)
/-- The rows of the class 2, with the losses. -/
def U2 : List (List ℤ) := [[-1, 0, 0, 0, 1], [0, 0, 0, 1, -1, 1], [1, 0, 1, 0, -1, 1], [1, 1, 0,
  0, -1, 1], [1, 1, 1, 0,
  -2, 1], [-1, -1, -1, -1, 4], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 2. -/
def S2 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 1], [[1, 0, 0, 0, 1], [1, 0, 0, 3, 1],
  [1, 0, 3, 0, 1], [1, 3, 0, 0, 1]]), ([1,
  0, 1, 0, -1, 1], [[0, 0, 1, 0, 1], [0, 0, 1, 3, 1], [0, 3, 1, 0, 1]]), ([1, 1, 0, 0, -1, 1],
  [[0, 1, 1, 0, 1], [0, 1, 1, 2, 1], [0, 1, 3, 0, 1]]), ([1, 1, 1, 0, -2, 1], [[1, 0, 1, 0, 1],
  [1, 0, 1, 2, 1], [1, 1, 0, 0, 1], [1, 1, 0, 2, 1]]), ([0, 0, 0, 1, -1, 1], [[0, 1, 1, 1, 1], [0,
  1, 2, 1, 1], [0, 2, 1, 1, 1], [1, 0, 1, 1, 1], [1, 0, 2, 1, 1], [1, 1, 0, 1, 1], [1, 2, 0, 1,
  1]])]
theorem ok2 : FacetFamily.Ok 4 (A2.map fun a => (a, 1)) U2 ![7, 10, 10, 14] 11 4 S2 :=
  by decide +kernel
/-- The facet family of the class 2. -/
noncomputable def F2 : FacetFamily 4 := FacetFamily.ofCheck (A2.map fun a => (a, 1)) U2 _ _ 4 S2
  ok2
/-! ### The class 3: 4 lines -/

/-- The exponents of the class 3. -/
noncomputable def A3 : List (List ℕ) := [(nat_lit 273), (nat_lit 529), (nat_lit 4113), (nat_lit
  4353), (nat_lit 4368), (nat_lit 4369),
  (nat_lit 4609), (nat_lit 4624), (nat_lit 8209), (nat_lit 8449), (nat_lit 8464)].map (digsK 4)
/-- The exponents of the class 3 with the total power of the variables off the face, packed. -/
def tE3 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 273)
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
noncomputable def E3 : List (List ℕ) := (keysK tE3).map (digsK 5)
/-- The rows of the class 3, with the losses. -/
def U3 : List (List ℤ) := [[-1, 0, 0, 0, 1], [0, -1, 0, 0, 1], [1, 1, 0, 0, -1, 1], [1, 1, 0, 1,
  -2, 1], [1, 1, 1, 0, -2,
  1], [1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, 4], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0],
  [0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 3. -/
def S3 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 1], [[1, 0, 0, 0, 1], [1, 0, 0, 3, 1],
  [1, 0, 3, 0, 1], [1, 3, 0, 0, 1]]), ([1,
  1, 0, 0, -1, 1], [[0, 1, 0, 0, 1], [0, 1, 0, 3, 1], [0, 1, 3, 0, 1]]), ([0, -1, 0, 0, 1], [[1,
  1, 0, 0, 1], [1, 1, 0, 2, 1], [1, 1, 2, 0, 1]]), ([1, 1, 0, 1, -2, 1], [[0, 1, 0, 1, 1], [0, 1,
  2, 1, 1], [1, 0, 0, 1, 1], [1, 0, 2, 1, 1]]), ([1, 1, 1, 0, -2, 1], [[0, 1, 1, 1, 1], [0, 1, 1,
  2, 1], [1, 0, 1, 1, 1], [1, 0, 1, 2, 1]]), ([1, 1, 1, 1, -3, 1], [[1, 1, 0, 1, 1], [1, 1, 1, 0,
  1]])]
theorem ok3 : FacetFamily.Ok 4 (A3.map fun a => (a, 1)) U3 ![8, 8, 12, 12] 11 4 S3 :=
  by decide +kernel
/-- The facet family of the class 3. -/
noncomputable def F3 : FacetFamily 4 := FacetFamily.ofCheck (A3.map fun a => (a, 1)) U3 _ _ 4 S3
  ok3
/-! ### The class 4: 5 lines -/

/-- The exponents of the class 4. -/
noncomputable def A4 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
  (nat_lit 65809), (nat_lit 65824), (nat_lit
  69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 69888),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit
  131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 4 with the total power of the variables off the face, packed. -/
def tE4 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65809)
  (nat_lit 0) .leaf)) (nat_lit 65824) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69633)
  (nat_lit 0) .leaf) (nat_lit 69634) (nat_lit 0) .leaf) (nat_lit 69648) (nat_lit 0) (.node .leaf
  (nat_lit 69649) (nat_lit 0) .leaf))) (nat_lit 69664) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904)
  (nat_lit 0) (.node .leaf (nat_lit 73729) (nat_lit 0) .leaf)) (nat_lit 73744) (nat_lit 0) (.node
  (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) (.node .leaf
  (nat_lit 131344) (nat_lit 0) .leaf)))) (nat_lit 135169) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit
  1048833) (nat_lit 0) (.node .leaf (nat_lit 1048834) (nat_lit 0) .leaf)) (nat_lit 1048848)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1048849) (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit
  0) (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf))) (nat_lit 1052674) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0)
  .leaf) (nat_lit 1052704) (nat_lit 0) (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf)) (nat_lit
  1052929) (nat_lit 0) (.node (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit 1056769)
  (nat_lit 0) (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf))))) (nat_lit 1057024) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit
  1114114) (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) (.node .leaf (nat_lit 1114129)
  (nat_lit 0) .leaf)) (nat_lit 1114144) (nat_lit 0) (.node (.node .leaf (nat_lit 1114368) (nat_lit
  0) .leaf) (nat_lit 1114369) (nat_lit 0) (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf)))
  (nat_lit 1118208) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1118209) (nat_lit 0)
  .leaf) (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) (.node .leaf (nat_lit
  1122304) (nat_lit 0) .leaf)) (nat_lit 1179649) (nat_lit 0) (.node (.node .leaf (nat_lit 1179664)
  (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit 0) (.node .leaf (nat_lit 1183744) (nat_lit 0)
  .leaf)))) (nat_lit 2097153) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  2097154) (nat_lit 0) .leaf) (nat_lit 2097168) (nat_lit 0) .leaf) (nat_lit 2097169) (nat_lit 0)
  (.node .leaf (nat_lit 2097184) (nat_lit 0) .leaf)) (nat_lit 2097408) (nat_lit 0) (.node (.node
  .leaf (nat_lit 2097409) (nat_lit 0) .leaf) (nat_lit 2101248) (nat_lit 0) (.node .leaf (nat_lit
  2101249) (nat_lit 0) .leaf))) (nat_lit 2101264) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 2105344) (nat_lit 0) .leaf) (nat_lit 2162688) (nat_lit 0) .leaf) (nat_lit 2162689)
  (nat_lit 0) (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf)) (nat_lit 2166784) (nat_lit 0)
  (.node (.node .leaf (nat_lit 2228224) (nat_lit 0) .leaf) (nat_lit 3145728) (nat_lit 0) (.node
  .leaf (nat_lit 3145729) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E4 : List (List ℕ) := (keysK tE4).map (digsK 6)
/-- The rows of the class 4, with the losses. -/
def U4 : List (List ℤ) := [[0, 0, -1, 0, 0, 1], [0, 0, 0, 0, 1, -1, 1], [0, 0, 1, 1, 0, -1, 1],
  [1, 1, 1, 0, 0, -1, 1],
  [1, 1, 1, 1, 0, -2, 1], [-1, -1, -1, -1, -1, 4], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0,
  0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 4. -/
def S4 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 1], [[0, 0, 1, 0, 0, 1], [0, 0, 1, 0,
  3, 1], [0, 0, 1, 3, 0, 1], [0, 3, 1, 0,
  0, 1], [3, 0, 1, 0, 0, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 0, 1], [0, 0, 0, 1, 3, 1],
  [0, 3, 0, 1, 0, 1], [3, 0, 0, 1, 0, 1]]), ([1, 1, 1, 0, 0, -1, 1], [[0, 1, 0, 1, 0, 1], [0, 1,
  0, 1, 2, 1], [0, 1, 0, 3, 0, 1], [1, 0, 0, 1, 0, 1], [1, 0, 0, 1, 2, 1], [1, 0, 0, 3, 0, 1]]),
  ([1, 1, 1, 1, 0, -2, 1], [[0, 0, 1, 1, 0, 1], [0, 0, 1, 1, 2, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1,
  0, 2, 1], [1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 2, 1]]), ([0, 0, 0, 0, 1, -1, 1], [[0, 0, 1, 1, 1,
  1], [0, 0, 1, 2, 1, 1], [0, 1, 0, 1, 1, 1], [0, 1, 0, 2, 1, 1], [0, 1, 1, 0, 1, 1], [0, 2, 0, 1,
  1, 1], [0, 2, 1, 0, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 2, 1, 1], [1, 0, 1, 0, 1, 1], [2, 0, 0,
  1, 1, 1], [2, 0, 1, 0, 1, 1]])]
theorem ok4 : FacetFamily.Ok 5 (A4.map fun a => (a, 1)) U4 ![12, 12, 12, 17, 26] 21 4 S4 :=
  by decide +kernel
/-- The facet family of the class 4. -/
noncomputable def F4 : FacetFamily 5 := FacetFamily.ofCheck (A4.map fun a => (a, 1)) U4 _ _ 4 S4
  ok4
/-! ### The class 5: 5 lines -/

/-- The exponents of the class 5. -/
noncomputable def A5 : List (List ℕ) := [(nat_lit 273), (nat_lit 274), (nat_lit 4113), (nat_lit
  4114), (nat_lit 4368), (nat_lit 4369),
  (nat_lit 8209), (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit 65808), (nat_lit
  65809), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69888),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit
  131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 5 with the total power of the variables off the face, packed. -/
def tE5 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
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
noncomputable def E5 : List (List ℕ) := (keysK tE5).map (digsK 6)
/-- The rows of the class 5, with the losses. -/
def U5 : List (List ℤ) := [[0, -1, 0, 0, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, 1, 1, 0, -1, 1], [0,
  1, 0, 0, 1, -1, 1], [1,
  1, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1], [-1,
  -1, -1, -1, -1, 4], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0,
  0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 5. -/
def S5 : List (List ℤ × List (List ℤ)) := [([0, -1, 0, 0, 0, 1], [[0, 1, 0, 0, 0, 1], [0, 1, 0, 0,
  3, 1], [0, 1, 0, 3, 0, 1], [0, 1, 3, 0,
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
theorem ok5 : FacetFamily.Ok 5 (A5.map fun a => (a, 1)) U5 ![20, 16, 16, 24, 24] 27 4 S5 :=
  by decide +kernel
/-- The facet family of the class 5. -/
noncomputable def F5 : FacetFamily 5 := FacetFamily.ofCheck (A5.map fun a => (a, 1)) U5 _ _ 4 S5
  ok5
/-! ### The class 6: 6 lines -/

/-- The exponents of the class 6. -/
noncomputable def A6 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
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
/-- The exponents of the class 6 with the total power of the variables off the face, packed. -/
def tE6 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) (.node .leaf (nat_lit 4368) (nat_lit 0) .leaf)) (nat_lit 4369)
  (nat_lit 0) (.node (.node .leaf (nat_lit 4384) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0)
  (.node .leaf (nat_lit 65794) (nat_lit 0) .leaf))) (nat_lit 65808) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 65809) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) (.node .leaf
  (nat_lit 69888) (nat_lit 0) .leaf)) (nat_lit 69889) (nat_lit 0) (.node (.node .leaf (nat_lit
  69904) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) .leaf))) (nat_lit 131344) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit 1052673) (nat_lit
  0) (.node .leaf (nat_lit 1052674) (nat_lit 0) .leaf)) (nat_lit 1052688) (nat_lit 0) (.node
  (.node .leaf (nat_lit 1052689) (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) .leaf)) (nat_lit
  1052928) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit
  1052944) (nat_lit 0) (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf)) (nat_lit 1114114)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114129) (nat_lit
  0) .leaf)))) (nat_lit 1114144) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  1114368) (nat_lit 0) .leaf) (nat_lit 1114369) (nat_lit 0) (.node .leaf (nat_lit 1114384)
  (nat_lit 0) .leaf)) (nat_lit 1118208) (nat_lit 0) (.node (.node .leaf (nat_lit 1118209) (nat_lit
  0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node .leaf (nat_lit 1118464) (nat_lit 0) .leaf)))
  (nat_lit 1179649) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf)
  (nat_lit 1179904) (nat_lit 0) (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf)) (nat_lit
  2101249) (nat_lit 0) (.node (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf) (nat_lit 2101504)
  (nat_lit 0) .leaf))) (nat_lit 2162689) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  2162704) (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) (.node .leaf (nat_lit 2166784)
  (nat_lit 0) .leaf)) (nat_lit 16777473) (nat_lit 0) (.node (.node .leaf (nat_lit 16777474)
  (nat_lit 0) .leaf) (nat_lit 16777488) (nat_lit 0) .leaf)) (nat_lit 16777489) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 16777504) (nat_lit 0) .leaf) (nat_lit 16781313) (nat_lit 0) (.node
  .leaf (nat_lit 16781314) (nat_lit 0) .leaf)) (nat_lit 16781328) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16781329) (nat_lit 0) .leaf) (nat_lit 16781344) (nat_lit 0) .leaf))))) (nat_lit
  16781568) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16781569)
  (nat_lit 0) .leaf) (nat_lit 16842753) (nat_lit 0) (.node .leaf (nat_lit 16842754) (nat_lit 0)
  .leaf)) (nat_lit 16842768) (nat_lit 0) (.node (.node .leaf (nat_lit 16842769) (nat_lit 0) .leaf)
  (nat_lit 16842784) (nat_lit 0) (.node .leaf (nat_lit 16843008) (nat_lit 0) .leaf))) (nat_lit
  16843009) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16843024) (nat_lit 0) .leaf) (nat_lit
  16846848) (nat_lit 0) (.node .leaf (nat_lit 16846849) (nat_lit 0) .leaf)) (nat_lit 16846864)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16908289) (nat_lit 0) .leaf) (nat_lit 16908304)
  (nat_lit 0) .leaf))) (nat_lit 16908544) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16912384) (nat_lit 0) .leaf) (nat_lit 17825793) (nat_lit 0) (.node .leaf (nat_lit 17825794)
  (nat_lit 0) .leaf)) (nat_lit 17825808) (nat_lit 0) (.node (.node .leaf (nat_lit 17825809)
  (nat_lit 0) .leaf) (nat_lit 17825824) (nat_lit 0) .leaf)) (nat_lit 17826048) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit 17826064) (nat_lit 0) (.node
  .leaf (nat_lit 17829888) (nat_lit 0) .leaf)) (nat_lit 17829889) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) .leaf)))) (nat_lit
  17891329) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 17891344) (nat_lit 0)
  .leaf) (nat_lit 17891584) (nat_lit 0) (.node .leaf (nat_lit 17895424) (nat_lit 0) .leaf))
  (nat_lit 17956864) (nat_lit 0) (.node (.node .leaf (nat_lit 18874369) (nat_lit 0) .leaf)
  (nat_lit 18874384) (nat_lit 0) (.node .leaf (nat_lit 18874624) (nat_lit 0) .leaf))) (nat_lit
  18878464) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 18939904) (nat_lit 0) .leaf) (nat_lit
  33554433) (nat_lit 0) (.node .leaf (nat_lit 33554434) (nat_lit 0) .leaf)) (nat_lit 33554448)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33554449) (nat_lit 0) .leaf) (nat_lit 33554464)
  (nat_lit 0) .leaf))) (nat_lit 33554688) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  33554689) (nat_lit 0) .leaf) (nat_lit 33558528) (nat_lit 0) (.node .leaf (nat_lit 33558529)
  (nat_lit 0) .leaf)) (nat_lit 33619968) (nat_lit 0) (.node (.node .leaf (nat_lit 33619969)
  (nat_lit 0) .leaf) (nat_lit 33619984) (nat_lit 0) .leaf)) (nat_lit 33685504) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 34603008) (nat_lit 0) .leaf) (nat_lit 34603009) (nat_lit 0) (.node
  .leaf (nat_lit 34603024) (nat_lit 0) .leaf)) (nat_lit 35651584) (nat_lit 0) (.node (.node .leaf
  (nat_lit 50331648) (nat_lit 0) .leaf) (nat_lit 50331649) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E6 : List (List ℕ) := (keysK tE6).map (digsK 7)
/-- The rows of the class 6, with the losses. -/
def U6 : List (List ℤ) := [[0, 0, -1, 0, 0, 0, 1], [0, 0, 0, -1, 0, 0, 1], [0, 0, 0, 1, 1, 0, -1,
  1], [0, 0, 1, 0, 0, 1,
  -1, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1,
  1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 6. -/
def S6 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 0, 1], [[0, 0, 1, 0, 0, 0, 1], [0, 0,
  1, 0, 0, 3, 1], [0, 0, 1, 0, 3, 0, 1],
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
theorem ok6 : FacetFamily.Ok 6 (A6.map fun a => (a, 1)) U6 ![24, 24, 26, 26, 38, 38] 47 4 S6 :=
  by decide +kernel
/-- The facet family of the class 6. -/
noncomputable def F6 : FacetFamily 6 := FacetFamily.ofCheck (A6.map fun a => (a, 1)) U6 _ _ 4 S6
  ok6

end QED.FourLoop.SetThree.Num.PoleH0
