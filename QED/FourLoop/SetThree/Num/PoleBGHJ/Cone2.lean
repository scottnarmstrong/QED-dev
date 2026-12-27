/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 6 to 9 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-! ### The class 6: 4 lines -/

/-- The exponents of the class 6. -/
noncomputable def A6 : List (List ℕ) := [(nat_lit 4113), (nat_lit 4114), (nat_lit 4129), (nat_lit
  4353), (nat_lit 4354), (nat_lit 4368),
  (nat_lit 4369), (nat_lit 4384), (nat_lit 4609), (nat_lit 4624), (nat_lit 8209), (nat_lit 8449),
  (nat_lit 8464)].map (digsK 4)
/-- The exponents of the class 6 with the total power of the variables off the face, packed. -/
def tE6 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4113)
  (nat_lit 0) .leaf) (nat_lit 4114)
  (nat_lit 0) (.node .leaf (nat_lit 4129) (nat_lit 0) .leaf)) (nat_lit 4353) (nat_lit 0) (.node
  (.node .leaf (nat_lit 4354) (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) .leaf)) (nat_lit 4369)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 4384) (nat_lit 0) .leaf) (nat_lit 4609) (nat_lit
  0) (.node .leaf (nat_lit 4624) (nat_lit 0) .leaf)) (nat_lit 8209) (nat_lit 0) (.node (.node
  .leaf (nat_lit 8449) (nat_lit 0) .leaf) (nat_lit 8464) (nat_lit 0) .leaf))) (nat_lit 65553)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 65554) (nat_lit 0) .leaf) (nat_lit 65569)
  (nat_lit 0) (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf)) (nat_lit 65794) (nat_lit 0) (.node
  (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf) (nat_lit 65809) (nat_lit 0) .leaf)) (nat_lit
  65824) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 66049) (nat_lit 0) .leaf) (nat_lit 66064)
  (nat_lit 0) (.node .leaf (nat_lit 69633) (nat_lit 0) .leaf)) (nat_lit 69634) (nat_lit 0) (.node
  (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit 69649) (nat_lit 0) .leaf)))) (nat_lit
  69664) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf)
  (nat_lit 69889) (nat_lit 0) (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf)) (nat_lit 70144)
  (nat_lit 0) (.node (.node .leaf (nat_lit 73729) (nat_lit 0) .leaf) (nat_lit 73744) (nat_lit 0)
  .leaf)) (nat_lit 73984) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 131073) (nat_lit 0)
  .leaf) (nat_lit 131074) (nat_lit 0) (.node .leaf (nat_lit 131088) (nat_lit 0) .leaf)) (nat_lit
  131089) (nat_lit 0) (.node (.node .leaf (nat_lit 131104) (nat_lit 0) .leaf) (nat_lit 131328)
  (nat_lit 0) .leaf))) (nat_lit 131329) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  131344) (nat_lit 0) .leaf) (nat_lit 131584) (nat_lit 0) (.node .leaf (nat_lit 135168) (nat_lit
  0) .leaf)) (nat_lit 135169) (nat_lit 0) (.node (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf)
  (nat_lit 135424) (nat_lit 0) .leaf)) (nat_lit 139264) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 196608) (nat_lit 0) .leaf) (nat_lit 196609) (nat_lit 0) (.node .leaf (nat_lit 196624)
  (nat_lit 0) .leaf)) (nat_lit 196864) (nat_lit 0) (.node (.node .leaf (nat_lit 200704) (nat_lit
  0) .leaf) (nat_lit 262144) (nat_lit 0) .leaf)))))
/-- The same exponents as lists. -/
noncomputable def E6 : List (List ℕ) := (keysK tE6).map (digsK 5)
/-- The rows of the class 6, with the losses. -/
def U6 : List (List ℤ) := [[0, 0, 0, 1, -1, 1], [0, 1, 1, 0, -1, 1], [1, 0, 1, 0, -1, 1], [1, 1,
  0, 0, -1, 1], [1, 1, 1,
  0, -2, 1], [-1, -1, -1, -1, 4], [0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 1,
  0]]
/-- The completeness of the rows of the class 6. -/
def S6 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 1, -1, 1], [[0, 0, 0, 1, 1], [0, 0, 3, 1,
  1], [0, 3, 0, 1, 1], [3, 0, 0, 1, 1]]),
  ([0, 1, 1, 0, -1, 1], [[0, 0, 1, 1, 1], [0, 0, 1, 3, 1], [0, 1, 0, 1, 1], [0, 1, 0, 3, 1], [2,
  0, 1, 1, 1], [2, 1, 0, 1, 1]]), ([1, 0, 1, 0, -1, 1], [[0, 2, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1,
  0, 2, 1], [1, 2, 0, 1, 1]]), ([1, 1, 1, 0, -2, 1], [[0, 0, 2, 1, 1], [0, 0, 2, 2, 1], [0, 1, 1,
  1, 1], [0, 1, 1, 2, 1], [1, 0, 1, 1, 1], [1, 0, 1, 2, 1]]), ([1, 1, 0, 0, -1, 1], [[0, 1, 2, 1,
  1], [1, 0, 2, 1, 1]])]
theorem ok6 : FacetFamily.Ok 4 (A6.map fun a => (a, 1)) U6 ![11, 11, 11, 16] 13 4 S6 :=
  by decide +kernel
/-- The facet family of the class 6. -/
noncomputable def F6 : FacetFamily 4 := FacetFamily.ofCheck (A6.map fun a => (a, 1)) U6 _ _ 4 S6
  ok6
/-- The packed raises of the exponents. -/
def As6 : List ℕ := [(nat_lit 73282883584), (nat_lit 77577920768), (nat_lit 73551388688), (nat_lit
  73031221504),
  (nat_lit 77326258688), (nat_lit 69004689424), (nat_lit 73299726608), (nat_lit 69273194528),
  (nat_lit 73048064528), (nat_lit 69021532448), (nat_lit 142002360321), (nat_lit 141750698241),
  (nat_lit 137724166161)]
/-- The packed raises of all exponents. -/
def Es6 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 73282883584)), ((nat_lit 0), (nat_lit
  77577920768)), ((nat_lit 0),
  (nat_lit 73551388688)), ((nat_lit 0), (nat_lit 73031221504)), ((nat_lit 0), (nat_lit
  77326258688)), ((nat_lit 0), (nat_lit 69004689424)), ((nat_lit 0), (nat_lit 73299726608)),
  ((nat_lit 0), (nat_lit 69273194528)), ((nat_lit 0), (nat_lit 73048064528)), ((nat_lit 0),
  (nat_lit 69021532448)), ((nat_lit 0), (nat_lit 142002360321)), ((nat_lit 0), (nat_lit
  141750698241)), ((nat_lit 0), (nat_lit 137724166161)), ((nat_lit 65536), (nat_lit 4563476752)),
  ((nat_lit 65536), (nat_lit 8858513936)), ((nat_lit 65536), (nat_lit 4831981856)), ((nat_lit
  65536), (nat_lit 4311814672)), ((nat_lit 65536), (nat_lit 8606851856)), ((nat_lit 65536),
  (nat_lit 285282592)), ((nat_lit 65536), (nat_lit 4580319776)), ((nat_lit 65536), (nat_lit
  553787696)), ((nat_lit 65536), (nat_lit 4328657696)), ((nat_lit 65536), (nat_lit 302125616)),
  ((nat_lit 65536), (nat_lit 73014448385)), ((nat_lit 65536), (nat_lit 77309485569)), ((nat_lit
  65536), (nat_lit 68987916305)), ((nat_lit 65536), (nat_lit 73282953489)), ((nat_lit 65536),
  (nat_lit 69256421409)), ((nat_lit 65536), (nat_lit 68736254225)), ((nat_lit 65536), (nat_lit
  73031291409)), ((nat_lit 65536), (nat_lit 69004759329)), ((nat_lit 65536), (nat_lit
  68753097249)), ((nat_lit 65536), (nat_lit 141733925122)), ((nat_lit 65536), (nat_lit
  137707393042)), ((nat_lit 65536), (nat_lit 137455730962)), ((nat_lit 131072), (nat_lit
  4295041553)), ((nat_lit 131072), (nat_lit 8590078737)), ((nat_lit 131072), (nat_lit 268509473)),
  ((nat_lit 131072), (nat_lit 4563546657)), ((nat_lit 131072), (nat_lit 537014577)), ((nat_lit
  131072), (nat_lit 16847393)), ((nat_lit 131072), (nat_lit 4311884577)), ((nat_lit 131072),
  (nat_lit 285352497)), ((nat_lit 131072), (nat_lit 33690417)), ((nat_lit 131072), (nat_lit
  68719481106)), ((nat_lit 131072), (nat_lit 73014518290)), ((nat_lit 131072), (nat_lit
  68987986210)), ((nat_lit 131072), (nat_lit 68736324130)), ((nat_lit 131072), (nat_lit
  137438957843)), ((nat_lit 196608), (nat_lit 74274)), ((nat_lit 196608), (nat_lit 4295111458)),
  ((nat_lit 196608), (nat_lit 268579378)), ((nat_lit 196608), (nat_lit 16917298)), ((nat_lit
  196608), (nat_lit 68719551011)), ((nat_lit 262144), (nat_lit 144179))]
/-- The packed raises of the exponents of numerators. -/
def Et6 : List (ℕ × ℕ) := [((nat_lit 65536), (nat_lit 4563476752)), ((nat_lit 65536), (nat_lit
  8858513936)), ((nat_lit
  65536), (nat_lit 4831981856)), ((nat_lit 65536), (nat_lit 4311814672)), ((nat_lit 65536),
  (nat_lit 8606851856)), ((nat_lit 65536), (nat_lit 285282592)), ((nat_lit 65536), (nat_lit
  4580319776)), ((nat_lit 65536), (nat_lit 553787696)), ((nat_lit 65536), (nat_lit 4328657696)),
  ((nat_lit 65536), (nat_lit 302125616)), ((nat_lit 65536), (nat_lit 73014448385)), ((nat_lit
  65536), (nat_lit 77309485569)), ((nat_lit 65536), (nat_lit 68987916305)), ((nat_lit 65536),
  (nat_lit 73282953489)), ((nat_lit 65536), (nat_lit 69256421409)), ((nat_lit 65536), (nat_lit
  68736254225)), ((nat_lit 65536), (nat_lit 73031291409)), ((nat_lit 65536), (nat_lit
  69004759329)), ((nat_lit 65536), (nat_lit 68753097249)), ((nat_lit 65536), (nat_lit
  141733925122)), ((nat_lit 65536), (nat_lit 137707393042)), ((nat_lit 65536), (nat_lit
  137455730962)), ((nat_lit 131072), (nat_lit 4295041553)), ((nat_lit 131072), (nat_lit
  8590078737)), ((nat_lit 131072), (nat_lit 268509473)), ((nat_lit 131072), (nat_lit 4563546657)),
  ((nat_lit 131072), (nat_lit 537014577)), ((nat_lit 131072), (nat_lit 16847393)), ((nat_lit
  131072), (nat_lit 4311884577)), ((nat_lit 131072), (nat_lit 285352497)), ((nat_lit 131072),
  (nat_lit 33690417)), ((nat_lit 131072), (nat_lit 68719481106)), ((nat_lit 131072), (nat_lit
  73014518290)), ((nat_lit 131072), (nat_lit 68987986210)), ((nat_lit 131072), (nat_lit
  68736324130)), ((nat_lit 131072), (nat_lit 137438957843)), ((nat_lit 196608), (nat_lit 74274)),
  ((nat_lit 196608), (nat_lit 4295111458)), ((nat_lit 196608), (nat_lit 268579378)), ((nat_lit
  196608), (nat_lit 16917298)), ((nat_lit 196608), (nat_lit 68719551011)), ((nat_lit 262144),
  (nat_lit 144179))]
/-- The rows as pairs of natural numbers. -/
def V6 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C6 : Cols := ⟨[(nat_lit 1208925818489829854281728), (nat_lit 1180590495918089831424), (nat_lit
  1151796704212681728), (nat_lit 1237940039284254374992281601), (nat_lit 4501399529323519),
  (nat_lit 1100586419201)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 4295037184), (nat_lit 268505104), (nat_lit 16843024), (nat_lit
  68719476737), (nat_lit 0), (nat_lit 69905)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 135441), (nat_lit 0)]⟩
/-! ### The class 7: 4 lines -/

/-- The exponents of the class 7. -/
noncomputable def A7 : List (List ℕ) := [(nat_lit 273), (nat_lit 289), (nat_lit 529), (nat_lit
  4113), (nat_lit 4129), (nat_lit 4353),
  (nat_lit 4368), (nat_lit 4369), (nat_lit 4384), (nat_lit 4609), (nat_lit 4624), (nat_lit 8209),
  (nat_lit 8449), (nat_lit 8464)].map (digsK 4)
/-- The exponents of the class 7 with the total power of the variables off the face, packed. -/
def tE7 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 273)
  (nat_lit 0) .leaf) (nat_lit 289)
  (nat_lit 0) (.node .leaf (nat_lit 529) (nat_lit 0) .leaf)) (nat_lit 4113) (nat_lit 0) (.node
  (.node .leaf (nat_lit 4129) (nat_lit 0) .leaf) (nat_lit 4353) (nat_lit 0) .leaf)) (nat_lit 4368)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 4369) (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit
  0) (.node .leaf (nat_lit 4609) (nat_lit 0) .leaf)) (nat_lit 4624) (nat_lit 0) (.node (.node
  .leaf (nat_lit 8209) (nat_lit 0) .leaf) (nat_lit 8449) (nat_lit 0) .leaf))) (nat_lit 8464)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 65553) (nat_lit 0) .leaf) (nat_lit 65569)
  (nat_lit 0) (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf)) (nat_lit 65808) (nat_lit 0) (.node
  (.node .leaf (nat_lit 65809) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) .leaf)) (nat_lit
  66049) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 66064) (nat_lit 0) .leaf) (nat_lit 69633)
  (nat_lit 0) .leaf) (nat_lit 69648) (nat_lit 0) (.node (.node .leaf (nat_lit 69649) (nat_lit 0)
  .leaf) (nat_lit 69664) (nat_lit 0) .leaf)))) (nat_lit 69888) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) (.node .leaf
  (nat_lit 70144) (nat_lit 0) .leaf)) (nat_lit 73729) (nat_lit 0) (.node (.node .leaf (nat_lit
  73744) (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) .leaf)) (nat_lit 131073) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 131088) (nat_lit 0) .leaf) (nat_lit 131089) (nat_lit 0)
  .leaf) (nat_lit 131104) (nat_lit 0) (.node (.node .leaf (nat_lit 131328) (nat_lit 0) .leaf)
  (nat_lit 131329) (nat_lit 0) .leaf))) (nat_lit 131344) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 131584) (nat_lit 0) .leaf) (nat_lit 135168) (nat_lit 0) (.node .leaf (nat_lit
  135169) (nat_lit 0) .leaf)) (nat_lit 135184) (nat_lit 0) (.node (.node .leaf (nat_lit 135424)
  (nat_lit 0) .leaf) (nat_lit 139264) (nat_lit 0) .leaf)) (nat_lit 196608) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 196609) (nat_lit 0) .leaf) (nat_lit 196624) (nat_lit 0) .leaf)
  (nat_lit 196864) (nat_lit 0) (.node (.node .leaf (nat_lit 200704) (nat_lit 0) .leaf) (nat_lit
  262144) (nat_lit 0) .leaf)))))
/-- The same exponents as lists. -/
noncomputable def E7 : List (List ℕ) := (keysK tE7).map (digsK 5)
/-- The rows of the class 7, with the losses. -/
def U7 : List (List ℤ) := [[-1, 0, 0, 0, 1], [1, 0, 0, 1, -1, 1], [1, 0, 1, 0, -1, 1], [1, 0, 1,
  1, -2, 1], [1, 1, 0, 0,
  -1, 1], [1, 1, 0, 1, -2, 1], [1, 1, 1, 0, -2, 1], [1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, 4], [1,
  0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 7. -/
def S7 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 1], [[1, 0, 0, 0, 1], [1, 0, 0, 3, 1],
  [1, 0, 3, 0, 1], [1, 3, 0, 0, 1]]), ([1,
  0, 0, 1, -1, 1], [[0, 0, 0, 1, 1], [0, 0, 3, 1, 1], [0, 3, 0, 1, 1]]), ([1, 0, 1, 0, -1, 1],
  [[0, 0, 1, 1, 1], [0, 0, 1, 3, 1], [0, 2, 1, 1, 1]]), ([1, 1, 0, 0, -1, 1], [[0, 1, 1, 1, 1],
  [0, 1, 1, 2, 1], [0, 1, 2, 1, 1]]), ([1, 1, 1, 1, -3, 1], [[1, 0, 0, 2, 1], [1, 0, 2, 0, 1], [1,
  2, 0, 0, 1]]), ([1, 0, 1, 1, -2, 1], [[1, 1, 0, 1, 1], [1, 1, 1, 0, 1], [1, 2, 0, 1, 1], [1, 2,
  1, 0, 1]]), ([1, 1, 0, 1, -2, 1], [[1, 0, 1, 1, 1], [1, 0, 2, 1, 1], [1, 1, 2, 0, 1]]), ([1, 1,
  1, 0, -2, 1], [[1, 0, 1, 2, 1], [1, 1, 0, 2, 1]])]
theorem ok7 : FacetFamily.Ok 4 (A7.map fun a => (a, 1)) U7 ![10, 14, 14, 14] 14 4 S7 :=
  by decide +kernel
/-- The facet family of the class 7. -/
noncomputable def F7 : FacetFamily 4 := FacetFamily.ofCheck (A7.map fun a => (a, 1)) U7 _ _ 4 S7
  ok7
/-- The packed raises of the exponents. -/
def As7 : List ℕ := [(nat_lit 18760433991936), (nat_lit 19860231946496), (nat_lit 36352905253376),
  (nat_lit
  282643208929296), (nat_lit 283743006883856), (nat_lit 299135882236176), (nat_lit
  300166674382849), (nat_lit 300235680190736), (nat_lit 301266472337409), (nat_lit
  316728353497616), (nat_lit 317759145644289), (nat_lit 564118455128096), (nat_lit
  580611128434976), (nat_lit 581641920581649)]
/-- The packed raises of all exponents. -/
def Es7 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 18760433991936)), ((nat_lit 0), (nat_lit
  19860231946496)), ((nat_lit 0),
  (nat_lit 36352905253376)), ((nat_lit 0), (nat_lit 282643208929296)), ((nat_lit 0), (nat_lit
  283743006883856)), ((nat_lit 0), (nat_lit 299135882236176)), ((nat_lit 0), (nat_lit
  300166674382849)), ((nat_lit 0), (nat_lit 300235680190736)), ((nat_lit 0), (nat_lit
  301266472337409)), ((nat_lit 0), (nat_lit 316728353497616)), ((nat_lit 0), (nat_lit
  317759145644289)), ((nat_lit 0), (nat_lit 564118455128096)), ((nat_lit 0), (nat_lit
  580611128434976)), ((nat_lit 0), (nat_lit 581641920581649)), ((nat_lit 65536), (nat_lit
  1168249061648)), ((nat_lit 65536), (nat_lit 2268047016208)), ((nat_lit 65536), (nat_lit
  17660922368528)), ((nat_lit 65536), (nat_lit 18691714515201)), ((nat_lit 65536), (nat_lit
  18760720323088)), ((nat_lit 65536), (nat_lit 19791512469761)), ((nat_lit 65536), (nat_lit
  35253393629968)), ((nat_lit 65536), (nat_lit 36284185776641)), ((nat_lit 65536), (nat_lit
  281543697305888)), ((nat_lit 65536), (nat_lit 282574489452561)), ((nat_lit 65536), (nat_lit
  282643495260448)), ((nat_lit 65536), (nat_lit 283674287407121)), ((nat_lit 65536), (nat_lit
  299067162759441)), ((nat_lit 65536), (nat_lit 299136168567328)), ((nat_lit 65536), (nat_lit
  300166960714001)), ((nat_lit 65536), (nat_lit 316659634020881)), ((nat_lit 65536), (nat_lit
  563018943504688)), ((nat_lit 65536), (nat_lit 564049735651361)), ((nat_lit 65536), (nat_lit
  580542408958241)), ((nat_lit 131072), (nat_lit 68737438240)), ((nat_lit 131072), (nat_lit
  1099529584913)), ((nat_lit 131072), (nat_lit 1168535392800)), ((nat_lit 131072), (nat_lit
  2199327539473)), ((nat_lit 131072), (nat_lit 17592202891793)), ((nat_lit 131072), (nat_lit
  17661208699680)), ((nat_lit 131072), (nat_lit 18692000846353)), ((nat_lit 131072), (nat_lit
  35184674153233)), ((nat_lit 131072), (nat_lit 281474977829153)), ((nat_lit 131072), (nat_lit
  281543983637040)), ((nat_lit 131072), (nat_lit 282574775783713)), ((nat_lit 131072), (nat_lit
  299067449090593)), ((nat_lit 131072), (nat_lit 562950224027953)), ((nat_lit 196608), (nat_lit
  17961505)), ((nat_lit 196608), (nat_lit 69023769392)), ((nat_lit 196608), (nat_lit
  1099815916065)), ((nat_lit 196608), (nat_lit 17592489222945)), ((nat_lit 196608), (nat_lit
  281475264160305)), ((nat_lit 262144), (nat_lit 304292657))]
/-- The packed raises of the exponents of numerators. -/
def Et7 : List (ℕ × ℕ) := [((nat_lit 65536), (nat_lit 1168249061648)), ((nat_lit 65536), (nat_lit
  2268047016208)),
  ((nat_lit 65536), (nat_lit 17660922368528)), ((nat_lit 65536), (nat_lit 18691714515201)),
  ((nat_lit 65536), (nat_lit 18760720323088)), ((nat_lit 65536), (nat_lit 19791512469761)),
  ((nat_lit 65536), (nat_lit 35253393629968)), ((nat_lit 65536), (nat_lit 36284185776641)),
  ((nat_lit 65536), (nat_lit 281543697305888)), ((nat_lit 65536), (nat_lit 282574489452561)),
  ((nat_lit 65536), (nat_lit 282643495260448)), ((nat_lit 65536), (nat_lit 283674287407121)),
  ((nat_lit 65536), (nat_lit 299067162759441)), ((nat_lit 65536), (nat_lit 299136168567328)),
  ((nat_lit 65536), (nat_lit 300166960714001)), ((nat_lit 65536), (nat_lit 316659634020881)),
  ((nat_lit 65536), (nat_lit 563018943504688)), ((nat_lit 65536), (nat_lit 564049735651361)),
  ((nat_lit 65536), (nat_lit 580542408958241)), ((nat_lit 131072), (nat_lit 68737438240)),
  ((nat_lit 131072), (nat_lit 1099529584913)), ((nat_lit 131072), (nat_lit 1168535392800)),
  ((nat_lit 131072), (nat_lit 2199327539473)), ((nat_lit 131072), (nat_lit 17592202891793)),
  ((nat_lit 131072), (nat_lit 17661208699680)), ((nat_lit 131072), (nat_lit 18692000846353)),
  ((nat_lit 131072), (nat_lit 35184674153233)), ((nat_lit 131072), (nat_lit 281474977829153)),
  ((nat_lit 131072), (nat_lit 281543983637040)), ((nat_lit 131072), (nat_lit 282574775783713)),
  ((nat_lit 131072), (nat_lit 299067449090593)), ((nat_lit 131072), (nat_lit 562950224027953)),
  ((nat_lit 196608), (nat_lit 17961505)), ((nat_lit 196608), (nat_lit 69023769392)), ((nat_lit
  196608), (nat_lit 1099815916065)), ((nat_lit 196608), (nat_lit 17592489222945)), ((nat_lit
  196608), (nat_lit 281475264160305)), ((nat_lit 262144), (nat_lit 304292657))]
/-- The rows as pairs of natural numbers. -/
def V7 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit
  0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C7 : Cols := ⟨[(nat_lit 1236732295211434868235830271), (nat_lit
  1267649392484155456088965120000), (nat_lit
  1298074213425962832060218000539648), (nat_lit 1329227995783708127676939049497527296), (nat_lit
  4832159195500453777374209), (nat_lit 1181745669222511412224)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 69005807887), (nat_lit
  1099797954560), (nat_lit 17592471261440), (nat_lit 281475246198800), (nat_lit 0), (nat_lit
  286331152)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 841031951), (nat_lit
  0)]⟩
/-! ### The class 8: 4 lines -/

/-- The exponents of the class 8. -/
noncomputable def A8 : List (List ℕ) := [(nat_lit 273), (nat_lit 274), (nat_lit 289), (nat_lit
  529), (nat_lit 4113), (nat_lit 4114),
  (nat_lit 4129), (nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit 4369), (nat_lit 4384),
  (nat_lit 4609), (nat_lit 4624), (nat_lit 8209), (nat_lit 8449), (nat_lit 8464)].map (digsK 4)
/-- The exponents of the class 8 with the total power of the variables off the face, packed. -/
def tE8 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 273)
  (nat_lit 0) .leaf) (nat_lit 274)
  (nat_lit 0) (.node .leaf (nat_lit 289) (nat_lit 0) .leaf)) (nat_lit 529) (nat_lit 0) (.node
  (.node .leaf (nat_lit 4113) (nat_lit 0) .leaf) (nat_lit 4114) (nat_lit 0) (.node .leaf (nat_lit
  4129) (nat_lit 0) .leaf))) (nat_lit 4353) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 4354)
  (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) (.node .leaf (nat_lit 4369) (nat_lit 0) .leaf))
  (nat_lit 4384) (nat_lit 0) (.node (.node .leaf (nat_lit 4609) (nat_lit 0) .leaf) (nat_lit 4624)
  (nat_lit 0) .leaf))) (nat_lit 8209) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 8449)
  (nat_lit 0) .leaf) (nat_lit 8464) (nat_lit 0) (.node .leaf (nat_lit 65553) (nat_lit 0) .leaf))
  (nat_lit 65554) (nat_lit 0) (.node (.node .leaf (nat_lit 65569) (nat_lit 0) .leaf) (nat_lit
  65793) (nat_lit 0) (.node .leaf (nat_lit 65794) (nat_lit 0) .leaf))) (nat_lit 65808) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 65809) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) (.node
  .leaf (nat_lit 66049) (nat_lit 0) .leaf)) (nat_lit 66064) (nat_lit 0) (.node (.node .leaf
  (nat_lit 69633) (nat_lit 0) .leaf) (nat_lit 69634) (nat_lit 0) .leaf)))) (nat_lit 69648)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 69649) (nat_lit 0) .leaf) (nat_lit
  69664) (nat_lit 0) (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf)) (nat_lit 69889) (nat_lit 0)
  (.node (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0) (.node .leaf
  (nat_lit 73729) (nat_lit 0) .leaf))) (nat_lit 73744) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 73984) (nat_lit 0) .leaf) (nat_lit 131073) (nat_lit 0) (.node .leaf (nat_lit 131074)
  (nat_lit 0) .leaf)) (nat_lit 131088) (nat_lit 0) (.node (.node .leaf (nat_lit 131089) (nat_lit
  0) .leaf) (nat_lit 131104) (nat_lit 0) .leaf))) (nat_lit 131328) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) (.node
  .leaf (nat_lit 131584) (nat_lit 0) .leaf)) (nat_lit 135168) (nat_lit 0) (.node (.node .leaf
  (nat_lit 135169) (nat_lit 0) .leaf) (nat_lit 135184) (nat_lit 0) (.node .leaf (nat_lit 135424)
  (nat_lit 0) .leaf))) (nat_lit 139264) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 196608)
  (nat_lit 0) .leaf) (nat_lit 196609) (nat_lit 0) (.node .leaf (nat_lit 196624) (nat_lit 0)
  .leaf)) (nat_lit 196864) (nat_lit 0) (.node (.node .leaf (nat_lit 200704) (nat_lit 0) .leaf)
  (nat_lit 262144) (nat_lit 0) .leaf)))))
/-- The same exponents as lists. -/
noncomputable def E8 : List (List ℕ) := (keysK tE8).map (digsK 5)
/-- The rows of the class 8, with the losses. -/
def U8 : List (List ℤ) := [[0, 0, 1, 1, -1, 1], [0, 1, 0, 1, -1, 1], [0, 1, 1, 0, -1, 1], [0, 1,
  1, 1, -2, 1], [1, 0, 0,
  1, -1, 1], [1, 0, 1, 0, -1, 1], [1, 0, 1, 1, -2, 1], [1, 1, 0, 0, -1, 1], [1, 1, 0, 1, -2, 1],
  [1, 1, 1, 0, -2, 1], [1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, 4], [0, 0, 0, 1, 0], [0, 0, 1, 0, 0],
  [0, 1, 0, 0, 0], [1, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 8. -/
def S8 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, -3, 1], [[0, 0, 0, 3, 1], [0, 0, 3, 0,
  1], [0, 3, 0, 0, 1], [3, 0, 0, 0, 1]]),
  ([0, 1, 1, 1, -2, 1], [[1, 0, 0, 2, 1], [1, 0, 2, 0, 1], [1, 2, 0, 0, 1], [2, 0, 0, 2, 1], [2,
  0, 2, 0, 1], [2, 2, 0, 0, 1]]), ([1, 0, 0, 1, -1, 1], [[0, 0, 2, 1, 1], [0, 0, 3, 1, 1], [0, 2,
  0, 1, 1], [0, 3, 0, 1, 1], [1, 0, 3, 0, 1], [1, 3, 0, 0, 1]]), ([1, 1, 1, 0, -2, 1], [[0, 0, 2,
  2, 1], [0, 2, 0, 2, 1], [1, 0, 1, 1, 1], [1, 1, 0, 1, 1]]), ([0, 1, 1, 0, -1, 1], [[1, 0, 1, 2,
  1], [1, 1, 0, 2, 1], [2, 0, 1, 1, 1], [2, 1, 0, 1, 1]]), ([0, 0, 1, 1, -1, 1], [[1, 1, 1, 0, 1],
  [1, 2, 1, 0, 1], [2, 1, 1, 0, 1]]), ([1, 0, 1, 1, -2, 1], [[0, 1, 1, 1, 1], [0, 2, 1, 1, 1], [1,
  2, 0, 1, 1]]), ([1, 0, 1, 0, -1, 1], [[0, 1, 1, 2, 1]]), ([0, 1, 0, 1, -1, 1], [[1, 1, 2, 0,
  1]]), ([1, 1, 0, 1, -2, 1], [[0, 1, 2, 1, 1], [1, 0, 2, 1, 1]]), ([1, 1, 0, 0, -1, 1], [])]
theorem ok8 : FacetFamily.Ok 4 (A8.map fun a => (a, 1)) U8 ![16, 16, 16, 16] 17 4 S8 :=
  by decide +kernel
/-- The facet family of the class 8. -/
noncomputable def F8 : FacetFamily 4 := FacetFamily.ofCheck (A8.map fun a => (a, 1)) U8 _ _ 4 S8
  ok8
/-- The packed raises of the exponents. -/
def As8 : List ℕ := [(nat_lit 1229482767261106432), (nat_lit 2382405444680352000), (nat_lit
  1301541534093546000),
  (nat_lit 1233987535137411585), (nat_lit 1225260578184953872), (nat_lit 2378183255604199440),
  (nat_lit 1297319345017393440), (nat_lit 1157706579228819457), (nat_lit 2310629256648065025),
  (nat_lit 76842668642013457), (nat_lit 1229765346061259025), (nat_lit 148901435474453025),
  (nat_lit 1162211347105124610), (nat_lit 81347436518318610), (nat_lit 1225543156985106465),
  (nat_lit 1157989158028972050), (nat_lit 77125247442166050)]
/-- The packed raises of all exponents. -/
def Es8 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1229482767261106432)), ((nat_lit 0), (nat_lit
  2382405444680352000)),
  ((nat_lit 0), (nat_lit 1301541534093546000)), ((nat_lit 0), (nat_lit 1233987535137411585)),
  ((nat_lit 0), (nat_lit 1225260578184953872)), ((nat_lit 0), (nat_lit 2378183255604199440)),
  ((nat_lit 0), (nat_lit 1297319345017393440)), ((nat_lit 0), (nat_lit 1157706579228819457)),
  ((nat_lit 0), (nat_lit 2310629256648065025)), ((nat_lit 0), (nat_lit 76842668642013457)),
  ((nat_lit 0), (nat_lit 1229765346061259025)), ((nat_lit 0), (nat_lit 148901435474453025)),
  ((nat_lit 0), (nat_lit 1162211347105124610)), ((nat_lit 0), (nat_lit 81347436518318610)),
  ((nat_lit 0), (nat_lit 1225543156985106465)), ((nat_lit 0), (nat_lit 1157989158028972050)),
  ((nat_lit 0), (nat_lit 77125247442166050)), ((nat_lit 65536), (nat_lit 1224979172197204240)),
  ((nat_lit 65536), (nat_lit 2377901849616449808)), ((nat_lit 65536), (nat_lit
  1297037939029643808)), ((nat_lit 65536), (nat_lit 1157425173241069825)), ((nat_lit 65536),
  (nat_lit 2310347850660315393)), ((nat_lit 65536), (nat_lit 76561262654263825)), ((nat_lit
  65536), (nat_lit 1229483940073509393)), ((nat_lit 65536), (nat_lit 148620029486703393)),
  ((nat_lit 65536), (nat_lit 1161929941117374978)), ((nat_lit 65536), (nat_lit
  81066030530568978)), ((nat_lit 65536), (nat_lit 1153202984164917265)), ((nat_lit 65536),
  (nat_lit 2306125661584162833)), ((nat_lit 65536), (nat_lit 72339073578111265)), ((nat_lit
  65536), (nat_lit 1225261750997356833)), ((nat_lit 65536), (nat_lit 144397840410550833)),
  ((nat_lit 65536), (nat_lit 4785074621976850)), ((nat_lit 65536), (nat_lit 1157707752041222418)),
  ((nat_lit 65536), (nat_lit 76843841454416418)), ((nat_lit 65536), (nat_lit 9289842498282003)),
  ((nat_lit 65536), (nat_lit 1153485562965069858)), ((nat_lit 65536), (nat_lit
  72621652378263858)), ((nat_lit 65536), (nat_lit 5067653422129443)), ((nat_lit 131072), (nat_lit
  1152921578177167633)), ((nat_lit 131072), (nat_lit 2305844255596413201)), ((nat_lit 131072),
  (nat_lit 72057667590361633)), ((nat_lit 131072), (nat_lit 1224980345009607201)), ((nat_lit
  131072), (nat_lit 144116434422801201)), ((nat_lit 131072), (nat_lit 4503668634227218)),
  ((nat_lit 131072), (nat_lit 1157426346053472786)), ((nat_lit 131072), (nat_lit
  76562435466666786)), ((nat_lit 131072), (nat_lit 9008436510532371)), ((nat_lit 131072), (nat_lit
  281479558074658)), ((nat_lit 131072), (nat_lit 1153204156977320226)), ((nat_lit 131072),
  (nat_lit 72340246390514226)), ((nat_lit 131072), (nat_lit 4786247434379811)), ((nat_lit 131072),
  (nat_lit 564058358227251)), ((nat_lit 196608), (nat_lit 73570325026)), ((nat_lit 196608),
  (nat_lit 1152922750989570594)), ((nat_lit 196608), (nat_lit 72058840402764594)), ((nat_lit
  196608), (nat_lit 4504841446630179)), ((nat_lit 196608), (nat_lit 282652370477619)), ((nat_lit
  262144), (nat_lit 1246382727987))]
/-- The packed raises of the exponents of numerators. -/
def Et8 : List (ℕ × ℕ) := [((nat_lit 65536), (nat_lit 1224979172197204240)), ((nat_lit 65536),
  (nat_lit
  2377901849616449808)), ((nat_lit 65536), (nat_lit 1297037939029643808)), ((nat_lit 65536),
  (nat_lit 1157425173241069825)), ((nat_lit 65536), (nat_lit 2310347850660315393)), ((nat_lit
  65536), (nat_lit 76561262654263825)), ((nat_lit 65536), (nat_lit 1229483940073509393)),
  ((nat_lit 65536), (nat_lit 148620029486703393)), ((nat_lit 65536), (nat_lit
  1161929941117374978)), ((nat_lit 65536), (nat_lit 81066030530568978)), ((nat_lit 65536),
  (nat_lit 1153202984164917265)), ((nat_lit 65536), (nat_lit 2306125661584162833)), ((nat_lit
  65536), (nat_lit 72339073578111265)), ((nat_lit 65536), (nat_lit 1225261750997356833)),
  ((nat_lit 65536), (nat_lit 144397840410550833)), ((nat_lit 65536), (nat_lit 4785074621976850)),
  ((nat_lit 65536), (nat_lit 1157707752041222418)), ((nat_lit 65536), (nat_lit
  76843841454416418)), ((nat_lit 65536), (nat_lit 9289842498282003)), ((nat_lit 65536), (nat_lit
  1153485562965069858)), ((nat_lit 65536), (nat_lit 72621652378263858)), ((nat_lit 65536),
  (nat_lit 5067653422129443)), ((nat_lit 131072), (nat_lit 1152921578177167633)), ((nat_lit
  131072), (nat_lit 2305844255596413201)), ((nat_lit 131072), (nat_lit 72057667590361633)),
  ((nat_lit 131072), (nat_lit 1224980345009607201)), ((nat_lit 131072), (nat_lit
  144116434422801201)), ((nat_lit 131072), (nat_lit 4503668634227218)), ((nat_lit 131072),
  (nat_lit 1157426346053472786)), ((nat_lit 131072), (nat_lit 76562435466666786)), ((nat_lit
  131072), (nat_lit 9008436510532371)), ((nat_lit 131072), (nat_lit 281479558074658)), ((nat_lit
  131072), (nat_lit 1153204156977320226)), ((nat_lit 131072), (nat_lit 72340246390514226)),
  ((nat_lit 131072), (nat_lit 4786247434379811)), ((nat_lit 131072), (nat_lit 564058358227251)),
  ((nat_lit 196608), (nat_lit 73570325026)), ((nat_lit 196608), (nat_lit 1152922750989570594)),
  ((nat_lit 196608), (nat_lit 72058840402764594)), ((nat_lit 196608), (nat_lit 4504841446630179)),
  ((nat_lit 196608), (nat_lit 282652370477619)), ((nat_lit 262144), (nat_lit 1246382727987))]
/-- The rows as pairs of natural numbers. -/
def V8 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C8 : Cols := ⟨[(nat_lit 1427247692704663075733402637622428134514098176), (nat_lit
  1393796573611358621462649410925017774949376), (nat_lit
  1361128170878427760415260126280181350401), (nat_lit 1327931189222091321198613167268168705),
  (nat_lit 5188491428435029831745469879942143), (nat_lit 1268889750375080065623288448001)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  1152922677419245568), (nat_lit 72058766832439568), (nat_lit 4504767876305153), (nat_lit
  282578800152593), (nat_lit 0), (nat_lit 1172812402961)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 3444866883857), (nat_lit 0)]⟩
/-! ### The class 9: 5 lines -/

/-- The exponents of the class 9. -/
noncomputable def A9 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65793), (nat_lit 66049),
  (nat_lit 69648), (nat_lit 69888), (nat_lit
  70144), (nat_lit 73744), (nat_lit 73984), (nat_lit 131089), (nat_lit 131329), (nat_lit 135184),
  (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 9 with the total power of the variables off the face, packed. -/
def tE9 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 65553)
  (nat_lit 0) .leaf) (nat_lit
  65793) (nat_lit 0) (.node .leaf (nat_lit 66049) (nat_lit 0) .leaf)) (nat_lit 69648) (nat_lit 0)
  (.node (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0) (.node .leaf
  (nat_lit 73744) (nat_lit 0) .leaf))) (nat_lit 73984) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 131089) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) (.node .leaf (nat_lit 135184)
  (nat_lit 0) .leaf)) (nat_lit 135424) (nat_lit 0) (.node (.node .leaf (nat_lit 1048593) (nat_lit
  0) .leaf) (nat_lit 1048833) (nat_lit 0) .leaf))) (nat_lit 1049089) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052928) (nat_lit 0) (.node
  .leaf (nat_lit 1053184) (nat_lit 0) .leaf)) (nat_lit 1056784) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1057024) (nat_lit 0) .leaf) (nat_lit 1114113) (nat_lit 0) .leaf)) (nat_lit 1114128)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf) (nat_lit 1114368)
  (nat_lit 0) (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf)) (nat_lit 1114624) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) .leaf))))
  (nat_lit 1118464) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1122304)
  (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0) (.node .leaf (nat_lit 1179664) (nat_lit 0)
  .leaf)) (nat_lit 1179904) (nat_lit 0) (.node (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf)
  (nat_lit 2097153) (nat_lit 0) (.node .leaf (nat_lit 2097168) (nat_lit 0) .leaf))) (nat_lit
  2097169) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2097408) (nat_lit 0) .leaf) (nat_lit
  2097409) (nat_lit 0) (.node .leaf (nat_lit 2097664) (nat_lit 0) .leaf)) (nat_lit 2101248)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf) (nat_lit 2101504) (nat_lit
  0) .leaf))) (nat_lit 2105344) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2162688)
  (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) (.node .leaf (nat_lit 2162704) (nat_lit 0)
  .leaf)) (nat_lit 2162944) (nat_lit 0) (.node (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf)
  (nat_lit 2228224) (nat_lit 0) .leaf)) (nat_lit 3145728) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 3145729) (nat_lit 0) .leaf) (nat_lit 3145744) (nat_lit 0) (.node .leaf (nat_lit
  3145984) (nat_lit 0) .leaf)) (nat_lit 3149824) (nat_lit 0) (.node (.node .leaf (nat_lit 3211264)
  (nat_lit 0) .leaf) (nat_lit 4194304) (nat_lit 0) .leaf)))))
/-- The same exponents as lists. -/
noncomputable def E9 : List (List ℕ) := (keysK tE9).map (digsK 6)
/-- The rows of the class 9, with the losses. -/
def U9 : List (List ℤ) := [[-2, 0, 0, -1, 0, 2], [0, -2, -1, 0, 0, 2], [0, 0, 0, 0, 1, -1, 1], [0,
  1, 1, 0, 0, -1, 1], [1,
  0, 0, 1, 0, -1, 1], [-1, -1, -1, -1, -1, 4], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 1,
  0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 9. -/
def S9 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, 1, -1, 1], [[0, 0, 0, 0, 1, 1], [0, 0, 0,
  3, 1, 1], [0, 0, 3, 0, 1, 1], [0, 3, 0,
  0, 1, 1], [3, 0, 0, 0, 1, 1]]), ([-2, 0, 0, -1, 0, 2], [[0, 0, 0, 2, 1, 1], [0, 0, 0, 2, 2, 1],
  [0, 0, 1, 2, 1, 1], [0, 1, 0, 2, 1, 1], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 3, 1], [1, 0, 2, 0, 1,
  1], [1, 2, 0, 0, 1, 1]]), ([1, 0, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 3, 1], [0,
  0, 2, 1, 1, 1], [0, 2, 0, 1, 1, 1]]), ([0, -2, -1, 0, 0, 2], [[0, 1, 0, 1, 1, 1], [0, 1, 0, 1,
  2, 1], [1, 1, 0, 0, 1, 1], [1, 1, 0, 0, 2, 1]]), ([0, 1, 1, 0, 0, -1, 1], [[0, 0, 1, 1, 1, 1],
  [0, 0, 1, 1, 2, 1], [1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 1]])]
theorem ok9 : FacetFamily.Ok 5 (A9.map fun a => (a, 1)) U9 ![5, 5, 9, 9, 16] 12 4 S9 :=
  by decide +kernel
/-- The facet family of the class 9. -/
noncomputable def F9 : FacetFamily 5 := FacetFamily.ofCheck (A9.map fun a => (a, 1)) U9 _ _ 4 S9
  ok9
/-- The packed raises of the exponents. -/
def As9 : List ℕ := [(nat_lit 1099796840448), (nat_lit 1104075030544), (nat_lit 1108370001920),
  (nat_lit
  1168247881729), (nat_lit 1172526071825), (nat_lit 1176821043201), (nat_lit 1236967424000),
  (nat_lit 1241245614096), (nat_lit 2199308468480), (nat_lit 2203586658576), (nat_lit
  2267759509761), (nat_lit 2272037699857)]
/-- The packed raises of all exponents. -/
def Es9 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1099796840448)), ((nat_lit 0), (nat_lit
  1104075030544)), ((nat_lit 0),
  (nat_lit 1108370001920)), ((nat_lit 0), (nat_lit 1168247881729)), ((nat_lit 0), (nat_lit
  1172526071825)), ((nat_lit 0), (nat_lit 1176821043201)), ((nat_lit 0), (nat_lit 1236967424000)),
  ((nat_lit 0), (nat_lit 1241245614096)), ((nat_lit 0), (nat_lit 2199308468480)), ((nat_lit 0),
  (nat_lit 2203586658576)), ((nat_lit 0), (nat_lit 2267759509761)), ((nat_lit 0), (nat_lit
  2272037699857)), ((nat_lit 1048576), (nat_lit 285282304)), ((nat_lit 1048576), (nat_lit
  4563472400)), ((nat_lit 1048576), (nat_lit 8858443776)), ((nat_lit 1048576), (nat_lit
  68736323585)), ((nat_lit 1048576), (nat_lit 73014513681)), ((nat_lit 1048576), (nat_lit
  77309485057)), ((nat_lit 1048576), (nat_lit 137455865856)), ((nat_lit 1048576), (nat_lit
  141734055952)), ((nat_lit 1048576), (nat_lit 1099780129056)), ((nat_lit 1048576), (nat_lit
  1099528409346)), ((nat_lit 1048576), (nat_lit 1099796910336)), ((nat_lit 1048576), (nat_lit
  1103806599442)), ((nat_lit 1048576), (nat_lit 1104075100432)), ((nat_lit 1048576), (nat_lit
  1108101570818)), ((nat_lit 1048576), (nat_lit 1168231170337)), ((nat_lit 1048576), (nat_lit
  1168247951617)), ((nat_lit 1048576), (nat_lit 1172526141713)), ((nat_lit 1048576), (nat_lit
  1236950712608)), ((nat_lit 1048576), (nat_lit 2199291757088)), ((nat_lit 1048576), (nat_lit
  2199040037378)), ((nat_lit 1048576), (nat_lit 2203318227474)), ((nat_lit 1048576), (nat_lit
  2267742798369)), ((nat_lit 2097152), (nat_lit 268570912)), ((nat_lit 2097152), (nat_lit
  16851202)), ((nat_lit 2097152), (nat_lit 285352192)), ((nat_lit 2097152), (nat_lit 4295041298)),
  ((nat_lit 2097152), (nat_lit 4563542288)), ((nat_lit 2097152), (nat_lit 8590012674)), ((nat_lit
  2097152), (nat_lit 68719612193)), ((nat_lit 2097152), (nat_lit 68736393473)), ((nat_lit
  2097152), (nat_lit 73014583569)), ((nat_lit 2097152), (nat_lit 137439154464)), ((nat_lit
  2097152), (nat_lit 1099511697954)), ((nat_lit 2097152), (nat_lit 1099780198944)), ((nat_lit
  2097152), (nat_lit 1099528479234)), ((nat_lit 2097152), (nat_lit 1103806669330)), ((nat_lit
  2097152), (nat_lit 1168231240225)), ((nat_lit 2097152), (nat_lit 2199023325986)), ((nat_lit
  3145728), (nat_lit 139810)), ((nat_lit 3145728), (nat_lit 268640800)), ((nat_lit 3145728),
  (nat_lit 16921090)), ((nat_lit 3145728), (nat_lit 4295111186)), ((nat_lit 3145728), (nat_lit
  68719682081)), ((nat_lit 3145728), (nat_lit 1099511767842)), ((nat_lit 4194304), (nat_lit
  209698))]
/-- The packed raises of the exponents of numerators. -/
def Et9 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 285282304)), ((nat_lit 1048576), (nat_lit
  4563472400)), ((nat_lit
  1048576), (nat_lit 8858443776)), ((nat_lit 1048576), (nat_lit 68736323585)), ((nat_lit 1048576),
  (nat_lit 73014513681)), ((nat_lit 1048576), (nat_lit 77309485057)), ((nat_lit 1048576), (nat_lit
  137455865856)), ((nat_lit 1048576), (nat_lit 141734055952)), ((nat_lit 1048576), (nat_lit
  1099780129056)), ((nat_lit 1048576), (nat_lit 1099528409346)), ((nat_lit 1048576), (nat_lit
  1099796910336)), ((nat_lit 1048576), (nat_lit 1103806599442)), ((nat_lit 1048576), (nat_lit
  1104075100432)), ((nat_lit 1048576), (nat_lit 1108101570818)), ((nat_lit 1048576), (nat_lit
  1168231170337)), ((nat_lit 1048576), (nat_lit 1168247951617)), ((nat_lit 1048576), (nat_lit
  1172526141713)), ((nat_lit 1048576), (nat_lit 1236950712608)), ((nat_lit 1048576), (nat_lit
  2199291757088)), ((nat_lit 1048576), (nat_lit 2199040037378)), ((nat_lit 1048576), (nat_lit
  2203318227474)), ((nat_lit 1048576), (nat_lit 2267742798369)), ((nat_lit 2097152), (nat_lit
  268570912)), ((nat_lit 2097152), (nat_lit 16851202)), ((nat_lit 2097152), (nat_lit 285352192)),
  ((nat_lit 2097152), (nat_lit 4295041298)), ((nat_lit 2097152), (nat_lit 4563542288)), ((nat_lit
  2097152), (nat_lit 8590012674)), ((nat_lit 2097152), (nat_lit 68719612193)), ((nat_lit 2097152),
  (nat_lit 68736393473)), ((nat_lit 2097152), (nat_lit 73014583569)), ((nat_lit 2097152), (nat_lit
  137439154464)), ((nat_lit 2097152), (nat_lit 1099511697954)), ((nat_lit 2097152), (nat_lit
  1099780198944)), ((nat_lit 2097152), (nat_lit 1099528479234)), ((nat_lit 2097152), (nat_lit
  1103806669330)), ((nat_lit 2097152), (nat_lit 1168231240225)), ((nat_lit 2097152), (nat_lit
  2199023325986)), ((nat_lit 3145728), (nat_lit 139810)), ((nat_lit 3145728), (nat_lit
  268640800)), ((nat_lit 3145728), (nat_lit 16921090)), ((nat_lit 3145728), (nat_lit 4295111186)),
  ((nat_lit 3145728), (nat_lit 68719682081)), ((nat_lit 3145728), (nat_lit 1099511767842)),
  ((nat_lit 4194304), (nat_lit 209698))]
/-- The rows as pairs of natural numbers. -/
def V9 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], [(nat_lit 2),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], [(nat_lit 0), (nat_lit 2),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit
  0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C9 : Cols := ⟨[(nat_lit 1180590495917016088574), (nat_lit 1151795605773744128), (nat_lit
  1208925818488730341604352), (nat_lit 1237940039284255474503909375), (nat_lit
  1267650600228228275596797411328), (nat_lit 4502499040954370), (nat_lit 1100586418176)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 268500990), (nat_lit 16781280), (nat_lit 4294971376), (nat_lit 68719542271), (nat_lit
  1099511628032), (nat_lit 0), (nat_lit 69888)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 69854), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
