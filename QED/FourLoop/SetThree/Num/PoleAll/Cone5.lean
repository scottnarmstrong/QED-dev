/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 17 to 19 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 17: 5 lines -/

/-- The exponents of the class 17. -/
noncomputable def A17 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4368), (nat_lit 4384), (nat_lit
  4609), (nat_lit 4624), (nat_lit 8449),
  (nat_lit 8464), (nat_lit 65793), (nat_lit 65808), (nat_lit 65824), (nat_lit 66049), (nat_lit
  66064), (nat_lit 69633), (nat_lit 69648), (nat_lit 69664), (nat_lit 69889), (nat_lit 69904),
  (nat_lit 73729), (nat_lit 73744), (nat_lit 131329), (nat_lit 131344), (nat_lit 135169), (nat_lit
  135184)].map (digsK 5)
/-- The exponents of the class 17 with the total power of the variables off the face, packed. -/
def tE17 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4368) (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit 0) (.node .leaf (nat_lit 4609)
  (nat_lit 0) .leaf)) (nat_lit 4624) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 8449)
  (nat_lit 0) .leaf) (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) (.node .leaf
  (nat_lit 65808) (nat_lit 0) .leaf))) (nat_lit 65824) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 66049) (nat_lit 0) .leaf) (nat_lit 66064) (nat_lit 0) .leaf) (nat_lit 69633)
  (nat_lit 0) (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf)) (nat_lit 69664) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) .leaf)
  (nat_lit 73729) (nat_lit 0) (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf)))) (nat_lit 131329)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 131344) (nat_lit 0) .leaf)
  (nat_lit 135169) (nat_lit 0) .leaf) (nat_lit 135184) (nat_lit 0) (.node .leaf (nat_lit 1048833)
  (nat_lit 0) .leaf)) (nat_lit 1048848) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1048864)
  (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) .leaf) (nat_lit 1049104) (nat_lit 0) (.node
  .leaf (nat_lit 1052673) (nat_lit 0) .leaf))) (nat_lit 1052688) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1052704) (nat_lit 0) .leaf) (nat_lit 1052928) (nat_lit 0) .leaf) (nat_lit
  1052929) (nat_lit 0) (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf)) (nat_lit 1053184)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf) (nat_lit 1056784)
  (nat_lit 0) .leaf) (nat_lit 1057024) (nat_lit 0) (.node .leaf (nat_lit 1114113) (nat_lit 0)
  .leaf))))) (nat_lit 1114128) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369)
  (nat_lit 0) (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf)) (nat_lit 1114624) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0)
  .leaf) (nat_lit 1118224) (nat_lit 0) (.node .leaf (nat_lit 1118464) (nat_lit 0) .leaf)))
  (nat_lit 1122304) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1179649) (nat_lit 0)
  .leaf) (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit 0) (.node .leaf (nat_lit
  1183744) (nat_lit 0) .leaf)) (nat_lit 2097153) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  2097168) (nat_lit 0) .leaf) (nat_lit 2097184) (nat_lit 0) .leaf) (nat_lit 2097408) (nat_lit 0)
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
noncomputable def E17 : List (List ℕ) := (keysK tE17).map (digsK 6)
/-- The rows of the class 17, with the losses. -/
def U17 : List (List ℤ) := [[-2, -1, 0, 0, 0, 2], [0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 0, 1, -1, 1],
  [0, 0, 1, 1, 0, -1, 1],
  [0, 0, 1, 1, 1, -2, 1], [1, 1, 0, 0, 0, -1, 1], [-1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0], [0,
  0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 17. -/
def S17 : List (List ℤ × List (List ℤ)) := [([-2, -1, 0, 0, 0, 2], [[0, 2, 0, 0, 0, 1], [0, 2, 0,
  0, 2, 1], [0, 2, 0, 2, 0, 1], [0, 2, 2,
  0, 0, 1], [1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 3, 1], [1, 0, 0, 3, 0, 1], [1, 0, 3, 0, 0, 1]]), ([1,
  1, 0, 0, 0, -1, 1], [[0, 1, 0, 0, 0, 1], [0, 1, 0, 0, 3, 1], [0, 1, 0, 3, 0, 1], [0, 1, 3, 0, 0,
  1]]), ([0, 0, 1, 1, 1, -2, 1], [[0, 1, 0, 0, 2, 1], [0, 1, 0, 2, 0, 1], [0, 1, 2, 0, 0, 1], [1,
  0, 0, 0, 2, 1], [1, 0, 0, 2, 0, 1], [1, 0, 2, 0, 0, 1]]), ([0, 0, 0, 1, 1, -1, 1], [[0, 1, 1, 0,
  1, 1], [0, 1, 1, 1, 0, 1], [0, 1, 2, 0, 1, 1], [0, 1, 2, 1, 0, 1], [0, 2, 1, 0, 1, 1], [0, 2, 1,
  1, 0, 1], [1, 0, 1, 0, 1, 1], [1, 0, 1, 1, 0, 1], [1, 0, 2, 0, 1, 1], [1, 0, 2, 1, 0, 1]]), ([0,
  0, 1, 0, 1, -1, 1], [[0, 1, 0, 1, 1, 1], [0, 1, 0, 2, 1, 1], [0, 1, 1, 2, 0, 1], [0, 2, 0, 1, 1,
  1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 2, 1, 1], [1, 0, 1, 2, 0, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0,
  1, 0, 1, 2, 1], [0, 1, 1, 0, 2, 1], [1, 0, 0, 1, 2, 1], [1, 0, 1, 0, 2, 1]])]
theorem ok17 : FacetFamily.Ok 5 (A17.map fun a => (a, 1)) U17 ![10, 16, 20, 20, 20] 23 4 S17 :=
  by decide +kernel
/-- The facet family of the class 17. -/
noncomputable def F17 : FacetFamily 5 := FacetFamily.ofCheck (A17.map fun a => (a, 1)) U17 _ _ 4
  S17 ok17
/-- The packed raises of the exponents. -/
def As17 : List ℕ := [(nat_lit 1172526075904), (nat_lit 17665200492545), (nat_lit 35257387585536),
  (nat_lit
  1241245622528), (nat_lit 17733920039169), (nat_lit 1176821112848), (nat_lit 17669495529489),
  (nat_lit 1168499540224), (nat_lit 17661173956865), (nat_lit 35253361049856), (nat_lit
  1237219086848), (nat_lit 17729893503489), (nat_lit 1104075030544), (nat_lit 17596749447185),
  (nat_lit 35188936540176), (nat_lit 1172794577168), (nat_lit 17665468993809), (nat_lit
  1108370067488), (nat_lit 17601044484129), (nat_lit 1168768041488), (nat_lit 17661442458129),
  (nat_lit 1104343531808), (nat_lit 17597017948449)]
/-- The packed raises of all exponents. -/
def Es17 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1172526075904)), ((nat_lit 0), (nat_lit
  17665200492545)), ((nat_lit 0),
  (nat_lit 35257387585536)), ((nat_lit 0), (nat_lit 1241245622528)), ((nat_lit 0), (nat_lit
  17733920039169)), ((nat_lit 0), (nat_lit 1176821112848)), ((nat_lit 0), (nat_lit
  17669495529489)), ((nat_lit 0), (nat_lit 1168499540224)), ((nat_lit 0), (nat_lit
  17661173956865)), ((nat_lit 0), (nat_lit 35253361049856)), ((nat_lit 0), (nat_lit
  1237219086848)), ((nat_lit 0), (nat_lit 17729893503489)), ((nat_lit 0), (nat_lit
  1104075030544)), ((nat_lit 0), (nat_lit 17596749447185)), ((nat_lit 0), (nat_lit
  35188936540176)), ((nat_lit 0), (nat_lit 1172794577168)), ((nat_lit 0), (nat_lit
  17665468993809)), ((nat_lit 0), (nat_lit 1108370067488)), ((nat_lit 0), (nat_lit
  17601044484129)), ((nat_lit 0), (nat_lit 1168768041488)), ((nat_lit 0), (nat_lit
  17661442458129)), ((nat_lit 0), (nat_lit 1104343531808)), ((nat_lit 0), (nat_lit
  17597017948449)), ((nat_lit 1048576), (nat_lit 1168232157440)), ((nat_lit 1048576), (nat_lit
  17660906574081)), ((nat_lit 1048576), (nat_lit 35253093667072)), ((nat_lit 1048576), (nat_lit
  1236951704064)), ((nat_lit 1048576), (nat_lit 17729626120705)), ((nat_lit 1048576), (nat_lit
  1103807647760)), ((nat_lit 1048576), (nat_lit 17596482064401)), ((nat_lit 1048576), (nat_lit
  35188669157392)), ((nat_lit 1048576), (nat_lit 73014518034)), ((nat_lit 1048576), (nat_lit
  1172527194384)), ((nat_lit 1048576), (nat_lit 17665201611025)), ((nat_lit 1048576), (nat_lit
  141734064658)), ((nat_lit 1048576), (nat_lit 1108102684704)), ((nat_lit 1048576), (nat_lit
  17600777101345)), ((nat_lit 1048576), (nat_lit 77309554978)), ((nat_lit 1048576), (nat_lit
  1099781112080)), ((nat_lit 1048576), (nat_lit 17592455528721)), ((nat_lit 1048576), (nat_lit
  35184642621712)), ((nat_lit 1048576), (nat_lit 68987982354)), ((nat_lit 1048576), (nat_lit
  1168500658704)), ((nat_lit 1048576), (nat_lit 17661175075345)), ((nat_lit 1048576), (nat_lit
  137707528978)), ((nat_lit 1048576), (nat_lit 4563472674)), ((nat_lit 1048576), (nat_lit
  1104076149024)), ((nat_lit 1048576), (nat_lit 17596750565665)), ((nat_lit 1048576), (nat_lit
  73283019298)), ((nat_lit 1048576), (nat_lit 8858509618)), ((nat_lit 1048576), (nat_lit
  1100049613344)), ((nat_lit 1048576), (nat_lit 17592724029985)), ((nat_lit 1048576), (nat_lit
  69256483618)), ((nat_lit 1048576), (nat_lit 4831973938)), ((nat_lit 2097152), (nat_lit
  1099513729296)), ((nat_lit 2097152), (nat_lit 17592188145937)), ((nat_lit 2097152), (nat_lit
  35184375238928)), ((nat_lit 2097152), (nat_lit 68720599570)), ((nat_lit 2097152), (nat_lit
  1168233275920)), ((nat_lit 2097152), (nat_lit 17660907692561)), ((nat_lit 2097152), (nat_lit
  137440146194)), ((nat_lit 2097152), (nat_lit 4296089890)), ((nat_lit 2097152), (nat_lit
  1103808766240)), ((nat_lit 2097152), (nat_lit 17596483182881)), ((nat_lit 2097152), (nat_lit
  73015636514)), ((nat_lit 2097152), (nat_lit 8591126834)), ((nat_lit 2097152), (nat_lit
  269554210)), ((nat_lit 2097152), (nat_lit 1099782230560)), ((nat_lit 2097152), (nat_lit
  17592456647201)), ((nat_lit 2097152), (nat_lit 68989100834)), ((nat_lit 2097152), (nat_lit
  4564591154)), ((nat_lit 2097152), (nat_lit 538055474)), ((nat_lit 3145728), (nat_lit 2171426)),
  ((nat_lit 3145728), (nat_lit 1099514847776)), ((nat_lit 3145728), (nat_lit 17592189264417)),
  ((nat_lit 3145728), (nat_lit 68721718050)), ((nat_lit 3145728), (nat_lit 4297208370)), ((nat_lit
  3145728), (nat_lit 270672690)), ((nat_lit 4194304), (nat_lit 3289906))]
/-- The packed raises of the exponents of numerators. -/
def Et17 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 1168232157440)), ((nat_lit 1048576),
  (nat_lit 17660906574081)),
  ((nat_lit 1048576), (nat_lit 35253093667072)), ((nat_lit 1048576), (nat_lit 1236951704064)),
  ((nat_lit 1048576), (nat_lit 17729626120705)), ((nat_lit 1048576), (nat_lit 1103807647760)),
  ((nat_lit 1048576), (nat_lit 17596482064401)), ((nat_lit 1048576), (nat_lit 35188669157392)),
  ((nat_lit 1048576), (nat_lit 73014518034)), ((nat_lit 1048576), (nat_lit 1172527194384)),
  ((nat_lit 1048576), (nat_lit 17665201611025)), ((nat_lit 1048576), (nat_lit 141734064658)),
  ((nat_lit 1048576), (nat_lit 1108102684704)), ((nat_lit 1048576), (nat_lit 17600777101345)),
  ((nat_lit 1048576), (nat_lit 77309554978)), ((nat_lit 1048576), (nat_lit 1099781112080)),
  ((nat_lit 1048576), (nat_lit 17592455528721)), ((nat_lit 1048576), (nat_lit 35184642621712)),
  ((nat_lit 1048576), (nat_lit 68987982354)), ((nat_lit 1048576), (nat_lit 1168500658704)),
  ((nat_lit 1048576), (nat_lit 17661175075345)), ((nat_lit 1048576), (nat_lit 137707528978)),
  ((nat_lit 1048576), (nat_lit 4563472674)), ((nat_lit 1048576), (nat_lit 1104076149024)),
  ((nat_lit 1048576), (nat_lit 17596750565665)), ((nat_lit 1048576), (nat_lit 73283019298)),
  ((nat_lit 1048576), (nat_lit 8858509618)), ((nat_lit 1048576), (nat_lit 1100049613344)),
  ((nat_lit 1048576), (nat_lit 17592724029985)), ((nat_lit 1048576), (nat_lit 69256483618)),
  ((nat_lit 1048576), (nat_lit 4831973938)), ((nat_lit 2097152), (nat_lit 1099513729296)),
  ((nat_lit 2097152), (nat_lit 17592188145937)), ((nat_lit 2097152), (nat_lit 35184375238928)),
  ((nat_lit 2097152), (nat_lit 68720599570)), ((nat_lit 2097152), (nat_lit 1168233275920)),
  ((nat_lit 2097152), (nat_lit 17660907692561)), ((nat_lit 2097152), (nat_lit 137440146194)),
  ((nat_lit 2097152), (nat_lit 4296089890)), ((nat_lit 2097152), (nat_lit 1103808766240)),
  ((nat_lit 2097152), (nat_lit 17596483182881)), ((nat_lit 2097152), (nat_lit 73015636514)),
  ((nat_lit 2097152), (nat_lit 8591126834)), ((nat_lit 2097152), (nat_lit 269554210)), ((nat_lit
  2097152), (nat_lit 1099782230560)), ((nat_lit 2097152), (nat_lit 17592456647201)), ((nat_lit
  2097152), (nat_lit 68989100834)), ((nat_lit 2097152), (nat_lit 4564591154)), ((nat_lit 2097152),
  (nat_lit 538055474)), ((nat_lit 3145728), (nat_lit 2171426)), ((nat_lit 3145728), (nat_lit
  1099514847776)), ((nat_lit 3145728), (nat_lit 17592189264417)), ((nat_lit 3145728), (nat_lit
  68721718050)), ((nat_lit 3145728), (nat_lit 4297208370)), ((nat_lit 3145728), (nat_lit
  270672690)), ((nat_lit 4194304), (nat_lit 3289906))]
/-- The rows as pairs of natural numbers. -/
def V17 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], [(nat_lit 2),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit
  0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C17 : Cols := ⟨[(nat_lit 1267650600227077605892003201022), (nat_lit
  1298074214633705755337019382300671),
  (nat_lit 1237940038132459870878695424), (nat_lit 1208924666694225153229824), (nat_lit
  1179438700312317133824), (nat_lit 4610557918422498306), (nat_lit 1127000493261824)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  1099512676350), (nat_lit 17592187092991), (nat_lit 68719546624), (nat_lit 4295036944), (nat_lit
  268501264), (nat_lit 0), (nat_lit 1118480)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1184014), (nat_lit 0)]⟩
/-! ### The class 18: 5 lines -/

/-- The exponents of the class 18. -/
noncomputable def A18 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit
  65793), (nat_lit 65794), (nat_lit 65808), (nat_lit 65809), (nat_lit 65824), (nat_lit 69633),
  (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 69888), (nat_lit
  69889), (nat_lit 69904), (nat_lit 131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184),
  (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 18 with the total power of the variables off the face, packed. -/
def tE18 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) (.node .leaf (nat_lit 4369)
  (nat_lit 0) .leaf)) (nat_lit 4384) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 65793)
  (nat_lit 0) .leaf) (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf
  (nat_lit 65809) (nat_lit 0) .leaf))) (nat_lit 65824) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 69633) (nat_lit 0) .leaf) (nat_lit 69634) (nat_lit 0) .leaf) (nat_lit 69648)
  (nat_lit 0) (.node .leaf (nat_lit 69649) (nat_lit 0) .leaf)) (nat_lit 69664) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 69889) (nat_lit 0) .leaf)
  (nat_lit 69904) (nat_lit 0) (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf)))) (nat_lit 131344)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 135169) (nat_lit 0) .leaf)
  (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit 135424) (nat_lit 0) (.node .leaf (nat_lit 1048833)
  (nat_lit 0) .leaf)) (nat_lit 1048834) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1048848)
  (nat_lit 0) .leaf) (nat_lit 1048849) (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit 0) (.node
  .leaf (nat_lit 1052673) (nat_lit 0) .leaf))) (nat_lit 1052674) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0) .leaf) (nat_lit
  1052704) (nat_lit 0) (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf)) (nat_lit 1052929)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit 1114113) (nat_lit
  0) (.node .leaf (nat_lit 1114114) (nat_lit 0) .leaf))))) (nat_lit 1114128) (nat_lit 0) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf) (nat_lit 1114144)
  (nat_lit 0) .leaf) (nat_lit 1114368) (nat_lit 0) (.node .leaf (nat_lit 1114369) (nat_lit 0)
  .leaf)) (nat_lit 1114384) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1118208) (nat_lit 0)
  .leaf) (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node .leaf (nat_lit
  1118464) (nat_lit 0) .leaf))) (nat_lit 1179649) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit 0) .leaf) (nat_lit 1183744)
  (nat_lit 0) (.node .leaf (nat_lit 2097153) (nat_lit 0) .leaf)) (nat_lit 2097154) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 2097168) (nat_lit 0) .leaf) (nat_lit 2097169) (nat_lit 0)
  .leaf) (nat_lit 2097184) (nat_lit 0) (.node .leaf (nat_lit 2097408) (nat_lit 0) .leaf))))
  (nat_lit 2097409) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 2097424)
  (nat_lit 0) .leaf) (nat_lit 2101248) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0) (.node
  .leaf (nat_lit 2101264) (nat_lit 0) .leaf)) (nat_lit 2101504) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 2162688) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit
  2162704) (nat_lit 0) (.node .leaf (nat_lit 2162944) (nat_lit 0) .leaf))) (nat_lit 2166784)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2228224) (nat_lit 0) .leaf) (nat_lit
  3145728) (nat_lit 0) .leaf) (nat_lit 3145729) (nat_lit 0) (.node .leaf (nat_lit 3145744)
  (nat_lit 0) .leaf)) (nat_lit 3145984) (nat_lit 0) (.node (.node .leaf (nat_lit 3149824) (nat_lit
  0) .leaf) (nat_lit 3211264) (nat_lit 0) (.node .leaf (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E18 : List (List ℕ) := (keysK tE18).map (digsK 6)
/-- The rows of the class 18, with the losses. -/
def U18 : List (List ℤ) := [[0, 0, -1, 0, 0, 1], [0, 0, 0, -1, 0, 1], [0, 0, 1, 1, 0, -1, 1], [0,
  0, 1, 1, 1, -2, 1], [1,
  1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, 4], [0, 1, 0, 0, 0, 0], [1, 0,
  0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 18. -/
def S18 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 1], [[0, 0, 1, 0, 0, 1], [0, 0, 1,
  0, 3, 1], [0, 0, 1, 3, 0, 1], [0, 3, 1, 0,
  0, 1], [3, 0, 1, 0, 0, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 0, 1], [0, 0, 0, 1, 3, 1],
  [0, 3, 0, 1, 0, 1], [3, 0, 0, 1, 0, 1]]), ([0, 0, 0, -1, 0, 1], [[0, 0, 1, 1, 0, 1], [0, 0, 1,
  1, 2, 1], [0, 2, 1, 1, 0, 1], [2, 0, 1, 1, 0, 1]]), ([0, 0, 1, 1, 1, -2, 1], [[0, 0, 0, 1, 1,
  1], [0, 0, 1, 0, 1, 1], [0, 2, 0, 1, 1, 1], [0, 2, 1, 0, 1, 1], [2, 0, 0, 1, 1, 1], [2, 0, 1, 0,
  1, 1]]), ([1, 1, 1, 1, 0, -2, 1], [[0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 2, 1], [0, 1, 1, 0, 1, 1],
  [0, 1, 1, 0, 2, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 2, 1], [1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2,
  1]]), ([1, 1, 1, 1, 1, -3, 1], [[0, 0, 1, 1, 1, 1], [0, 1, 1, 1, 0, 1], [1, 0, 1, 1, 0, 1]])]
theorem ok18 : FacetFamily.Ok 5 (A18.map fun a => (a, 1)) U18 ![15, 15, 16, 16, 23] 23 4 S18 :=
  by decide +kernel
/-- The facet family of the class 18. -/
noncomputable def F18 : FacetFamily 5 := FacetFamily.ofCheck (A18.map fun a => (a, 1)) U18 _ _ 4
  S18 ok18
/-- The packed raises of the exponents. -/
def As18 : List ℕ := [(nat_lit 1172526137600), (nat_lit 1176822219008), (nat_lit 1168499605760),
  (nat_lit
  1172795687168), (nat_lit 1168769155328), (nat_lit 17665200488464), (nat_lit 17669496569872),
  (nat_lit 17661173956624), (nat_lit 17665470038032), (nat_lit 17661443506192), (nat_lit
  18695992639489), (nat_lit 18700288720897), (nat_lit 18691966107649), (nat_lit 18696262189057),
  (nat_lit 18692235657217), (nat_lit 18760417153280), (nat_lit 18764713234688), (nat_lit
  18760686702848), (nat_lit 35257387585552), (nat_lit 35253361053712), (nat_lit 36288179736577),
  (nat_lit 36284153204737), (nat_lit 36352604250368)]
/-- The packed raises of all exponents. -/
def Es18 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1172526137600)), ((nat_lit 0), (nat_lit
  1176822219008)), ((nat_lit 0),
  (nat_lit 1168499605760)), ((nat_lit 0), (nat_lit 1172795687168)), ((nat_lit 0), (nat_lit
  1168769155328)), ((nat_lit 0), (nat_lit 17665200488464)), ((nat_lit 0), (nat_lit
  17669496569872)), ((nat_lit 0), (nat_lit 17661173956624)), ((nat_lit 0), (nat_lit
  17665470038032)), ((nat_lit 0), (nat_lit 17661443506192)), ((nat_lit 0), (nat_lit
  18695992639489)), ((nat_lit 0), (nat_lit 18700288720897)), ((nat_lit 0), (nat_lit
  18691966107649)), ((nat_lit 0), (nat_lit 18696262189057)), ((nat_lit 0), (nat_lit
  18692235657217)), ((nat_lit 0), (nat_lit 18760417153280)), ((nat_lit 0), (nat_lit
  18764713234688)), ((nat_lit 0), (nat_lit 18760686702848)), ((nat_lit 0), (nat_lit
  35257387585552)), ((nat_lit 0), (nat_lit 35253361053712)), ((nat_lit 0), (nat_lit
  36288179736577)), ((nat_lit 0), (nat_lit 36284153204737)), ((nat_lit 0), (nat_lit
  36352604250368)), ((nat_lit 1048576), (nat_lit 73014509840)), ((nat_lit 1048576), (nat_lit
  77310591248)), ((nat_lit 1048576), (nat_lit 68987978000)), ((nat_lit 1048576), (nat_lit
  73284059408)), ((nat_lit 1048576), (nat_lit 69257527568)), ((nat_lit 1048576), (nat_lit
  1103806660865)), ((nat_lit 1048576), (nat_lit 1108102742273)), ((nat_lit 1048576), (nat_lit
  1099780129025)), ((nat_lit 1048576), (nat_lit 1104076210433)), ((nat_lit 1048576), (nat_lit
  1100049678593)), ((nat_lit 1048576), (nat_lit 1168231174656)), ((nat_lit 1048576), (nat_lit
  1172527256064)), ((nat_lit 1048576), (nat_lit 1168500724224)), ((nat_lit 1048576), (nat_lit
  17596481011729)), ((nat_lit 1048576), (nat_lit 17600777093137)), ((nat_lit 1048576), (nat_lit
  17592454479889)), ((nat_lit 1048576), (nat_lit 17596750561297)), ((nat_lit 1048576), (nat_lit
  17592724029457)), ((nat_lit 1048576), (nat_lit 17660905525520)), ((nat_lit 1048576), (nat_lit
  17665201606928)), ((nat_lit 1048576), (nat_lit 17661175075088)), ((nat_lit 1048576), (nat_lit
  18691697676545)), ((nat_lit 1048576), (nat_lit 18695993757953)), ((nat_lit 1048576), (nat_lit
  18691967226113)), ((nat_lit 1048576), (nat_lit 18760418271744)), ((nat_lit 1048576), (nat_lit
  35188668108817)), ((nat_lit 1048576), (nat_lit 35184641576977)), ((nat_lit 1048576), (nat_lit
  35253092622608)), ((nat_lit 1048576), (nat_lit 36283884773633)), ((nat_lit 2097152), (nat_lit
  4295033105)), ((nat_lit 2097152), (nat_lit 8591114513)), ((nat_lit 2097152), (nat_lit
  268501265)), ((nat_lit 2097152), (nat_lit 4564582673)), ((nat_lit 2097152), (nat_lit
  538050833)), ((nat_lit 2097152), (nat_lit 68719546896)), ((nat_lit 2097152), (nat_lit
  73015628304)), ((nat_lit 2097152), (nat_lit 68989096464)), ((nat_lit 2097152), (nat_lit
  1099511697921)), ((nat_lit 2097152), (nat_lit 1103807779329)), ((nat_lit 2097152), (nat_lit
  1099781247489)), ((nat_lit 2097152), (nat_lit 1168232293120)), ((nat_lit 2097152), (nat_lit
  17592186048785)), ((nat_lit 2097152), (nat_lit 17596482130193)), ((nat_lit 2097152), (nat_lit
  17592455598353)), ((nat_lit 2097152), (nat_lit 17660906643984)), ((nat_lit 2097152), (nat_lit
  18691698795009)), ((nat_lit 2097152), (nat_lit 35184373145873)), ((nat_lit 3145728), (nat_lit
  70161)), ((nat_lit 3145728), (nat_lit 4296151569)), ((nat_lit 3145728), (nat_lit 269619729)),
  ((nat_lit 3145728), (nat_lit 68720665360)), ((nat_lit 3145728), (nat_lit 1099512816385)),
  ((nat_lit 3145728), (nat_lit 17592187167249)), ((nat_lit 4194304), (nat_lit 1188625))]
/-- The packed raises of the exponents of numerators. -/
def Et18 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 73014509840)), ((nat_lit 1048576),
  (nat_lit 77310591248)),
  ((nat_lit 1048576), (nat_lit 68987978000)), ((nat_lit 1048576), (nat_lit 73284059408)),
  ((nat_lit 1048576), (nat_lit 69257527568)), ((nat_lit 1048576), (nat_lit 1103806660865)),
  ((nat_lit 1048576), (nat_lit 1108102742273)), ((nat_lit 1048576), (nat_lit 1099780129025)),
  ((nat_lit 1048576), (nat_lit 1104076210433)), ((nat_lit 1048576), (nat_lit 1100049678593)),
  ((nat_lit 1048576), (nat_lit 1168231174656)), ((nat_lit 1048576), (nat_lit 1172527256064)),
  ((nat_lit 1048576), (nat_lit 1168500724224)), ((nat_lit 1048576), (nat_lit 17596481011729)),
  ((nat_lit 1048576), (nat_lit 17600777093137)), ((nat_lit 1048576), (nat_lit 17592454479889)),
  ((nat_lit 1048576), (nat_lit 17596750561297)), ((nat_lit 1048576), (nat_lit 17592724029457)),
  ((nat_lit 1048576), (nat_lit 17660905525520)), ((nat_lit 1048576), (nat_lit 17665201606928)),
  ((nat_lit 1048576), (nat_lit 17661175075088)), ((nat_lit 1048576), (nat_lit 18691697676545)),
  ((nat_lit 1048576), (nat_lit 18695993757953)), ((nat_lit 1048576), (nat_lit 18691967226113)),
  ((nat_lit 1048576), (nat_lit 18760418271744)), ((nat_lit 1048576), (nat_lit 35188668108817)),
  ((nat_lit 1048576), (nat_lit 35184641576977)), ((nat_lit 1048576), (nat_lit 35253092622608)),
  ((nat_lit 1048576), (nat_lit 36283884773633)), ((nat_lit 2097152), (nat_lit 4295033105)),
  ((nat_lit 2097152), (nat_lit 8591114513)), ((nat_lit 2097152), (nat_lit 268501265)), ((nat_lit
  2097152), (nat_lit 4564582673)), ((nat_lit 2097152), (nat_lit 538050833)), ((nat_lit 2097152),
  (nat_lit 68719546896)), ((nat_lit 2097152), (nat_lit 73015628304)), ((nat_lit 2097152), (nat_lit
  68989096464)), ((nat_lit 2097152), (nat_lit 1099511697921)), ((nat_lit 2097152), (nat_lit
  1103807779329)), ((nat_lit 2097152), (nat_lit 1099781247489)), ((nat_lit 2097152), (nat_lit
  1168232293120)), ((nat_lit 2097152), (nat_lit 17592186048785)), ((nat_lit 2097152), (nat_lit
  17596482130193)), ((nat_lit 2097152), (nat_lit 17592455598353)), ((nat_lit 2097152), (nat_lit
  17660906643984)), ((nat_lit 2097152), (nat_lit 18691698795009)), ((nat_lit 2097152), (nat_lit
  35184373145873)), ((nat_lit 3145728), (nat_lit 70161)), ((nat_lit 3145728), (nat_lit
  4296151569)), ((nat_lit 3145728), (nat_lit 269619729)), ((nat_lit 3145728), (nat_lit
  68720665360)), ((nat_lit 3145728), (nat_lit 1099512816385)), ((nat_lit 3145728), (nat_lit
  17592187167249)), ((nat_lit 4194304), (nat_lit 1188625))]
/-- The rows as pairs of natural numbers. -/
def V18 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit
  0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C18 : Cols := ⟨[(nat_lit 1208924667820123986329600), (nat_lit 1179439826212222926848), (nat_lit
  1237940038133585770785538047), (nat_lit 1267650600227077606992589618176), (nat_lit
  1298074214633705755337020456042496), (nat_lit 4608306117535073281), (nat_lit 1127000493260800)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 4296081408), (nat_lit 269549568), (nat_lit 68720595199), (nat_lit 1099512746224),
  (nat_lit 17592187097088), (nat_lit 0), (nat_lit 1118464)], [(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 3285231), (nat_lit 0)]⟩
/-! ### The class 19: 5 lines -/

/-- The exponents of the class 19. -/
noncomputable def A19 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
  (nat_lit 65809), (nat_lit 65824), (nat_lit
  66049), (nat_lit 66064), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649),
  (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 70144), (nat_lit
  73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 131329), (nat_lit 131344), (nat_lit 135169),
  (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 19 with the total power of the variables off the face, packed. -/
def tE19 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node (.node .leaf (nat_lit
  65809) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) .leaf)) (nat_lit 66049) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 66064) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0) .leaf)
  (nat_lit 69634) (nat_lit 0) (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit
  69649) (nat_lit 0) .leaf))) (nat_lit 69664) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit
  0) (.node (.node .leaf (nat_lit 70144) (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit 0) .leaf))
  (nat_lit 73744) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf)
  (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) (.node .leaf (nat_lit 135169)
  (nat_lit 0) .leaf)))) (nat_lit 135184) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit 1048834)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1048848) (nat_lit 0) .leaf) (nat_lit 1048849) (nat_lit
  0) .leaf)) (nat_lit 1048864) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1049089) (nat_lit
  0) .leaf) (nat_lit 1049104) (nat_lit 0) .leaf) (nat_lit 1052673) (nat_lit 0) (.node .leaf
  (nat_lit 1052674) (nat_lit 0) .leaf))) (nat_lit 1052688) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 1052689) (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) .leaf) (nat_lit
  1052928) (nat_lit 0) (.node (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit 1052944)
  (nat_lit 0) .leaf)) (nat_lit 1053184) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1056769)
  (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) .leaf) (nat_lit 1057024) (nat_lit 0) (.node
  .leaf (nat_lit 1114113) (nat_lit 0) .leaf))))) (nat_lit 1114114) (nat_lit 0) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114129)
  (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0) (.node (.node .leaf (nat_lit 1114368) (nat_lit
  0) .leaf) (nat_lit 1114369) (nat_lit 0) .leaf)) (nat_lit 1114384) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 1114624) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit
  1118209) (nat_lit 0) (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf))) (nat_lit 1118464)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit
  1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) (.node (.node .leaf (nat_lit 1179904)
  (nat_lit 0) .leaf) (nat_lit 1183744) (nat_lit 0) .leaf)) (nat_lit 2097153) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 2097154) (nat_lit 0) .leaf) (nat_lit 2097168) (nat_lit 0) .leaf)
  (nat_lit 2097169) (nat_lit 0) (.node .leaf (nat_lit 2097184) (nat_lit 0) .leaf)))) (nat_lit
  2097408) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 2097409) (nat_lit 0)
  .leaf) (nat_lit 2097424) (nat_lit 0) .leaf) (nat_lit 2097664) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2101248) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0) .leaf)) (nat_lit 2101264)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2101504) (nat_lit 0) .leaf) (nat_lit 2105344)
  (nat_lit 0) .leaf) (nat_lit 2162688) (nat_lit 0) (.node .leaf (nat_lit 2162689) (nat_lit 0)
  .leaf))) (nat_lit 2162704) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2162944)
  (nat_lit 0) .leaf) (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 2228224) (nat_lit 0) (.node
  (.node .leaf (nat_lit 3145728) (nat_lit 0) .leaf) (nat_lit 3145729) (nat_lit 0) .leaf)) (nat_lit
  3145744) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 3145984) (nat_lit 0) .leaf) (nat_lit
  3149824) (nat_lit 0) .leaf) (nat_lit 3211264) (nat_lit 0) (.node .leaf (nat_lit 4194304)
  (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E19 : List (List ℕ) := (keysK tE19).map (digsK 6)
/-- The rows of the class 19, with the losses. -/
def U19 : List (List ℤ) := [[0, 0, 0, 0, 1, -1, 1], [0, 0, 1, 1, 0, -1, 1], [1, 1, 0, 1, 0, -1,
  1], [1, 1, 1, 0, 0, -1, 1],
  [1, 1, 1, 1, 0, -2, 1], [-1, -1, -1, -1, -1, 4], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1,
  0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 19. -/
def S19 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, 1, -1, 1], [[0, 0, 0, 0, 1, 1], [0, 0,
  0, 3, 1, 1], [0, 0, 3, 0, 1, 1], [0, 3, 0,
  0, 1, 1], [3, 0, 0, 0, 1, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 3,
  1], [0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 3, 1], [0, 2, 0, 1, 1, 1], [0, 2, 1, 0, 1, 1], [2, 0, 0, 1,
  1, 1], [2, 0, 1, 0, 1, 1]]), ([1, 1, 0, 1, 0, -1, 1], [[0, 0, 2, 1, 1, 1], [0, 1, 1, 0, 1, 1],
  [0, 1, 1, 0, 2, 1], [0, 1, 2, 0, 1, 1], [1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 1], [1, 0, 2, 0, 1,
  1]]), ([1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 2, 1, 1], [0, 0, 0, 2, 2, 1], [0, 0, 1, 1, 1, 1], [0,
  0, 1, 1, 2, 1], [0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 2, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 2,
  1]]), ([1, 1, 1, 0, 0, -1, 1], [[0, 0, 1, 2, 1, 1], [0, 1, 0, 2, 1, 1], [1, 0, 0, 2, 1, 1]])]
theorem ok19 : FacetFamily.Ok 5 (A19.map fun a => (a, 1)) U19 ![13, 13, 18, 18, 29] 24 4 S19 :=
  by decide +kernel
/-- The facet family of the class 19. -/
noncomputable def F19 : FacetFamily 5 := FacetFamily.ofCheck (A19.map fun a => (a, 1)) U19 _ _ 4
  S19 ok19
/-- The packed raises of the exponents. -/
def As19 : List ℕ := [(nat_lit 1168499544064), (nat_lit 1237219090688), (nat_lit 1104075034624),
  (nat_lit
  1172794581248), (nat_lit 1108370071808), (nat_lit 1168768049168), (nat_lit 1104343539728),
  (nat_lit 1168247881984), (nat_lit 1236967428608), (nat_lit 1103823372544), (nat_lit
  1172542919168), (nat_lit 1108118409728), (nat_lit 1099796840464), (nat_lit 1168516387088),
  (nat_lit 1104091877648), (nat_lit 1100065345568), (nat_lit 1168264725008), (nat_lit
  1103840215568), (nat_lit 1099813683488), (nat_lit 2268011171841), (nat_lit 2203586662401),
  (nat_lit 2267759509761), (nat_lit 2203335000321), (nat_lit 2199308468241)]
/-- The packed raises of all exponents. -/
def Es19 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1168499544064)), ((nat_lit 0), (nat_lit
  1237219090688)), ((nat_lit 0),
  (nat_lit 1104075034624)), ((nat_lit 0), (nat_lit 1172794581248)), ((nat_lit 0), (nat_lit
  1108370071808)), ((nat_lit 0), (nat_lit 1168768049168)), ((nat_lit 0), (nat_lit 1104343539728)),
  ((nat_lit 0), (nat_lit 1168247881984)), ((nat_lit 0), (nat_lit 1236967428608)), ((nat_lit 0),
  (nat_lit 1103823372544)), ((nat_lit 0), (nat_lit 1172542919168)), ((nat_lit 0), (nat_lit
  1108118409728)), ((nat_lit 0), (nat_lit 1099796840464)), ((nat_lit 0), (nat_lit 1168516387088)),
  ((nat_lit 0), (nat_lit 1104091877648)), ((nat_lit 0), (nat_lit 1100065345568)), ((nat_lit 0),
  (nat_lit 1168264725008)), ((nat_lit 0), (nat_lit 1103840215568)), ((nat_lit 0), (nat_lit
  1099813683488)), ((nat_lit 0), (nat_lit 2268011171841)), ((nat_lit 0), (nat_lit 2203586662401)),
  ((nat_lit 0), (nat_lit 2267759509761)), ((nat_lit 0), (nat_lit 2203335000321)), ((nat_lit 0),
  (nat_lit 2199308468241)), ((nat_lit 1048576), (nat_lit 68987986192)), ((nat_lit 1048576),
  (nat_lit 137707532816)), ((nat_lit 1048576), (nat_lit 4563476752)), ((nat_lit 1048576), (nat_lit
  73283023376)), ((nat_lit 1048576), (nat_lit 8858513936)), ((nat_lit 1048576), (nat_lit
  69256491296)), ((nat_lit 1048576), (nat_lit 4831981856)), ((nat_lit 1048576), (nat_lit
  68736324112)), ((nat_lit 1048576), (nat_lit 137455870736)), ((nat_lit 1048576), (nat_lit
  4311814672)), ((nat_lit 1048576), (nat_lit 73031361296)), ((nat_lit 1048576), (nat_lit
  8606851856)), ((nat_lit 1048576), (nat_lit 285282592)), ((nat_lit 1048576), (nat_lit
  69004829216)), ((nat_lit 1048576), (nat_lit 4580319776)), ((nat_lit 1048576), (nat_lit
  553787696)), ((nat_lit 1048576), (nat_lit 68753167136)), ((nat_lit 1048576), (nat_lit
  4328657696)), ((nat_lit 1048576), (nat_lit 302125616)), ((nat_lit 1048576), (nat_lit
  1168231108865)), ((nat_lit 1048576), (nat_lit 1236950655489)), ((nat_lit 1048576), (nat_lit
  1103806599425)), ((nat_lit 1048576), (nat_lit 1172526146049)), ((nat_lit 1048576), (nat_lit
  1108101636609)), ((nat_lit 1048576), (nat_lit 1099780067345)), ((nat_lit 1048576), (nat_lit
  1168499613969)), ((nat_lit 1048576), (nat_lit 1104075104529)), ((nat_lit 1048576), (nat_lit
  1100048572449)), ((nat_lit 1048576), (nat_lit 1099528405265)), ((nat_lit 1048576), (nat_lit
  1168247951889)), ((nat_lit 1048576), (nat_lit 1103823442449)), ((nat_lit 1048576), (nat_lit
  1099796910369)), ((nat_lit 1048576), (nat_lit 1099545248289)), ((nat_lit 1048576), (nat_lit
  2267742736642)), ((nat_lit 1048576), (nat_lit 2203318227202)), ((nat_lit 1048576), (nat_lit
  2199291695122)), ((nat_lit 1048576), (nat_lit 2199040033042)), ((nat_lit 2097152), (nat_lit
  68719550993)), ((nat_lit 2097152), (nat_lit 137439097617)), ((nat_lit 2097152), (nat_lit
  4295041553)), ((nat_lit 2097152), (nat_lit 73014588177)), ((nat_lit 2097152), (nat_lit
  8590078737)), ((nat_lit 2097152), (nat_lit 268509473)), ((nat_lit 2097152), (nat_lit
  68988056097)), ((nat_lit 2097152), (nat_lit 4563546657)), ((nat_lit 2097152), (nat_lit
  537014577)), ((nat_lit 2097152), (nat_lit 16847393)), ((nat_lit 2097152), (nat_lit
  68736394017)), ((nat_lit 2097152), (nat_lit 4311884577)), ((nat_lit 2097152), (nat_lit
  285352497)), ((nat_lit 2097152), (nat_lit 33690417)), ((nat_lit 2097152), (nat_lit
  1099511632146)), ((nat_lit 2097152), (nat_lit 1168231178770)), ((nat_lit 2097152), (nat_lit
  1103806669330)), ((nat_lit 2097152), (nat_lit 1099780137250)), ((nat_lit 2097152), (nat_lit
  1099528475170)), ((nat_lit 2097152), (nat_lit 2199023259923)), ((nat_lit 3145728), (nat_lit
  74274)), ((nat_lit 3145728), (nat_lit 68719620898)), ((nat_lit 3145728), (nat_lit 4295111458)),
  ((nat_lit 3145728), (nat_lit 268579378)), ((nat_lit 3145728), (nat_lit 16917298)), ((nat_lit
  3145728), (nat_lit 1099511702051)), ((nat_lit 4194304), (nat_lit 144179))]
/-- The packed raises of the exponents of numerators. -/
def Et19 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 68987986192)), ((nat_lit 1048576),
  (nat_lit 137707532816)),
  ((nat_lit 1048576), (nat_lit 4563476752)), ((nat_lit 1048576), (nat_lit 73283023376)), ((nat_lit
  1048576), (nat_lit 8858513936)), ((nat_lit 1048576), (nat_lit 69256491296)), ((nat_lit 1048576),
  (nat_lit 4831981856)), ((nat_lit 1048576), (nat_lit 68736324112)), ((nat_lit 1048576), (nat_lit
  137455870736)), ((nat_lit 1048576), (nat_lit 4311814672)), ((nat_lit 1048576), (nat_lit
  73031361296)), ((nat_lit 1048576), (nat_lit 8606851856)), ((nat_lit 1048576), (nat_lit
  285282592)), ((nat_lit 1048576), (nat_lit 69004829216)), ((nat_lit 1048576), (nat_lit
  4580319776)), ((nat_lit 1048576), (nat_lit 553787696)), ((nat_lit 1048576), (nat_lit
  68753167136)), ((nat_lit 1048576), (nat_lit 4328657696)), ((nat_lit 1048576), (nat_lit
  302125616)), ((nat_lit 1048576), (nat_lit 1168231108865)), ((nat_lit 1048576), (nat_lit
  1236950655489)), ((nat_lit 1048576), (nat_lit 1103806599425)), ((nat_lit 1048576), (nat_lit
  1172526146049)), ((nat_lit 1048576), (nat_lit 1108101636609)), ((nat_lit 1048576), (nat_lit
  1099780067345)), ((nat_lit 1048576), (nat_lit 1168499613969)), ((nat_lit 1048576), (nat_lit
  1104075104529)), ((nat_lit 1048576), (nat_lit 1100048572449)), ((nat_lit 1048576), (nat_lit
  1099528405265)), ((nat_lit 1048576), (nat_lit 1168247951889)), ((nat_lit 1048576), (nat_lit
  1103823442449)), ((nat_lit 1048576), (nat_lit 1099796910369)), ((nat_lit 1048576), (nat_lit
  1099545248289)), ((nat_lit 1048576), (nat_lit 2267742736642)), ((nat_lit 1048576), (nat_lit
  2203318227202)), ((nat_lit 1048576), (nat_lit 2199291695122)), ((nat_lit 1048576), (nat_lit
  2199040033042)), ((nat_lit 2097152), (nat_lit 68719550993)), ((nat_lit 2097152), (nat_lit
  137439097617)), ((nat_lit 2097152), (nat_lit 4295041553)), ((nat_lit 2097152), (nat_lit
  73014588177)), ((nat_lit 2097152), (nat_lit 8590078737)), ((nat_lit 2097152), (nat_lit
  268509473)), ((nat_lit 2097152), (nat_lit 68988056097)), ((nat_lit 2097152), (nat_lit
  4563546657)), ((nat_lit 2097152), (nat_lit 537014577)), ((nat_lit 2097152), (nat_lit 16847393)),
  ((nat_lit 2097152), (nat_lit 68736394017)), ((nat_lit 2097152), (nat_lit 4311884577)), ((nat_lit
  2097152), (nat_lit 285352497)), ((nat_lit 2097152), (nat_lit 33690417)), ((nat_lit 2097152),
  (nat_lit 1099511632146)), ((nat_lit 2097152), (nat_lit 1168231178770)), ((nat_lit 2097152),
  (nat_lit 1103806669330)), ((nat_lit 2097152), (nat_lit 1099780137250)), ((nat_lit 2097152),
  (nat_lit 1099528475170)), ((nat_lit 2097152), (nat_lit 2199023259923)), ((nat_lit 3145728),
  (nat_lit 74274)), ((nat_lit 3145728), (nat_lit 68719620898)), ((nat_lit 3145728), (nat_lit
  4295111458)), ((nat_lit 3145728), (nat_lit 268579378)), ((nat_lit 3145728), (nat_lit 16917298)),
  ((nat_lit 3145728), (nat_lit 1099511702051)), ((nat_lit 4194304), (nat_lit 144179))]
/-- The rows as pairs of natural numbers. -/
def V19 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit
  0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C19 : Cols := ⟨[(nat_lit 1237940039284255475578699776), (nat_lit 1208925818489829854281728),
  (nat_lit
  1180590495918089831424), (nat_lit 1151796704212681728), (nat_lit
  1267650600228228275596796362753), (nat_lit 4501399529323519), (nat_lit 1100586419201)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 68719546624), (nat_lit 4295037184), (nat_lit 268505104), (nat_lit 16843024), (nat_lit
  1099511627777), (nat_lit 0), (nat_lit 69905)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 135441), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
