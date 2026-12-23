/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysicalSector

/-!
# Sector data of the six-line master I₆

The Lee–Pomeransky polynomial `U + F` of the Laporta–Remiddi integral on the lines
`D₁ D₃ D₅ D₆ D₇ D₈` (their eq. (9), `p² = -1`), with one parameter per line in this order, and a
splitting tree for each of its 64 boxes. The trees are in preorder, with six-bit codes (`36` a leaf,
`6i + j` a split) and thirty codes per packed integer. They come from an untrusted search
and are checked by the kernel, as are the leaf exponents
(`QED/ThreeLoopE/SetEMastersPhysicalSector.lean`).
-/

@[expose] public section

open QED.DimReg.Sector

namespace QED.ThreeLoopE

/-- The Lee–Pomeransky polynomial `U + F` of I₆, parameters on `D₁ D₃ D₅ D₆ D₇ D₈`. -/
def i6LPPoly : NPoly :=
  [([0, 0, 0, 1, 1, 1], 1), ([0, 0, 1, 1, 1, 0], 1), ([0, 0, 2, 1, 1, 0], 1),
  ([0, 1, 0, 0, 1, 1], 1), ([0, 1, 0, 1, 0, 1], 1), ([0, 1, 0, 1, 1, 0], 1),
  ([0, 1, 1, 0, 1, 0], 1), ([0, 1, 1, 1, 0, 0], 1), ([0, 1, 1, 1, 1, 0], 2),
  ([0, 1, 2, 0, 1, 0], 1), ([0, 1, 2, 1, 0, 0], 1), ([0, 2, 0, 0, 1, 1], 1),
  ([0, 2, 0, 1, 0, 1], 1), ([0, 2, 0, 1, 1, 0], 1), ([0, 2, 1, 0, 1, 0], 1),
  ([0, 2, 1, 1, 0, 0], 1), ([1, 0, 0, 0, 1, 1], 1), ([1, 0, 1, 0, 1, 0], 1),
  ([1, 0, 2, 0, 1, 0], 1), ([1, 1, 0, 0, 0, 1], 1), ([1, 1, 0, 0, 1, 0], 1),
  ([1, 1, 0, 0, 1, 1], 2), ([1, 1, 1, 0, 0, 0], 1), ([1, 1, 1, 0, 1, 0], 2),
  ([1, 1, 2, 0, 0, 0], 1), ([1, 2, 0, 0, 0, 1], 1), ([1, 2, 0, 0, 1, 0], 1),
  ([1, 2, 1, 0, 0, 0], 1), ([2, 0, 0, 0, 1, 1], 1), ([2, 0, 1, 0, 1, 0], 1),
  ([2, 1, 0, 0, 0, 1], 1), ([2, 1, 0, 0, 1, 0], 1), ([2, 1, 1, 0, 0, 0], 1)]

/-- The partial degrees of the polynomial. -/
def i6LPDeg : List ℕ := [2, 2, 2, 1, 1, 1]

/-- A convergence direction of the powers. -/
def i6LPWeight : Fin 6 → ℕ := ![1, 2, 1, 1, 1, 1]

/-- The packed splitting trees, ordered by the box flag index. -/
def i6LPTrees : List (List ℕ) := [
  [870765376689879339283220340410431257979617873434547267,
   867772860163771304019204367452379113826290967050602763,
   875557153867159910322178885528253460802676940240365860,
   873089895043938239677194954319199753115454076902589860,
   252945764997957169441556897546395489589036452923691748,
   875708586274560130072874235730821345968087436786411812, 42163870180831805698],
  [199087202769016243815555975453734773314257],
  [873089759031886476691961289729765883906298619090555971, 2897476715919146875656699135844],
  [707304583068169608964937537],
  [199113059109280740912979709571170980368586],
  [2512599007370],
  [707238469807930930686346632],
  [42163830186103021640],
  [199087202769016243815555975453734773314257],
  [875546175477940263891422704789206358269853727021978698,
   875709150728904193439041790271168883156458688101892644, 42158355030513583107],
  [2512833889373],
  [875515595112877760233580754370870094000840230215996419, 2897476352296927911022930432228],
  [149770],
  [199113099998609834178852101984227519164618],
  [149768],
  [862458840777951484557497052114444718072172755970166984, 10293941442713892],
  [866355267601076638478087963631986205889569013922337347, 2896945326907854648660688257188],
  [2512699671249],
  [707247914450261727476019535],
  [149761],
  [2512582230217],
  [149762],
  [149768],
  [199071260947185727717221120074669092769928],
  [2512699671249],
  [199069921182437957256091246732537395950289],
  [36],
  [42163838913469628483],
  [36],
  [42163838982190678147],
  [707271526374718405971371016],
  [85325767619353460932947802742379132128092296755609736,
   875708601382275136492780082947064163341430168681986340,
   875708492734127988204013516315695273291800728837439631, 172672559633378728625572],
  [199113059109280740912979709571170980368586],
  [149770],
  [2512615784726],
  [149761],
  [868601258133856736703759630628144847203058466146312394,
   868601207473184226165976920920002936417344167038305380, 42158637123960718436],
  [199072584180224799442243379166195621581898],
  [875545738004330594964374441685324015542370804955383172, 2897119483033003772812180096100],
  [420588386452761280463989753767662256930165683433799761, 10292635865458980],
  [149770],
  [42154695512210424010],
  [36],
  [42163838913469628483],
  [42158637123960718410],
  [85518723613027811676364276141099698600258336281080906,
   78409980403028827622392842270600872685338721183219857, 707238432022727720585805967],
  [42158636505490305553],
  [862990826617295309074256434140156465942850136657138179,
   865606592460545428418574598241492802381645077295810831,
   875709792298939875235928445596521212957492385180172900,
   875708587701807822806093640661899360803045423756882001, 48611623220131238685153678244787003585],
  [2512582230217],
  [36],
  [36],
  [707247914666997467059442369],
  [199088534917656032655020125853680810397897],
  [42158636093173420177],
  [42158636505490305553],
  [873089895037508808898787893301345235053373736305885697,
   875670786277720950363967201892533978845619850941896971,
   875511237250215369947161932882788536201572091603994440, 172703178765158916966244],
  [36],
  [613431555],
  [199077898497533894710890575919913448290134],
  [85516302339195309089327324847401539758257539279238977,
   875629847873865281560583941168400270493643757122636042,
   863364934685886694942601227008738319768394683218018653, 613456137],
  [613488913],
  [408405357642416130544135873329917653992266645573529809, 2512850667778],
  [868226473734534898523928700429455328543920650125927496,
   243740891049680439686782238650370782845270652052456420,
   266978731988340276261514068205021400850330973084104996, 613456164],
  [875709144328590964807103542410876194077174774204269185,
   707981376130902020197489126261765764100060444669132951,
   868401215097248136757680303756106617770983508269744484,
   868602983676166434843002568821665287438470765556680989,
   870845028095720442614539329225116601741169702340704529,
   708094990744769187089304094410195896226751174497159453,
   420674167674076284966286205458038125652492436261320975,
   564230615574519324852414549516777227793911103112757988,
   865820266011099787079337085930434135830484709842950411,
   868601757197356882214684627142280772189318027756505354,
   866358108597890286100658760022055143502112093745596683,
   420639733896176726757903699248465549219646888943311127,
   868601805913544835614143002072664389393345574373574500,
   875548000927845270086655540049201123266003251363203345,
   540354383722891222054265880684003938681569029282343176,
   865982703916580966633405134420827770013014466312948004,
   420641005573870927768158631802138063686374888532145572,
   875635709568704563850877736969659050338662962965797156,
   865089543112921129121347679003659704187541970702189533,
   864111476271963777958282131182038632659389437367572772,
   868602983672135848506027945403427350610278116188111965,
   27152157872730172011964404074929180274553332595284229,
   868226474307383968748685281620159725718172615674171664,
   868601221032035911577816239805730341788469658024297508,
   109463327240115727109260027268425552169359002144127261,
   205043342626572577117110589605922059232596908840130827,
   875709152880095901607780738629074790020708192707721508,
   277077835037477453047593325578485296689140235014914370,
   864111525101187465552378273776111476913888933794169956, 48601055451551930414434924294537836817]]

private theorem i6LPBoxes0 :
    (List.range' 0 8).all (setESixBoxOk i6LPPoly i6LPDeg i6LPTrees i6LPWeight 2) = true := by
  decide +kernel

private theorem i6LPBoxes8 :
    (List.range' 8 8).all (setESixBoxOk i6LPPoly i6LPDeg i6LPTrees i6LPWeight 2) = true := by
  decide +kernel

private theorem i6LPBoxes16 :
    (List.range' 16 8).all (setESixBoxOk i6LPPoly i6LPDeg i6LPTrees i6LPWeight 2) = true := by
  decide +kernel

private theorem i6LPBoxes24 :
    (List.range' 24 8).all (setESixBoxOk i6LPPoly i6LPDeg i6LPTrees i6LPWeight 2) = true := by
  decide +kernel

private theorem i6LPBoxes32 :
    (List.range' 32 8).all (setESixBoxOk i6LPPoly i6LPDeg i6LPTrees i6LPWeight 2) = true := by
  decide +kernel

private theorem i6LPBoxes40 :
    (List.range' 40 8).all (setESixBoxOk i6LPPoly i6LPDeg i6LPTrees i6LPWeight 2) = true := by
  decide +kernel

private theorem i6LPBoxes48 :
    (List.range' 48 8).all (setESixBoxOk i6LPPoly i6LPDeg i6LPTrees i6LPWeight 2) = true := by
  decide +kernel

private theorem i6LPBoxes56 :
    (List.range' 56 8).all (setESixBoxOk i6LPPoly i6LPDeg i6LPTrees i6LPWeight 2) = true := by
  decide +kernel

/-- The sector checks on all boxes. -/
theorem i6LPBoxes_ok (b : ℕ) (hb : b < 64) :
    setESixBoxOk i6LPPoly i6LPDeg i6LPTrees i6LPWeight 2 b = true := by
  have h (a : ℕ) (hc : (List.range' a 8).all
      (setESixBoxOk i6LPPoly i6LPDeg i6LPTrees i6LPWeight 2) = true) (ha : a ≤ b)
      (hb' : b < a + 8) :
      setESixBoxOk i6LPPoly i6LPDeg i6LPTrees i6LPWeight 2 b = true :=
    List.all_eq_true.mp hc b (List.mem_range'_1.2 ⟨ha, hb'⟩)
  by_cases h8 : b < 8
  · exact h 0 i6LPBoxes0 (by omega) (by omega)
  by_cases h16 : b < 16
  · exact h 8 i6LPBoxes8 (by omega) (by omega)
  by_cases h24 : b < 24
  · exact h 16 i6LPBoxes16 (by omega) (by omega)
  by_cases h32 : b < 32
  · exact h 24 i6LPBoxes24 (by omega) (by omega)
  by_cases h40 : b < 40
  · exact h 32 i6LPBoxes32 (by omega) (by omega)
  by_cases h48 : b < 48
  · exact h 40 i6LPBoxes40 (by omega) (by omega)
  by_cases h56 : b < 56
  · exact h 48 i6LPBoxes48 (by omega) (by omega)
  exact h 56 i6LPBoxes56 (by omega) (by omega)

private theorem i6LPForms0 :
    (List.range' 0 8).all (setESixFormsOk i6LPPoly i6LPDeg i6LPTrees 1) = true := by
  decide +kernel

private theorem i6LPForms8 :
    (List.range' 8 8).all (setESixFormsOk i6LPPoly i6LPDeg i6LPTrees 1) = true := by
  decide +kernel

private theorem i6LPForms16 :
    (List.range' 16 8).all (setESixFormsOk i6LPPoly i6LPDeg i6LPTrees 1) = true := by
  decide +kernel

private theorem i6LPForms24 :
    (List.range' 24 8).all (setESixFormsOk i6LPPoly i6LPDeg i6LPTrees 1) = true := by
  decide +kernel

private theorem i6LPForms32 :
    (List.range' 32 8).all (setESixFormsOk i6LPPoly i6LPDeg i6LPTrees 1) = true := by
  decide +kernel

private theorem i6LPForms40 :
    (List.range' 40 8).all (setESixFormsOk i6LPPoly i6LPDeg i6LPTrees 1) = true := by
  decide +kernel

private theorem i6LPForms48 :
    (List.range' 48 8).all (setESixFormsOk i6LPPoly i6LPDeg i6LPTrees 1) = true := by
  decide +kernel

private theorem i6LPForms56 :
    (List.range' 56 8).all (setESixFormsOk i6LPPoly i6LPDeg i6LPTrees 1) = true := by
  decide +kernel

/-- The exponent checks on all boxes. -/
theorem i6LPForms_ok (b : ℕ) (hb : b < 64) :
    setESixFormsOk i6LPPoly i6LPDeg i6LPTrees 1 b = true := by
  have h (a : ℕ) (hc : (List.range' a 8).all
      (setESixFormsOk i6LPPoly i6LPDeg i6LPTrees 1) = true) (ha : a ≤ b)
      (hb' : b < a + 8) :
      setESixFormsOk i6LPPoly i6LPDeg i6LPTrees 1 b = true :=
    List.all_eq_true.mp hc b (List.mem_range'_1.2 ⟨ha, hb'⟩)
  by_cases h8 : b < 8
  · exact h 0 i6LPForms0 (by omega) (by omega)
  by_cases h16 : b < 16
  · exact h 8 i6LPForms8 (by omega) (by omega)
  by_cases h24 : b < 24
  · exact h 16 i6LPForms16 (by omega) (by omega)
  by_cases h32 : b < 32
  · exact h 24 i6LPForms24 (by omega) (by omega)
  by_cases h40 : b < 40
  · exact h 32 i6LPForms32 (by omega) (by omega)
  by_cases h48 : b < 48
  · exact h 40 i6LPForms40 (by omega) (by omega)
  by_cases h56 : b < 56
  · exact h 48 i6LPForms48 (by omega) (by omega)
  exact h 56 i6LPForms56 (by omega) (by omega)

/-- The certified six-line data of I₆; the companion integral squares `D₃`. -/
def i6SixLine : SetESixLine where
  G := i6LPPoly
  D := i6LPDeg
  trees := i6LPTrees
  dot := 1
  w := i6LPWeight
  h := 2
  one_le_h := by decide
  deg_ok := by decide +kernel
  coef_ne := by decide +kernel
  ne_nil := by decide +kernel
  w_le := by decide +kernel
  box_ok := i6LPBoxes_ok
  forms_ok := i6LPForms_ok

end QED.ThreeLoopE
