/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FarLimit
public import QED.FourLoop.SetThree.Num.StartB58
public import QED.FourLoop.SetThree.Num.System.Data

/-!
# The closed system of group III: the start conditions

Three of the functions of the closed system are rational multiples of one master each: the function
`1` is `1 / 616` times the constant, the function `3` is `s / 616` and the function `6` is
`b₅₈ / 2464`. The limits of these masters for `d → 4` give the proposition `StartLimit`
(`startLimit`) with the values `startValue`.

The combination `F₇ + 54 F₄ - 48 F₅` of the functions is the row `farRow`: the masters `b₁` and `b₂`
cancel, and the coefficients of the other masters agree. This gives the proposition `FarLimit`
(`farLimit`).
-/

@[expose] public section

open Filter Topology
open QED.Polylog (zeta3)
open QED.Quadrature.ListPoly (ev_nil ev_cons)
open QED.FourLoop.QuenchedLoop.Num.Red (pv pv_nil pv_cons mon mon_nil)

namespace QED.FourLoop.SetThree.Num.System

/-! ### The coefficients -/

/-- The common denominator of the coefficients. -/
theorem den_c (d T : ℝ) : data.den data.qk data.qe d T =
    555489469309249736110080 * T ^ 3 * (T - 1) ^ 2 * (T - 2) ^ 3 * (T - 4) ^ 4 := by
  simp only [SysData.den, data, Final.fac, mon, pv_cons, pv_nil, ev_cons, ev_nil]
  push_cast
  ring

theorem cF_of {d T c : ℝ} (hd : d - 4 ≠ 0) (h0 : T ≠ 0) (h1 : T - 1 ≠ 0) (h2 : T - 2 ≠ 0)
    (h4 : T - 4 ≠ 0) {i a : ℕ} (h : pv ((data.U.getD i []).getD a []) (d - 4) T =
      (d - 4) ^ 2 * (555489469309249736110080 * T ^ 3 * (T - 1) ^ 2 * (T - 2) ^ 3 * (T - 4) ^ 4) *
        c) : data.cF d T i a = c := by
  rw [SysData.cF, den_c, h, show data.τ = 2 from rfl, mul_div_cancel_left₀]
  positivity

theorem cF_zero {d T : ℝ} {i a : ℕ} (h : (data.U.getD i []).getD a [] = []) :
    data.cF d T i a = 0 := by rw [SysData.cF, h, pv_nil, zero_div]

/-- A sum with few terms that are not zero. -/
theorem sum_support {n : ℕ} {c x : ℕ → ℝ} (l : List ℕ) (hl : l.Nodup) (hn : ∀ a ∈ l, a < n)
    (h : ∀ a < n, a ∉ l → c a = 0) :
    ∑ a ∈ Finset.range n, c a * x a = (l.map fun a => c a * x a).sum := by
  rw [← List.sum_toFinset _ hl]
  refine (Finset.sum_subset (fun a ha => Finset.mem_range.2 (hn a (List.mem_toFinset.1 ha)))
    fun a ha h' => ?_).symm
  rw [h a (Finset.mem_range.1 ha) (fun h2 => h' (List.mem_toFinset.2 h2)), zero_mul]

private theorem col_1_0 :
    (data.U.getD 1 []).getD 0 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0], [0, 0, 0, -1846822131729453668106240, 8310699592782541506478080,
      -15928840886166537887416320, 17083104718497446429982720, -11318999705794971895541760,
      4815444425505509076019200, -1318385720990459600962560, 224540386133122052421120,
      -21642446856204535173120, 901768619008522298880]] := by
  decide +kernel

private theorem col_3_5 :
    (data.U.getD 3 []).getD 5 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0], [0, 0, 0, -1846822131729453668106240, 8310699592782541506478080,
      -15928840886166537887416320, 17083104718497446429982720, -11318999705794971895541760,
      4815444425505509076019200, -1318385720990459600962560, 224540386133122052421120,
      -21642446856204535173120, 901768619008522298880]] := by
  decide +kernel

private theorem col_6_61 :
    (data.U.getD 6 []).getD 61 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -461705532932363417026560, 2077674898195635376619520,
      -3982210221541634471854080, 4270776179624361607495680, -2829749926448742973885440,
      1203861106376377269004800, -329596430247614900240640, 56135096533280513105280,
      -5410611714051133793280, 225442154752130574720]] := by
  decide +kernel

private theorem col_4_12 :
    (data.U.getD 4 []).getD 12 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -5700068307806955765760, 25650307385131300945920,
      -49163089154834993479680, 52725631847214340833280, -34935184277144974986240,
      14862482794770089740800, -4069091731452035805440, 693025883126919914880,
      -66797675482112762880, 2783236478421365120]] := by
  decide +kernel

private theorem col_5_13 :
    (data.U.getD 5 []).getD 13 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -4275051230855216824320, 19237730538848475709440,
      -36872316866126245109760, 39544223885410755624960, -26201388207858731239680,
      11146862096077567305600, -3051818798589026854080, 519769412345189936160,
      -50098256611584572160, 2087427358816023840]] := by
  decide +kernel

private theorem col_7_1 :
    (data.U.getD 7 []).getD 1 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0], [0, 0, 4924859017945209781616640, -20315043449023990349168640,
      34166209436994892859965440, -29626105029826652592537600, 13100894496955811958128640,
      -1522185428886385640509440, -1299749169530950140119040, 719611357968800794506240,
      -166827194516576625292800, 19237730538848475709440, -901768619008522298880]] := by
  decide +kernel

private theorem col_7_2 :
    (data.U.getD 7 []).getD 2 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0], [0, 0, 2462429508972604890808320, -11696540167619873231339520,
      24008687712482897685381120, -28087086586718774535782400, 20786367847225778004049920,
      -10193592469272336066539520, 3362995769822449159956480, -738849088507649270215680,
      103703391185980064371200, -8416507110746208122880, 300589539669507432960]] := by
  decide +kernel

private theorem col_7_3 :
    (data.U.getD 7 []).getD 3 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0], [0, 0, -538656455087757319864320, 2423954047894907939389440,
      -4645911925131906883829760, 4982572209561755208744960, -3301374914190200136199680,
      1404504624105773480505600, -384529168622217383614080, 65490945955493931956160,
      -6312380333059656092160, 263015847210819003840]] := by
  decide +kernel

private theorem col_7_9 :
    (data.U.getD 7 []).getD 9 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -923411065864726834053120, 4386202562857452461752320,
      -9003257892181086632017920, 10532657470019540450918400, -7794887942709666751518720,
      3822597175977126024952320, -1261123413683418434983680, 277068408190368476330880,
      -38888771694742524139200, 3156190166529828046080, -112721077376065287360]] := by
  decide +kernel

private theorem col_7_10 :
    (data.U.getD 7 []).getD 10 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0], [0, 0, -538656455087757319864320, 3154987808371150016348160,
      -7935563847274996230144000, 11287738393669343122513920, -10063437198595439348067840,
      5884942007649616522490880, -2290642587051481392871680, 587351960514217524003840,
      -95192949844087135175520, 8829817727791780843200, -356950078357540076640]] := by
  decide +kernel

private theorem col_7_11 :
    (data.U.getD 7 []).getD 11 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -76950922155393902837760, 346279149699272562769920,
      -663701703590272411975680, 711796029937393601249280, -471624987741457162314240,
      200643517729396211500800, -54932738374602483373440, 9355849422213418850880,
      -901768619008522298880, 37573692458688429120]] := by
  decide +kernel

private theorem col_7_12 :
    (data.U.getD 7 []).getD 12 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 307803688621575611351040, -1385116598797090251079680,
      2654806814361089647902720, -2847184119749574404997120, 1886499950965828649256960,
      -802574070917584846003200, 219730953498409933493760, -37423397688853675403520,
      3607074476034089195520, -150294769834753716480]] := by
  decide +kernel

private theorem col_7_13 :
    (data.U.getD 7 []).getD 13 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -205202459081050407567360, 923411065864726834053120,
      -1769871209574059765268480, 1898122746499716269998080, -1257666633977219099504640,
      535049380611723230668800, -146487302332273288995840, 24948931792569116935680,
      -2404716317356059463680, 100196513223169144320]] := by
  decide +kernel

private theorem col_7_22 :
    (data.U.getD 7 []).getD 22 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 38475461077696951418880, -173139574849636281384960,
      331850851795136205987840, -355898014968696800624640, 235812493870728581157120,
      -100321758864698105750400, 27466369187301241686720, -4677924711106709425440,
      450884309504261149440, -18786846229344214560]] := by
  decide +kernel

private theorem col_7_24 :
    (data.U.getD 7 []).getD 24 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -153901844310787805675520, 692558299398545125539840,
      -1327403407180544823951360, 1423592059874787202498560, -943249975482914324628480,
      401287035458792423001600, -109865476749204966746880, 18711698844426837701760,
      -1803537238017044597760, 75147384917376858240]] := by
  decide +kernel

private theorem col_7_25 :
    (data.U.getD 7 []).getD 25 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 76950922155393902837760, -346279149699272562769920,
      663701703590272411975680, -711796029937393601249280, 471624987741457162314240,
      -200643517729396211500800, 54932738374602483373440, -9355849422213418850880,
      901768619008522298880, -37573692458688429120]] := by
  decide +kernel

private theorem col_7_28 :
    (data.U.getD 7 []).getD 28 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0], [0, 0, 76950922155393902837760, -38475461077696951418880,
      -721414895206817839104000, 1943010784423696046653440, -2375559132008117242682880,
      1685856433236432437756160, -747641332542982362629760, 210375104076196514642880,
      -36521629069845153104640, 3569500783575400766400, -150294769834753716480]] := by
  decide +kernel

private theorem col_7_29 :
    (data.U.getD 7 []).getD 29 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0], [0, 0, -76950922155393902837760, 423230071854666465607680,
      -1009980853289544974745600, 1375497733527666013224960, -1183421017678850763563520,
      672268505470853373815040, -255576256103998694874240, 64288587796815902224320,
      -10257618041221941149760, 939342311467210728000, -37573692458688429120]] := by
  decide +kernel

private theorem col_7_30 :
    (data.U.getD 7 []).getD 30 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -38475461077696951418880, 211615035927333232803840,
      -504990426644772487372800, 687748866763833006612480, -591710508839425381781760,
      336134252735426686907520, -127788128051999347437120, 32144293898407951112160,
      -5128809020610970574880, 469671155733605364000, -18786846229344214560]] := by
  decide +kernel

private theorem col_7_31 :
    (data.U.getD 7 []).getD 31 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1231214754486302445404160, 5540466395188361004318720,
      -10619227257444358591610880, 11388736478998297619988480, -7545999803863314597027840,
      3210296283670339384012800, -878923813993639733975040, 149693590755414701614080,
      -14428297904136356782080, 601179079339014865920]] := by
  decide +kernel

private theorem col_7_45 :
    (data.U.getD 7 []).getD 45 [] = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 153901844310787805675520, -692558299398545125539840,
      1327403407180544823951360, -1423592059874787202498560, 943249975482914324628480,
      -401287035458792423001600, 109865476749204966746880, -18711698844426837701760,
      1803537238017044597760, -75147384917376858240]] := by
  decide +kernel

private theorem supp_1 : ∀ a < 91, a ∉ [0] → (data.U.getD 1 []).getD a [] = [] := by
  decide +kernel

private theorem supp_3 : ∀ a < 91, a ∉ [5] → (data.U.getD 3 []).getD a [] = [] := by
  decide +kernel

private theorem supp_4 : ∀ a < 91, a ∉ [12] → (data.U.getD 4 []).getD a [] = [] := by
  decide +kernel

private theorem supp_5 : ∀ a < 91, a ∉ [13] → (data.U.getD 5 []).getD a [] = [] := by
  decide +kernel

private theorem supp_6 : ∀ a < 91, a ∉ [61] → (data.U.getD 6 []).getD a [] = [] := by
  decide +kernel

private theorem supp_7 : ∀ a < 91, a ∉ [1, 2, 3, 9, 10, 11, 12, 13, 22, 24, 25, 28, 29, 30, 31,
  45] → (data.U.getD 7 []).getD a [] = [] := by
  decide +kernel

/-- The function `1` is a multiple of the constant. -/
theorem row_1 {d T : ℝ} (hd : d - 4 ≠ 0) (h0 : T ≠ 0) (h1 : T - 1 ≠ 0) (h2 : T - 2 ≠ 0) (h4 : T -
    4 ≠ 0) (x : ℕ → ℝ) : ∑ a ∈ Finset.range 91, data.cF d T 1 a * x a = (1 / 616) * x 0 := by
  have k0 : data.cF d T 1 0 = 1 / 616 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_1_0]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  rw [sum_support [0] (by decide) (by decide) fun a ha h => by rw [cF_zero (supp_1 a ha h)]]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, k0]
  ring

/-- The function `3` is a multiple of `s`. -/
theorem row_3 {d T : ℝ} (hd : d - 4 ≠ 0) (h0 : T ≠ 0) (h1 : T - 1 ≠ 0) (h2 : T - 2 ≠ 0) (h4 : T -
    4 ≠ 0) (x : ℕ → ℝ) : ∑ a ∈ Finset.range 91, data.cF d T 3 a * x a = (1 / 616) * x 5 := by
  have k5 : data.cF d T 3 5 = 1 / 616 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_3_5]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  rw [sum_support [5] (by decide) (by decide) fun a ha h => by rw [cF_zero (supp_3 a ha h)]]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, k5]
  ring

/-- The function `6` is a multiple of `b₅₈`. -/
theorem row_6 {d T : ℝ} (hd : d - 4 ≠ 0) (h0 : T ≠ 0) (h1 : T - 1 ≠ 0) (h2 : T - 2 ≠ 0) (h4 : T -
    4 ≠ 0) (x : ℕ → ℝ) : ∑ a ∈ Finset.range 91, data.cF d T 6 a * x a = (1 / 2464) * x 61 := by
  have k61 : data.cF d T 6 61 = 1 / 2464 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_6_61]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  rw [sum_support [61] (by decide) (by decide) fun a ha h => by rw [cF_zero (supp_6 a ha h)]]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, k61]
  ring

/-- The function `4` is a multiple of `b₁`. -/
theorem row_4 {d T : ℝ} (hd : d - 4 ≠ 0) (h0 : T ≠ 0) (h1 : T - 1 ≠ 0) (h2 : T - 2 ≠ 0) (h4 : T -
    4 ≠ 0) (x : ℕ → ℝ) : ∑ a ∈ Finset.range 91, data.cF d T 4 a * x a = (1 / 199584) * x 12 := by
  have k12 : data.cF d T 4 12 = 1 / 199584 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_4_12]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  rw [sum_support [12] (by decide) (by decide) fun a ha h => by rw [cF_zero (supp_4 a ha h)]]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, k12]
  ring

/-- The function `5` is a multiple of `b₂`. -/
theorem row_5 {d T : ℝ} (hd : d - 4 ≠ 0) (h0 : T ≠ 0) (h1 : T - 1 ≠ 0) (h2 : T - 2 ≠ 0) (h4 : T -
    4 ≠ 0) (x : ℕ → ℝ) : ∑ a ∈ Finset.range 91, data.cF d T 5 a * x a = (1 / 266112) * x 13 := by
  have k13 : data.cF d T 5 13 = 1 / 266112 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_5_13]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  rw [sum_support [13] (by decide) (by decide) fun a ha h => by rw [cF_zero (supp_5 a ha h)]]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, k13]
  ring

/-- The function `7`. -/
theorem row_7 {d T : ℝ} (hd : d - 4 ≠ 0) (h0 : T ≠ 0) (h1 : T - 1 ≠ 0) (h2 : T - 2 ≠ 0) (h4 : T -
    4 ≠ 0) (x : ℕ → ℝ) : ∑ a ∈ Finset.range 91, data.cF d T 7 a * x a = (-(3 * T + 8) / (1848 *
    T)) * x 1 + ((T - 4) / (1848 * T)) * x 2 + (1 / (2112 * T)) * x 3 + (-(T - 4) / 4928) * x 9 +
    (-(19 * T - 14) / (29568 * T)) * x 10 + (1 / 14784) * x 11 + (-1 / 3696) * x 12 + (1 / 5544) *
    x 13 + (-1 / 29568) * x 22 + (1 / 7392) * x 24 + (-1 / 14784) * x 25 + (-(4 * T + 1) / (14784
    * T)) * x 28 + (-(T - 1) / (14784 * T)) * x 29 + (-(T - 1) / 29568) * x 30 + (1 / 924) * x 31
    + (-1 / 7392) * x 45 := by
  have k1 : data.cF d T 7 1 = -(3 * T + 8) / (1848 * T) := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_1]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k2 : data.cF d T 7 2 = (T - 4) / (1848 * T) := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_2]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k3 : data.cF d T 7 3 = 1 / (2112 * T) := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_3]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k9 : data.cF d T 7 9 = -(T - 4) / 4928 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_9]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k10 : data.cF d T 7 10 = -(19 * T - 14) / (29568 * T) := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_10]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k11 : data.cF d T 7 11 = 1 / 14784 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_11]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k12 : data.cF d T 7 12 = -1 / 3696 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_12]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k13 : data.cF d T 7 13 = 1 / 5544 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_13]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k22 : data.cF d T 7 22 = -1 / 29568 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_22]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k24 : data.cF d T 7 24 = 1 / 7392 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_24]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k25 : data.cF d T 7 25 = -1 / 14784 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_25]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k28 : data.cF d T 7 28 = -(4 * T + 1) / (14784 * T) := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_28]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k29 : data.cF d T 7 29 = -(T - 1) / (14784 * T) := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_29]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k30 : data.cF d T 7 30 = -(T - 1) / 29568 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_30]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k31 : data.cF d T 7 31 = 1 / 924 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_31]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  have k45 : data.cF d T 7 45 = -1 / 7392 := by
    refine cF_of hd h0 h1 h2 h4 ?_
    rw [col_7_45]
    simp only [pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  rw [sum_support [1, 2, 3, 9, 10, 11, 12, 13, 22, 24, 25, 28, 29, 30, 31, 45] (by decide) (by
    decide) fun a ha h => by rw [cF_zero (supp_7 a ha h)]]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, k1, k2, k3, k9, k10, k11,
    k12, k13, k22, k24, k25, k28, k29, k30, k31, k45]
  ring

/-! ### The start values -/

/-- The value of the master `a`. -/
noncomputable def mastVal (d T : ℝ) (a : ℕ) : ℝ := Comb.val (keyList.getD a []) prob d T

/-- The limits of the three start rows. -/
noncomputable def startValue (_ : ℝ) : Fin data.reduction.J → ℝ :=
  ![vertexNorm 4 * (1 / 616),
    vertexNorm 4 * ((3 / 8 * zeta3 - Real.pi ^ 2 * Real.log 2 / 4) / 616),
    vertexNorm 4 * ((Real.pi ^ 2 * Real.log 2 / 8 + zeta3 / 16) / 2464)]

theorem den_one (d T : ℝ) : data.den 1 [] d T = 1 := by
  rw [SysData.den, mon_nil, Nat.cast_one, one_mul]

/-- The combination that belongs to a start row is one of the functions. -/
theorem q_sum (B : Finset ℝ) {j : Fin 3} {i : ℕ} (hq : data.qm.getD j [] = data.U.getD i [])
    (hk : data.lk.getD j 0 = 1) (he : data.le.getD j [] = []) (d T : ℝ) :
    ∑ a, { data with bad := B }.reduction.q d T j a *
        { data with bad := B }.reduction.mast prob d T a =
      ∑ a ∈ Finset.range 91, data.cF d T i a * mastVal d T a := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  change pv ((data.qm.getD j []).getD a []) (d - 4) T / ((d - 4) ^ data.τ *
    (data.den (data.lk.getD j 0) (data.le.getD j []) d T * data.den data.qk data.qe d T)) *
      mastVal d T a = _
  rw [hq, hk, he, den_one, one_mul, SysData.cF]

theorem near_start {T₀ : ℝ} (h0 : 0 < T₀) (h : T₀ ∉ ({1, 2, 4} : Finset ℝ)) :
    ∀ᶠ p : ℝ × ℝ in toFour ×ˢ 𝓝 T₀, p.1 - 4 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 - 1 ≠ 0 ∧ p.2 - 2 ≠ 0 ∧
      p.2 - 4 ≠ 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  have h1 : ∀ᶠ d in toFour, d - 4 ≠ 0 := toFour_dims.mono fun d hd => sub_ne_zero.2 hd.1.ne'
  refine h1.prod_mk ((eventually_ne_nhds h0.ne').and ((eventually_ne_nhds h.1).and
    ((eventually_ne_nhds h.2.1).and (eventually_ne_nhds h.2.2)))) |>.mono ?_
  rintro ⟨d, T⟩ ⟨h2, h3, h4, h5, h6⟩
  exact ⟨h2, h3, sub_ne_zero.2 h4, sub_ne_zero.2 h5, sub_ne_zero.2 h6⟩

/-- **The start conditions**, for any set `bad` that contains the zeros of the denominators. -/
theorem startLimit {B : Finset ℝ} (hB : {1, 2, 4} ⊆ B) :
    { data with bad := B }.reduction.StartLimit prob startValue := by
  intro j T₀ h0 h
  have hn := near_start h0 fun h' => h (hB h')
  have h1 := tendsto_unit h0
  have h3 := tendsto_special_four h0
  have h6 := tendsto_b58 h0
  change Fin 3 at j
  fin_cases j
  · refine ((vertexNorm_tendsto T₀).mul (h1.mul_const (1 / 616))).congr' ?_ |>.trans_eq ?_
    · filter_upwards [hn] with p ⟨a, b, c, e, f⟩
      refine Eq.trans ?_ (congrArg (vertexNorm p.1 * ·)
        ((q_sum B (j := 0) (i := 1) rfl rfl rfl p.1 p.2).trans (row_1 a b c e f _)).symm)
      change _ = vertexNorm p.1 * (1 / 616 * Comb.val _ prob p.1 p.2)
      rw [mul_comm (1 / 616 : ℝ)]
      rfl
    · change _ = 𝓝 (vertexNorm 4 * (1 / 616))
      rw [one_mul]
  · refine ((vertexNorm_tendsto T₀).mul (h3.div_const 616)).congr' ?_
    filter_upwards [hn] with p ⟨a, b, c, e, f⟩
    refine Eq.trans ?_ (congrArg (vertexNorm p.1 * ·)
        ((q_sum B (j := 1) (i := 3) rfl rfl rfl p.1 p.2).trans (row_3 a b c e f _)).symm)
    change _ = vertexNorm p.1 * (1 / 616 * (special 4).val prob p.1 p.2)
    ring
  · refine ((vertexNorm_tendsto T₀).mul (h6.div_const 2464)).congr' ?_
    filter_upwards [hn] with p ⟨a, b, c, e, f⟩
    refine Eq.trans ?_ (congrArg (vertexNorm p.1 * ·)
        ((q_sum B (j := 2) (i := 6) rfl rfl rfl p.1 p.2).trans (row_6 a b c e f _)).symm)
    change _ = vertexNorm p.1 * (1 / 2464 * Comb.val (keyList.getD 61 []) prob p.1 p.2)
    rw [show keyList.getD 61 [] = [(fun _ _ => 1, 440093013878)] from rfl]
    simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-! ### The row at infinity -/

/-- The combination of the coefficients. -/
theorem far_sum (B : Finset ℝ) {d T : ℝ} (hd : d - 4 ≠ 0) (h0 : T ≠ 0) (h1 : T - 1 ≠ 0)
    (h2 : T - 2 ≠ 0) (h4 : T - 4 ≠ 0) :
    ∑ a, (∑ i, { data with bad := B }.reduction.far i *
      { data with bad := B }.reduction.C d T i a) *
      { data with bad := B }.reduction.mast prob d T a = farVal d T := by
  have h : ∑ a, (∑ i, { data with bad := B }.reduction.far i *
      { data with bad := B }.reduction.C d T i a) *
        { data with bad := B }.reduction.mast prob d T a =
      ∑ i ∈ Finset.range 50, (data.fm.getD i 0 : ℝ) *
        ∑ a ∈ Finset.range 91, data.cF d T i a * mastVal d T a := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (data.fm.getD i 0 : ℝ) * data.cF d T i a * mastVal d T a = _
    ring
  rw [h, sum_support (c := fun i => (data.fm.getD i 0 : ℝ)) [4, 5, 7] (by decide) (by decide)
    (by
      intro a ha h
      have h2 : ∀ a < 50, a ∉ [4, 5, 7] → data.fm.getD a 0 = 0 := by decide +kernel
      rw [h2 a ha h, Rat.cast_zero])]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [row_4 hd h0 h1 h2 h4, row_5 hd h0 h1 h2 h4, row_7 hd h0 h1 h2 h4,
    show data.fm.getD 4 0 = 54 from rfl, show data.fm.getD 5 0 = -48 from rfl,
    show data.fm.getD 7 0 = 1 from rfl]
  simp only [farVal, farRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show mastVal d T 1 = farL.val prob d T from rfl,
    show mastVal d T 3 = farW.val prob d T from rfl]
  change _ = _ * mastVal d T 22 + (_ * mastVal d T 30 + (_ * mastVal d T 28 + (_ *
    mastVal d T 29 + (_ * mastVal d T 10 + (_ * mastVal d T 9 + (_ + (_ + (_ * mastVal d T 31 +
      (_ * mastVal d T 24 + (_ * mastVal d T 2 + (_ * mastVal d T 45 + (_ * mastVal d T 25 +
        (_ * mastVal d T 11 + 0)))))))))))))
  push_cast
  field_simp
  ring

/-- **The row at infinity.** -/
theorem farLimit (B : Finset ℝ) : { data with bad := B }.reduction.FarLimit prob := by
  refine farLimit_of_row special_poles
    (List.mem_map.2 ⟨special 1, List.mem_ofFn.2 ⟨1, rfl⟩, rfl⟩) ?_
  filter_upwards [eventually_gt_atTop 4] with T hT
  filter_upwards [toFour_dims] with d hd
  exact far_sum B (sub_ne_zero.2 hd.1.ne') (by linarith) (by linarith) (by linarith)
    (by linarith)

end QED.FourLoop.SetThree.Num.System

end
