/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8I3Sector
public import QED.DimReg.ThreeLoopVal8D8SectorVectors

/-!
# Sector decomposition for the I₂ face

The two initial triangle coordinates come first, followed by the
on-shell line, the two photons, and the last triangle coordinate.
The packed split trees have
the encoding of `QED/DimReg/ThreeLoopVal8I3Sector.lean`.
-/

@[expose] public section

open QED.DimReg.Sector QED.DimReg.LineCont

namespace QED.DimReg.ThreeLoop

/-- The active Schwinger parameters of I₂. -/
def d8I2Coordinates : List ℕ := [6, 7, 3, 1, 2, 5]

/-- The active I₂ polynomial. -/
def d8I2Poly : NPoly :=
  (lpPolyLit.filter fun t => t.1.getD 0 0 == 0 && t.1.getD 4 0 == 0 && t.1.getD 8 0 == 0).map
    fun t => (d8I2Coordinates.map fun i => t.1.getD i 0, t.2)

/-- The coordinate degrees of the active polynomial. -/
def d8I2Deg : List ℕ := [2, 2, 2, 1, 1, 2]

/-- An interior point of the Newton polytope, after dividing by 2. -/
def d8I2Weight : Fin 6 → ℕ := ![1, 1, 1, 1, 1, 2]

def d8I2TreeData : List (List ℕ) :=
  [
  [875670777874276380050999883375212233053524105744675521,
  253135378332707568066846498000545650600779425529348311,
  875635700392400405127976817604314672313602271236659464,
  865446149847025380416726411439487804473406326947594385,
  37627598739831503208779299873090637698078077505128726,
  51728806211266992472672619824806895527887308527311109,
  708091905046720545963195253489431403508774918415335972,
  61572294070616271846874872622397596216534078036388132,
  109462779725528226034807636759722378294997331817306371,
  873090991167917556269354606683447594522653354944960770,
  229188445792180677629887472745408814626248721534092260,
  250516394660891242999095741393059003805306404206614786,
  420749739012092018014651415339412840767112205504182564,
  564277430579355719528625281872355910482622949991401764,
  276896517780537277416021742138707680014740455033030500,
  875629862837834106736873112435037936882898154610796836,
  199113247330027006004129935104400784638089],
  [873090415409719905043791684865456336148581217529042313,
  2897100097747288503974373769764],
  [868600151265290558690793630611114977507440045777605571,
  2897100078857606374150033785124], [707304583068169610038727681],
  [865981038974306738264898342538148316150024209554825925,
  2896964674443316947144170422500], [707271526374718400602661442],
  [864113249939433929431168453132635305064856007413686472, 36], [42156102818375811201],
  [873089774464000564173084702937259471927987713822229185,
  2897119412226203409968252993700], [2512850667344], [2512850667344],
  [868602983236922895154676845618694450880488559049245249, 36], [2512649339585], [149762],
  [149768], [3339950565062461055642794351846486637802171671105],
  [865606793220563334425751475129508343635383573969432907,
  2896945326907818610930137317540], [707276248759215676273554376], [2512615785410],
  [149761], [2512649339585], [149762], [149768],
  [3339950565062888261359869044416134148526430552705], [2512649339585], [36], [36],
  [2512615785025], [868227001704677303678450600648821057531523442027881153,
  2897080787990505885148301378532], [199085875810036346865771958184479296676802],
  [199085875810511715840857652296431617270728],
  [396806832122170860288740782963327457408771904051413569,
  862908983282946344226744523872165511344411353641271434,
  61573451268233553398348311825655457222579038397810960,
  197384800015551890109950559750051312904718651743044580, 707295106185044060028422409],
  [870470754921817519962929600866323433663430537187992514,
  2896964664998800153362360057956], [707271526374718400602661445],
  [707238469681267191166595211], [42156947449465160001], [707271526374718400602661457],
  [253134106119937746901206563215837161622385592299459650,
  2896984172030846568868501330212], [42158636711643857608],
  [866194388330359556725967565871394521493524340790006850,
  2897479398182966551515041700132], [707243192065764466837488129], [149765], [149771],
  [3340017483631776428432259342805422646909083865665], [149777], [42158636299323851842],
  [3340151320769950221478995191321972140334719792072],
  [195891288054955175282019665974334392947394332689993809,
  875635691820203598513640517063571661052933809183803684,
  870845941963182531631213104882643797944114086283409667,
  372668719784879248406180353156890483796348858256085156,
  11865967306520195136308832736413988], [2512615785410], [149765],
  [863364941075049617440069863504189130684067062507906891, 36],
  [3340564178560482639273063739224765377660107102027], [149777], [42158636299323851842],
  [3340151304436785083317140330483122343789231900491],
  [396619808751265361935768133709631180209851832127787714,
  205244893550519442845808082481478189280269117330442084,
  109463327084115572234746923872953948866735513101549889,
  875598836629543749764526171047751045860832615091738888,
  11866601228534522420311120920330788], [36], [707243192174132346829788549],
  [2512733226827], [85518705512245289211480165269658279469846515141169729,
  864072338593341402975425499105252289150630759864615645,
  870845575889831710715384170038672546524372761847154955,
  13682959639574473148383607892361708150028578025681572],
  [199087211782884065061543049453002755736977],
  [875635708815462142635924320168306208290873723631244677,
  873090899380316389656489165457068467647142124477020419,
  3340106675723534829750211910209685963002882441508],
  [540478300333304283416225638983823510269755807359629131,
  875598836629545305696640248682674803165454888957184264,
  205244919642246960318121144763093077822828014842483748,
  413266677927559014146358665826171737138432907265774628, 707392881999171916750014308],
  [564422941038968416309587861069946850596816253176320517,
  870847850190796364331407513101266835326116010092808036,
  875670815118960013570317513484817147774683069135079709,
  873091539231032593484949956507512839896934689468878923,
  875670797037547367099772545842478803908930360751227108,
  219380582055177476791236883351717562128705215202890390,
  277080618036777184205036245914765806598736548091674839,
  868227021663844295941318182242293851313023810448400641,
  554537983668146767619385954547253245011412368499033124,
  28274627482854156915052863641641796722148057348051203,
  875588941516414583160065566800465554128910991861366915,
  527181961547678741059695470776317092386068064044644623,
  104182739682859947385528023904778705055524766904894026,
  372666345127422413305594109824591695530505960531491075,
  863176593664260397499239791867176766223506972368529700,
  372665776925344501393865613164420516955511113186167063,
  540476419107354294415890521805611454908810424156490020,
  862783246443391728339646824047404851326681988101718212,
  868599841530240070842129749503373122914202072099211537,
  875670787039879926414952845975968743125960466761140068,
  420550116268523919364719251110793608680889627920369924,
  875600614238671738734947856966503402558426802098845988,
  85517536440166473951557395544860653438966778974771479,
  48611668697750248486133028150953788388]
  ]

/-- The box indexed by its six inversion flags. -/
def d8I2TreeAt (b : ℕ) : SplitTree 6 :=
  i3DecodeTree (d8I2TreeData.getD b [])

/-- Box substitution computed on exponent lists. -/
def d8I2BoxPoly (fl : List Bool) : NPoly :=
  d8I2Poly.map fun t =>
    ((List.finRange 6).map fun i =>
      if fl.getD i false then d8I2Deg.getD i 0 - t.1.getD i 0 else t.1.getD i 0, t.2)

theorem d8I2BoxPoly_eq (fl : List Bool) :
    d8I2BoxPoly fl = boxPolyF (flagSet (N := 6) fl) d8I2Deg d8I2Poly := by
  simp only [d8I2BoxPoly, boxPolyF, boxExpF, mem_flagSet]
  rfl

theorem d8I2Bits_flags (T : Finset (Fin 6)) :
    bitsOf 6 (flagIdx (flagsOf T)) = flagsOf T := by
  have hh : (flagsOf T).length = 6 := by simp [flagsOf]
  simpa only [hh] using bitsOf_flagIdx (flagsOf T)

theorem d8I2FlagIdx_lt (T : Finset (Fin 6)) : flagIdx (flagsOf T) < 64 := by
  simpa [flagsOf] using flagIdx_lt (flagsOf T)

/-- The constant term of the affine leaf exponent on the physical dimension line. -/
def d8I2Base (f : AffForm) : ℤ :=
  f.1 + ((List.finRange 6).map fun i => f.2.1.getD i.val 0).sum + 2 * f.2.2

private def d8I2CoefA (fl : List Bool) (i : Fin 6) : ℕ :=
  if fl.getD i false then 2 * d8I2Deg.getD i 0 - 1 else 1

private def d8I2Vec (fl : List Bool) : List (List ℕ) :=
  [(List.finRange 6).map (coefS3 d8I2Deg fl d8I2Weight 2),
    (List.finRange 6).map (coefC3 d8I2Deg fl), (List.finRange 6).map (d8I2CoefA fl)]

private def d8I2CheckVector (V : List (List ℕ)) (m : List ℕ) : Bool :=
  (List.finRange 6).all fun k =>
    let W := ((V.getD 0 []).getD k 0 : ℤ)
    let C := ((V.getD 1 []).getD k 0 : ℤ) - m.getD k 0
    let A := ((V.getD 2 []).getD k 0 : ℤ) - 2 * m.getD k 0
    decide (1 ≤ W - 2 * m.getD k 0 ∧ 0 ≤ A ∧ (A = 0 → C < 0) ∧ |C| ≤ 4)

private def d8I2CheckBox (b : ℕ) : Bool :=
  let fl := bitsOf 6 b
  d8CheckLeafVectors (N := 6) d8I2CheckVector (d8I2TreeAt b)
    (prune ((d8I2BoxPoly fl).map Prod.fst)) (d8I2Vec fl)

private theorem d8I2Checks0 : (List.range' 0 8).all d8I2CheckBox = true := by
  decide +kernel

private theorem d8I2Checks8 : (List.range' 8 8).all d8I2CheckBox = true := by
  decide +kernel

private theorem d8I2Checks16 : (List.range' 16 8).all d8I2CheckBox = true := by
  decide +kernel

private theorem d8I2Checks24 : (List.range' 24 8).all d8I2CheckBox = true := by
  decide +kernel

private theorem d8I2Checks32 : (List.range' 32 8).all d8I2CheckBox = true := by
  decide +kernel

private theorem d8I2Checks40 : (List.range' 40 8).all d8I2CheckBox = true := by
  decide +kernel

private theorem d8I2Checks48 : (List.range' 48 8).all d8I2CheckBox = true := by
  decide +kernel

private theorem d8I2Checks56 : (List.range' 56 7).all d8I2CheckBox = true := by
  decide +kernel

private theorem d8I2Checks63 : (List.range' 63 1).all d8I2CheckBox = true := by
  decide +kernel

private theorem d8I2AllChecks (b : ℕ) (hb : b < 64) : d8I2CheckBox b = true := by
  have h (a n : ℕ) (hc : (List.range' a n).all d8I2CheckBox = true)
      (ha : a ≤ b) (hb' : b < a + n) : d8I2CheckBox b = true :=
    List.all_eq_true.mp hc b (List.mem_range'_1.2 ⟨ha, hb'⟩)
  by_cases h0 : b < 8
  · exact h 0 8 d8I2Checks0 (by omega) (by omega)
  by_cases h8 : b < 16
  · exact h 8 8 d8I2Checks8 (by omega) (by omega)
  by_cases h16 : b < 24
  · exact h 16 8 d8I2Checks16 (by omega) (by omega)
  by_cases h24 : b < 32
  · exact h 24 8 d8I2Checks24 (by omega) (by omega)
  by_cases h32 : b < 40
  · exact h 32 8 d8I2Checks32 (by omega) (by omega)
  by_cases h40 : b < 48
  · exact h 40 8 d8I2Checks40 (by omega) (by omega)
  by_cases h48 : b < 56
  · exact h 48 8 d8I2Checks48 (by omega) (by omega)
  by_cases h56 : b < 63
  · exact h 56 7 d8I2Checks56 (by omega) (by omega)
  exact h 63 1 d8I2Checks63 (by omega) hb

theorem d8I2Deg_ok : ∀ t ∈ d8I2Poly, ∀ i : Fin 6,
    t.1.getD i 0 ≤ d8I2Deg.getD i 0 := by
  decide +kernel

private theorem d8I2Coef_ne : ∀ t ∈ d8I2Poly, t.2 ≠ 0 := by decide +kernel

private theorem d8I2FormW_eq (fl : List Bool) (ps : List (Fin 6 × Fin 6))
    (m : List ℕ) (k : Fin 6) :
    slopeZ d8I2Weight 2 (leafForm d8I2Deg fl ps m k) =
      (((d8I2Vec fl).map (pullExp ps)).getD 0 []).getD k 0 - 2 * (m.getD k 0 : ℤ) := by
  have hw (i : Fin 6) : d8I2Weight i ≤ 2 * d8I2Deg.getD i 0 := by
    fin_cases i <;> decide +kernel
  unfold d8I2Vec
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero]
  rw [linC_pullExp ps (linC_vec (coefS3 d8I2Deg fl d8I2Weight 2)) k]
  simp only [leafForm, slopeZ, sum_map_finRange, getD_map_finRange]
  push_cast
  rw [mul_sub, Finset.mul_sum, ← add_sub_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold coefS3 pullZ
  split_ifs with hi
  · push_cast [Nat.cast_sub (hw i)]
    ring
  · push_cast
    ring

private theorem d8I2FormC_eq (fl : List Bool) (ps : List (Fin 6 × Fin 6))
    (m : List ℕ) (k : Fin 6) :
    (leafForm d8I2Deg fl ps m k).2.2 =
      (((d8I2Vec fl).map (pullExp ps)).getD 1 []).getD k 0 - (m.getD k 0 : ℤ) := by
  unfold d8I2Vec
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
  rw [linC_pullExp ps (linC_vec (coefC3 d8I2Deg fl)) k]
  simp only [leafForm, sum_map_finRange]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold coefC3 pullZ
  split_ifs <;> simp

private theorem d8I2FormA_eq (fl : List Bool) (ps : List (Fin 6 × Fin 6))
    (m : List ℕ) (k : Fin 6) :
    d8I2Base (leafForm d8I2Deg fl ps m k) =
      (((d8I2Vec fl).map (pullExp ps)).getD 2 []).getD k 0 - 2 * (m.getD k 0 : ℤ) := by
  unfold d8I2Vec
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
  rw [linC_pullExp ps (linC_vec (d8I2CoefA fl)) k]
  simp only [d8I2Base, leafForm, sum_map_finRange, getD_map_finRange, d8_sum_pullZ]
  ring_nf
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [add_comm (-(↑(m.getD k 0) * 2 : ℤ)), ← sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hw : 1 ≤ 2 * d8I2Deg.getD i 0 := by fin_cases i <;> decide +kernel
  unfold d8I2CoefA pullZ
  split_ifs with hi
  · push_cast [Nat.cast_sub hw]
    ring
  · push_cast
    ring

/-- The sector, convergence direction, and physical bounds in a box of I₂. -/
theorem d8I2BoxCheck (T : Finset (Fin 6)) :
    (⟨d8I2TreeAt (flagIdx (flagsOf T)), [boxPolyF T d8I2Deg d8I2Poly]⟩ :
      SDCert 6).check = true ∧
    ∀ ps ∈ (d8I2TreeAt (flagIdx (flagsOf T))).paths, ∀ k,
      let f := leafForm d8I2Deg (flagsOf T) ps
        (NPoly.minE ((boxPolyF T d8I2Deg d8I2Poly).pull ps)) k
      1 ≤ slopeZ d8I2Weight 2 f ∧ 0 ≤ d8I2Base f ∧
        (d8I2Base f = 0 → f.2.2 < 0) ∧ |f.2.2| ≤ 4 := by
  have h := d8I2AllChecks _ (d8I2FlagIdx_lt T)
  unfold d8I2CheckBox at h
  rw [d8I2Bits_flags] at h
  have hn : ∀ t ∈ d8I2BoxPoly (flagsOf T), t.2 ≠ 0 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact d8I2Coef_ne u hu
  have hc : ∀ V u v, (∀ k, u.getD k 0 = v.getD k 0) →
      d8I2CheckVector V u = d8I2CheckVector V v := by
    intro V u v he
    simp only [d8I2CheckVector, he]
  have hh := d8_sector_of_checkLeafVectors hc hn h
  rw [d8I2BoxPoly_eq, flagSet_flagsOf] at hh
  refine ⟨hh.1, fun ps hp k => ?_⟩
  have hL := hh.2 ps hp
  unfold d8I2CheckVector at hL
  have he := List.all_eq_true.mp hL k (List.mem_finRange k)
  dsimp only at he ⊢
  rw [d8I2FormW_eq, d8I2FormC_eq, d8I2FormA_eq]
  exact of_decide_eq_true he

/-- The checked sector decomposition of the I₂ polynomial. -/
def d8I2Sector : LPSectorData 6 where
  G := d8I2Poly
  D := d8I2Deg
  tree T := d8I2TreeAt (flagIdx (flagsOf T))
  deg := d8I2Deg_ok
  check T := (d8I2BoxCheck T).1

end QED.DimReg.ThreeLoop
