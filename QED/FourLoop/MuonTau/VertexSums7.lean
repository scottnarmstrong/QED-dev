module

public import QED.FourLoop.MuonTau.VertexData7
public import QED.FourLoop.MuonTau.VertexBlocks

/-! Checked projected sums on consecutive vertex nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Verified real-function inputs at every node of this block. -/
theorem vertexData7_valid : vertexValidList vertexData7 := ⟨vertexNode7_0_valid, vertexNode7_1_valid, vertexNode7_2_valid, vertexNode7_3_valid, vertexNode7_4_valid, vertexNode7_5_valid, vertexNode7_6_valid, vertexNode7_7_valid, vertexNode7_8_valid, vertexNode7_9_valid, vertexNode7_10_valid, vertexNode7_11_valid, vertexNode7_12_valid, vertexNode7_13_valid, vertexNode7_14_valid, vertexNode7_15_valid, vertexNode7_16_valid, vertexNode7_17_valid, vertexNode7_18_valid, vertexNode7_19_valid, vertexNode7_20_valid, vertexNode7_21_valid, vertexNode7_22_valid, vertexNode7_23_valid, vertexNode7_24_valid, vertexNode7_25_valid, vertexNode7_26_valid, vertexNode7_27_valid, vertexNode7_28_valid, vertexNode7_29_valid, vertexNode7_30_valid, vertexNode7_31_valid, trivial⟩

/-- Consecutive outer indices. -/
theorem vertexData7_indices : vertexData7.map (fun d => d.d.j) = (List.range vertexData7.length).map (fun n : ℕ => (-414:ℤ)+n) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData7_false_aMu : vertexBlock false .aMu vertexData7 = (⟨6535536697023689273222751603901003560457508217258974565933056526601853474346268836922011307377599505383, 6535536697023689273223836184186041345379825565835928104728462215592470006115311924574259274446988766673, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData7_false_aTau : vertexBlock false .aTau vertexData7 = (⟨23105969283656156536585262323227967272807456340551142939894744053140877520328341264990928950024012957, 23105969283656156536589096787008601333516601198348535769001055916381503984425949922688157811106981085, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData7_false_cMu : vertexBlock false .cMu vertexData7 = (⟨85800939833154271588957879142572991622829322492684990757355597576958933, 85800939833154271589065988326762766005031477529190694777494534687801316, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData7_false_cTau : vertexBlock false .cTau vertexData7 = (⟨303340164524781934547157874456449699913586098123222990111220465531652, 303340164524781934547540083063750925151115757836460796025943147398629, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData7_false_cMixed : vertexBlock false .cMixed vertexData7 = (⟨7095157474266776387151268362175016602816021710671669733225709933, 7095157474266776387160208260592592741063837940944014974619651314, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData7_true_aMu : vertexBlock true .aMu vertexData7 = (⟨6535537291614063936793535758381612246500988651793625381625688633364469737913383735399466664812299217491, 6535537291614063936794620338765323029208938576355637987422079585141415158340908546319989038384577810452, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData7_true_aTau : vertexBlock true .aTau vertexData7 = (⟨23112076298015172101053191337599692890013258824688018589291224864459105454368225886324613609552479679, 23112076298015172101057026814846807407841931482301547960082236178960347953586121599652735554386806870, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData7_true_cMu : vertexBlock true .cMu vertexData7 = (⟨85800947639247628508666575143708918762887134579576351476622509584090813, 85800947639247628508774684337734370774808122573049683241866688783678704, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData7_true_cTau : vertexBlock true .cTau vertexData7 = (⟨303420338734064953167005095922998087892304368119291226548337799516129, 303420338734064953167387405549803009733295035395219170781791597251108, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData7_true_cMixed : vertexBlock true .cMixed vertexData7 = (⟨7097033402818862522841394984098353065866458543966082403049280591, 7097033402818862522850337246185904832645244335271163133468233755, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
