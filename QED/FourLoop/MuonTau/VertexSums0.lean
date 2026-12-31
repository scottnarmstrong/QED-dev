module

public import QED.FourLoop.MuonTau.VertexData0
public import QED.FourLoop.MuonTau.VertexBlocks

/-! Checked projected sums on consecutive vertex nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Verified real-function inputs at every node of this block. -/
theorem vertexData0_valid : vertexValidList vertexData0 := ⟨vertexNode0_0_valid, vertexNode0_1_valid, vertexNode0_2_valid, vertexNode0_3_valid, vertexNode0_4_valid, vertexNode0_5_valid, vertexNode0_6_valid, vertexNode0_7_valid, vertexNode0_8_valid, vertexNode0_9_valid, vertexNode0_10_valid, vertexNode0_11_valid, vertexNode0_12_valid, vertexNode0_13_valid, vertexNode0_14_valid, vertexNode0_15_valid, vertexNode0_16_valid, vertexNode0_17_valid, vertexNode0_18_valid, vertexNode0_19_valid, vertexNode0_20_valid, vertexNode0_21_valid, vertexNode0_22_valid, vertexNode0_23_valid, vertexNode0_24_valid, vertexNode0_25_valid, vertexNode0_26_valid, vertexNode0_27_valid, vertexNode0_28_valid, vertexNode0_29_valid, vertexNode0_30_valid, vertexNode0_31_valid, trivial⟩

/-- Consecutive outer indices. -/
theorem vertexData0_indices : vertexData0.map (fun d => d.d.j) = (List.range vertexData0.length).map (fun n : ℕ => (-638:ℤ)+n) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData0_false_aMu : vertexBlock false .aMu vertexData0 = (⟨-103551861082118499493693752277951747160390064414154591540777220028987435110416509292270241319300506557851812169865039913118862279, 103551861082118499493693752277951747160390064414154493286409066401267814791757917484822933542845521250819011450339508893092208138, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData0_false_aTau : vertexBlock false .aTau vertexData0 = (⟨-366100938966265704256615882314751733596558956800036924308637692347033592774086048019155854333989507558491416845870436663846909, 366100938966265704256615882314751733596558956800036576936643962030631024333640518674195629328798303211709006664243591685740268, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData0_false_cMu : vertexBlock false .cMu vertexData0 = (⟨-1629748112350465717326996225143682639468739709124193336597037709188592550366286, 1629748112350465717326996225143682639468739709124190688506398172394706625274247, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData0_false_cTau : vertexBlock false .cTau vertexData0 = (⟨-5761802393956000724167824866726386146431394093582188647579279885072675915566, 5761802393956000724167824866726386146431394093582179285534390450956114283920, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData0_false_cMixed : vertexBlock false .cMixed vertexData0 = (⟨-134769147319379407811729885047973500392010283240798019163454116819399114, 134769147319379407811729885047973500392010283240797800184266590655779678, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData0_true_aMu : vertexBlock true .aMu vertexData0 = (⟨-103551870503064740368836621309637719059136392586843313407432265737891882446651953504714210529630268875696846439184073997349505978, 103551870503064740368836621309637719059136392586843215153055173119500018923053134309412243006758901590540428749681674393699295209, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData0_true_aTau : vertexBlock true .aTau vertexData0 = (⟨-366197701134676337917957745782347040327020436916982663497347252894514700865052282440513017235157819277866001921035858656906439, 366197701134676337917957745782347040327020436916982316033541500862517270306709772720447156823864746452152564151330038611963817, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData0_true_cMu : vertexBlock true .cMu vertexData0 = (⟨-1629748260623502562962117786509769279019254062996396405380706457709162358792538, 1629748260623502562962117786509769279019254062996393757289825999979095477422556, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData0_true_cTau : vertexBlock true .cTau vertexData0 = (⟨-5763325264993221007635645268068817528539247525728267717158988616312283951776, 5763325264993221007635645268068817528539247525728258352639667392200485570538, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData0_true_cMixed : vertexBlock true .cMixed vertexData0 = (⟨-134804779691502741554110232744738080437018106269235362168035681689709528, 134804779691502741554110232744738080437018106269235143130951017698940450, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
