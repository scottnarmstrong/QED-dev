module

public import QED.FourLoop.MuonTau.VertexData1
public import QED.FourLoop.MuonTau.VertexBlocks

/-! Checked projected sums on consecutive vertex nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Verified real-function inputs at every node of this block. -/
theorem vertexData1_valid : vertexValidList vertexData1 := ⟨vertexNode1_0_valid, vertexNode1_1_valid, vertexNode1_2_valid, vertexNode1_3_valid, vertexNode1_4_valid, vertexNode1_5_valid, vertexNode1_6_valid, vertexNode1_7_valid, vertexNode1_8_valid, vertexNode1_9_valid, vertexNode1_10_valid, vertexNode1_11_valid, vertexNode1_12_valid, vertexNode1_13_valid, vertexNode1_14_valid, vertexNode1_15_valid, vertexNode1_16_valid, vertexNode1_17_valid, vertexNode1_18_valid, vertexNode1_19_valid, vertexNode1_20_valid, vertexNode1_21_valid, vertexNode1_22_valid, vertexNode1_23_valid, vertexNode1_24_valid, vertexNode1_25_valid, vertexNode1_26_valid, vertexNode1_27_valid, vertexNode1_28_valid, vertexNode1_29_valid, vertexNode1_30_valid, vertexNode1_31_valid, trivial⟩

/-- Consecutive outer indices. -/
theorem vertexData1_indices : vertexData1.map (fun d => d.d.j) = (List.range vertexData1.length).map (fun n : ℕ => (-606:ℤ)+n) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData1_false_aMu : vertexBlock false .aMu vertexData1 = (⟨-1803847555986674750449233944356427671112231432696582601518934429450332455167006146000579086995184616468208536065972561662083877259, 1803847555986674750449233944356427671112231432695976482021187916413268953623227733781922569217661858941429207624356199884170513671, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData1_false_aTau : vertexBlock false .aTau vertexData1 = (⟨-6377386916059613129114981254770589211132299118645304537698850090374929960672319996004385955638401183647873849345761012993569503, 6377386916059613129114981254770589211132299118643161641231979366052340377295725334699659366073313521789365340730496194881740326, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData1_false_cMu : vertexBlock false .cMu vertexData1 = (⟨-9544821133414643143917526547592815798327638640696536666749544441271617497727557615, 9544821133414643143917526547592815798327638640691041972996285275779168937251474780, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData1_false_cTau : vertexBlock false .cTau vertexData1 = (⟨-33744707442596476493787527824186084930381466671606660156363540598604685213797391, 33744707442596476493787527824186084930381466671587234246689729835434304071715962, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData1_false_cMixed : vertexBlock false .cMixed vertexData1 = (⟨-789292158535517378499219970639093207470570416655315357963746031670498431831, 789292158535517378499219970639093207470570416654860983949567934113323180785, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData1_true_aMu : vertexBlock true .aMu vertexData1 = (⟨-1803847720097205204440464423485433325067081668173920403573899628241766827306012003388586435381289415155922492970428881963778375721, 1803847720097205204440464423485433325067081668173314284021009546135598575658451694198994977270769561267673859015835220967795483368, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData1_true_aTau : vertexBlock true .aTau vertexData1 = (⟨-6379072488865118535191712483235879545853051560857661245611918743039142794242752750060479443570694034240529297858303728452446402, 6379072488865118535191712483235879545853051560855517782767618342134306130489817243970867089084325632514184388446639287069931611, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData1_true_cMu : vertexBlock true .cMu vertexData1 = (⟨-9544822001793998747950262784382705737000431792560620304396314902275513476287879279, 9544822001793998747950262784382705737000431792555125610143153375701342893972380053, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData1_true_cTau : vertexBlock true .cTau vertexData1 = (⟨-33753626324937479308066083051893738299427899923737829724282294285884194093463690, 33753626324937479308066083051893738299427899923718398680250657413336930741574301, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData1_true_cMixed : vertexBlock true .cMixed vertexData1 = (⟨-789500843924320181193311351431406969794483289743998426331237695537621254128, 789500843924320181193311351431406969794483289743543932182560876263308778603, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
