module

public import QED.FourLoop.MuonTau.VertexData2
public import QED.FourLoop.MuonTau.VertexBlocks

/-! Checked projected sums on consecutive vertex nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Verified real-function inputs at every node of this block. -/
theorem vertexData2_valid : vertexValidList vertexData2 := ⟨vertexNode2_0_valid, vertexNode2_1_valid, vertexNode2_2_valid, vertexNode2_3_valid, vertexNode2_4_valid, vertexNode2_5_valid, vertexNode2_6_valid, vertexNode2_7_valid, vertexNode2_8_valid, vertexNode2_9_valid, vertexNode2_10_valid, vertexNode2_11_valid, vertexNode2_12_valid, vertexNode2_13_valid, vertexNode2_14_valid, vertexNode2_15_valid, vertexNode2_16_valid, vertexNode2_17_valid, vertexNode2_18_valid, vertexNode2_19_valid, vertexNode2_20_valid, vertexNode2_21_valid, vertexNode2_22_valid, vertexNode2_23_valid, vertexNode2_24_valid, vertexNode2_25_valid, vertexNode2_26_valid, vertexNode2_27_valid, vertexNode2_28_valid, vertexNode2_29_valid, vertexNode2_30_valid, vertexNode2_31_valid, trivial⟩

/-- Consecutive outer indices. -/
theorem vertexData2_indices : vertexData2.map (fun d => d.d.j) = (List.range vertexData2.length).map (fun n : ℕ => (-574:ℤ)+n) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData2_false_aMu : vertexBlock false .aMu vertexData2 = (⟨-31334857468599582803341480741696110228738094763549369790192922406004646532195814348930147892794539977424921466249004499484273289119, 31334857468599582803341480741696110228738094759810290780758359243223807597711504387518858114492405315179637100884224482138773625472, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData2_false_aTau : vertexBlock false .aTau vertexData2 = (⟨-110782371477912201059041471364744392972582549231902673630092086011410199010182920115062026434558849751468556967031850080995866219, 110782371477912201059041471364744392972582549218683400486005362540095234621224685177282615410706974379473303029639828154710590527, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData2_false_cMu : vertexBlock false .cMu vertexData2 = (⟨-55741515907084183050809158753464587072996065968510002951034057056699199341898612356579, 55741515907084183050809158753464587072996065957108709131504358466282313921321787262270, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData2_false_cTau : vertexBlock false .cTau vertexData2 = (⟨-197068244695170708311593392328440724858904639959607930987023813238612407918302876329, 197068244695170708311593392328440724858904639919299860355900802167469949333176082174, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData2_false_cMixed : vertexBlock false .cMixed vertexData2 = (⟨-4609446399820039189521580184060397616853410594512957517076860024270303532121105, 4609446399820039189521580184060397616853410593570147622252263140507308330069135, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData2_true_aMu : vertexBlock true .aMu vertexData2 = (⟨-31334860319383765649263634345625627833400479447557031172467840111598670403025120593335912301672555308383296158238508191078908439161, 31334860319383765649263634345625627833400479443817951822859165444118624923822056559345922126916714636502435347878075702982472335609, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData2_true_aTau : vertexBlock true .aTau vertexData2 = (⟨-110811651770162046584672432035610789877579569741405925012263926844869618067687427859262078655628182490439936293926865977715880538, 110811651770162046584672432035610789877579569728183157953253504827581042586227919903930736375053903093296946628910827638634821049, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData2_true_cMu : vertexBlock true .cMu vertexData2 = (⟨-55741520978397829183953280992480694235333127905654447605986663840937816753144664018631, 55741520978397829183953280992480694235333127894253152749177372299835524685651586092087, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData2_true_cTau : vertexBlock true .cTau vertexData2 = (⟨-197120330744237042708037657164149073705879286465300935678987450174382445526990457566, 197120330744237042708037657164149073705879286424982211438258743990428401002433179380, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData2_true_cMixed : vertexBlock true .cMixed vertexData2 = (⟨-4610665117254020688209051992916916994271345391989142217441596199589950039570133, 4610665117254020688209051992916916994271345391046083047811287753789957744716449, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
