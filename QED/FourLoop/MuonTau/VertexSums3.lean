module

public import QED.FourLoop.MuonTau.VertexData3
public import QED.FourLoop.MuonTau.VertexBlocks

/-! Checked projected sums on consecutive vertex nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Verified real-function inputs at every node of this block. -/
theorem vertexData3_valid : vertexValidList vertexData3 := ⟨vertexNode3_0_valid, vertexNode3_1_valid, vertexNode3_2_valid, vertexNode3_3_valid, vertexNode3_4_valid, vertexNode3_5_valid, vertexNode3_6_valid, vertexNode3_7_valid, vertexNode3_8_valid, vertexNode3_9_valid, vertexNode3_10_valid, vertexNode3_11_valid, vertexNode3_12_valid, vertexNode3_13_valid, vertexNode3_14_valid, vertexNode3_15_valid, vertexNode3_16_valid, vertexNode3_17_valid, vertexNode3_18_valid, vertexNode3_19_valid, vertexNode3_20_valid, vertexNode3_21_valid, vertexNode3_22_valid, vertexNode3_23_valid, vertexNode3_24_valid, vertexNode3_25_valid, vertexNode3_26_valid, vertexNode3_27_valid, vertexNode3_28_valid, vertexNode3_29_valid, vertexNode3_30_valid, vertexNode3_31_valid, trivial⟩

/-- Consecutive outer indices. -/
theorem vertexData3_indices : vertexData3.map (fun d => d.d.j) = (List.range vertexData3.length).map (fun n : ℕ => (-542:ℤ)+n) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData3_false_aMu : vertexBlock false .aMu vertexData3 = (⟨-542627931932363740416102315691364982003637352329456708897594112347411039567533885871960637043973133794063649191202145627499133223520, 542627931932363740416102315691364982003637329263523521179769809456667107240407535258433221156002450713901905547193491446548339199851, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData3_false_aTau : vertexBlock false .aTau vertexData3 = (⟨-1918426123044017568236470601242194317862835409072099867006282346152925347931555335579826461833908338583132333430049800318882568674, 1918426123044017568236470601242194317862835327523977893031943830476979717881992346657318920063431840756204585599125870586382042074, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData3_false_cMu : vertexBlock false .cMu vertexData3 = (⟨-324496503319348591532488291228093831043181447128018018179687333137377619383082800233044878, 324496503319348591532488291228093831043181423470739451536529588696908209616557882195485813, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData3_false_cTau : vertexBlock false .cTau vertexData3 = (⟨-1147223129443767487586856855542501321489968098858152809264250263695139773626524753396564, 1147223129443767487586856855542501321489968015220342004758562116419213659435141948701479, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData3_false_cMixed : vertexBlock false .cMixed vertexData3 = (⟨-26833666337184564397409655782572855462564919281513299354888560887408325182685803980, 26833666337184564397409655782572855462564917325216350051894904150949576474502411920, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData3_true_aMu : vertexBlock true .aMu vertexData3 = (⟨-542627981299594054877492847052977113777309594051885325005699342148486196848686116515960927777896030662917369812373735777775853611628, 542627981299594054877492847052977113777309570985950038794286548537200698427311796263300075446856525424894711190287948298846917340655, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData3_true_aTau : vertexBlock true .aTau vertexData3 = (⟨-1918933171925469492562661256999801616685282481261268053304419687534556169224985609155872030149741075239127144757590315712719053721, 1918933171925469492562661256999801616685282399691592534194968327641691078442696720233958909369188956964065857809836540750386494996, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData3_true_cMu : vertexBlock true .cMu vertexData3 = (⟨-324496532841752469981002049692725674613025767174780872941230370155516559436818392526016456, 324496532841752469981002049692725674613025743517500153979864678607930485405214597603507509, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData3_true_cTau : vertexBlock true .cTau vertexData3 = (⟨-1147526345826004367024267982126366129784134255763637897791809309843557975765733916495072, 1147526345826004367024267982126366129784134172103721232831014404104607130222322595862067, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData3_true_cMixed : vertexBlock true .cMixed vertexData3 = (⟨-26840761041004972432029444911598162228096446404189883376934626208579224747657379539, 26840761041004972432029444911598162228096444447375697731144259496697457358079738969, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
