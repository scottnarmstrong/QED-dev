module

public import QED.FourLoop.MuonTau.VertexData6
public import QED.FourLoop.MuonTau.VertexBlocks

/-! Checked projected sums on consecutive vertex nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Verified real-function inputs at every node of this block. -/
theorem vertexData6_valid : vertexValidList vertexData6 := ⟨vertexNode6_0_valid, vertexNode6_1_valid, vertexNode6_2_valid, vertexNode6_3_valid, vertexNode6_4_valid, vertexNode6_5_valid, vertexNode6_6_valid, vertexNode6_7_valid, vertexNode6_8_valid, vertexNode6_9_valid, vertexNode6_10_valid, vertexNode6_11_valid, vertexNode6_12_valid, vertexNode6_13_valid, vertexNode6_14_valid, vertexNode6_15_valid, vertexNode6_16_valid, vertexNode6_17_valid, vertexNode6_18_valid, vertexNode6_19_valid, vertexNode6_20_valid, vertexNode6_21_valid, vertexNode6_22_valid, vertexNode6_23_valid, vertexNode6_24_valid, vertexNode6_25_valid, vertexNode6_26_valid, vertexNode6_27_valid, vertexNode6_28_valid, vertexNode6_29_valid, vertexNode6_30_valid, vertexNode6_31_valid, trivial⟩

/-- Consecutive outer indices. -/
theorem vertexData6_indices : vertexData6.map (fun d => d.d.j) = (List.range vertexData6.length).map (fun n : ℕ => (-446:ℤ)+n) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData6_false_aMu : vertexBlock false .aMu vertexData6 = (⟨1059436350584889334935211226028265214568150463057609284381710539871461957430959370832218394437724712, 1059436350584889334935387040782640326447050457577211521054608876006695484598662969109642549823952300, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData6_false_aTau : vertexBlock false .aTau vertexData6 = (⟨3745569018953134391012500750747091501702242093142883412811366083735135470714708856240578630504405, 3745569018953134391013122332493553870638740902160668491381619420138201027087729715479250123515825, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData6_false_cMu : vertexBlock false .cMu vertexData6 = (⟨41350560347584091825441425429706166594318317574737190419619935613, 41350560347584091825493527135744122550018406594853430633897009487, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData6_false_cTau : vertexBlock false .cTau vertexData6 = (⟨146190540609687372967731605995286913901516724404104184085509724, 146190540609687372967915806076455119991456182273709404660469182, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData6_false_cMixed : vertexBlock false .cMixed vertexData6 = (⟨3419411697421903483208779049695066200334432821695128351720, 3419411697421903483213087508433817798723278597626750088528, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData6_true_aMu : vertexBlock true .aMu vertexData6 = (⟨1059436446970341032168972015538014275866213766291458846260136396478174022157764341129691390405385608, 1059436446970341032169147830308384670997503480528423979239541754513739655664167786230879509968823777, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData6_true_aTau : vertexBlock true .aTau vertexData6 = (⟨3746558990137663341578364867181552232769382826369934355800789976383903461068528576400561573724235, 3746558990137663341578986613214939956217580419290332219537077634613547595741284575489946254168796, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData6_true_cMu : vertexBlock true .cMu vertexData6 = (⟨41350564109621373256898357206830783972297142930394464012212169529, 41350564109621373256950458917608906902600867684552867549580091297, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData6_true_cTau : vertexBlock true .cTau vertexData6 = (⟨146229179446111822664328904816188725256876210940035198465212958, 146229179446111822664513153582290826153433381436826263682312088, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData6_true_cMixed : vertexBlock true .cMixed vertexData6 = (⟨3420315774894150701776851823170612716525462621826838464317, 3420315774894150701781161421046979346409704170170696087348, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
