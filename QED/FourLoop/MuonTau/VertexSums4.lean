module

public import QED.FourLoop.MuonTau.VertexData4
public import QED.FourLoop.MuonTau.VertexBlocks

/-! Checked projected sums on consecutive vertex nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Verified real-function inputs at every node of this block. -/
theorem vertexData4_valid : vertexValidList vertexData4 := ⟨vertexNode4_0_valid, vertexNode4_1_valid, vertexNode4_2_valid, vertexNode4_3_valid, vertexNode4_4_valid, vertexNode4_5_valid, vertexNode4_6_valid, vertexNode4_7_valid, vertexNode4_8_valid, vertexNode4_9_valid, vertexNode4_10_valid, vertexNode4_11_valid, vertexNode4_12_valid, vertexNode4_13_valid, vertexNode4_14_valid, vertexNode4_15_valid, vertexNode4_16_valid, vertexNode4_17_valid, vertexNode4_18_valid, vertexNode4_19_valid, vertexNode4_20_valid, vertexNode4_21_valid, vertexNode4_22_valid, vertexNode4_23_valid, vertexNode4_24_valid, vertexNode4_25_valid, vertexNode4_26_valid, vertexNode4_27_valid, vertexNode4_28_valid, vertexNode4_29_valid, vertexNode4_30_valid, vertexNode4_31_valid, trivial⟩

/-- Consecutive outer indices. -/
theorem vertexData4_indices : vertexData4.map (fun d => d.d.j) = (List.range vertexData4.length).map (fun n : ℕ => (-510:ℤ)+n) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData4_false_aMu : vertexBlock false .aMu vertexData4 = (⟨-9363930183774167922059129392185765738194736314290001630902890117207549450217401578984539012496949838498690143609205552155529359530951, 9363930183774167922059129392185765738194594023294684920780198659428851972309344419009725489439932750877528983204787669109593449778797, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData4_false_aTau : vertexBlock false .aTau vertexData4 = (⟨-33105572385374125926166600573887552315403125927244379107800225446905262298402494513213328110269562097162773342052931390577534816806, 33105572385374125926166600573887552315402622866590060384298930340554955549264647003453741115993580182442369241941831495827400211900, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData4_false_cMu : vertexBlock false .cMu vertexData4 = (⟨-1882312070374621452236278662350249391368668265893239073977868301595600165846594399533855814869, 1882312070374621452236278662350249391368619177882874752018796514075889939988693664637205873360, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData4_false_cTau : vertexBlock false .cTau vertexData4 = (⟨-6654715603637109974891792967515955643267215564658828277019670087718460089744305481157783651, 6654715603637109974891792967515955643267042019180549566488158996177006278910561369794635458, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData4_false_cMixed : vertexBlock false .cMixed vertexData4 = (⟨-155654478622161373249946100168667235759117061289807546467174793948758060921265337731885, 155654478622161373249946100168667235759113002043320147006633941129920671881671418504924, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData4_true_aMu : vertexBlock true .aMu vertexData4 = (⟨-9363931035686262429822636601242436284745645066257543634708720965436932262178488896692350445797812550475914158365377186165680796497847, 9363931035686262429822636601242436284745502775249281567511507307704252000531435269155942482547529705148990614252947414775897049645893, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData4_true_aTau : vertexBlock true .aTau vertexData4 = (⟨-33114322340999831567708165141943400148508789381239671455064928627838758323127947811985882309115484383018885292505596049534386853331, 33114322340999831567708165141943400148508286187624099227547787263547582182484732428769623604150449389680713333345224968150902644588, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData4_true_cMu : vertexBlock true .cMu vertexData4 = (⟨-1882312241625703046139879004511792649856390121138032246300612751210996999485312383908967362756, 1882312241625703046139879004511792649856341033123201940724642713581325107728576156323940599266, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData4_true_cTau : vertexBlock true .cTau vertexData4 = (⟨-6656474475767877158499879298157905603381777638879158901817006518263768295427539761618369905, 6656474475767877158499879298157905603381604047532007147596680728010185939194975368249831046, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData4_true_cMixed : vertexBlock true .cMixed vertexData4 = (⟨-155695632984381863485946156744001314893168329702223769453492078878480953001172419065409, 155695632984381863485946156744001314893164269382489382412181246140012012222838141537486, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
