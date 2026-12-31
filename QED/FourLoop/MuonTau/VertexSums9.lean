module

public import QED.FourLoop.MuonTau.VertexData9
public import QED.FourLoop.MuonTau.VertexBlocks

/-! Checked projected sums on consecutive vertex nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Verified real-function inputs at every node of this block. -/
theorem vertexData9_valid : vertexValidList vertexData9 := ⟨vertexNode9_0_valid, vertexNode9_1_valid, vertexNode9_2_valid, vertexNode9_3_valid, vertexNode9_4_valid, vertexNode9_5_valid, vertexNode9_6_valid, vertexNode9_7_valid, vertexNode9_8_valid, vertexNode9_9_valid, vertexNode9_10_valid, vertexNode9_11_valid, vertexNode9_12_valid, vertexNode9_13_valid, vertexNode9_14_valid, vertexNode9_15_valid, vertexNode9_16_valid, vertexNode9_17_valid, vertexNode9_18_valid, vertexNode9_19_valid, vertexNode9_20_valid, vertexNode9_21_valid, vertexNode9_22_valid, vertexNode9_23_valid, vertexNode9_24_valid, vertexNode9_25_valid, vertexNode9_26_valid, vertexNode9_27_valid, vertexNode9_28_valid, vertexNode9_29_valid, vertexNode9_30_valid, vertexNode9_31_valid, trivial⟩

/-- Consecutive outer indices. -/
theorem vertexData9_indices : vertexData9.map (fun d => d.d.j) = (List.range vertexData9.length).map (fun n : ℕ => (-350:ℤ)+n) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData9_false_aMu : vertexBlock false .aMu vertexData9 = (⟨248710449605585309692445820603984868414613076408821487792273360082823524551877385698207559292291683174742480061, 248710449605585309692487094406402341645031309136853518001170091015765418484814732377543851698250486504124100764, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData9_false_aTau : vertexBlock false .aTau vertexData9 = (⟨879299784473406139513619575969428721691369814532402685542166776779074569597323470499949557173237902054551957, 879299784473406139513765496840978893773644233173227927720932528577979555672674076291688524530096198891080620, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData9_false_cMu : vertexBlock false .cMu vertexData9 = (⟨369413988487640037784110505050379843003082320392300713066084067719843569013397758121, 369413988487640037784575966675874269450690592873855562750370177359879415447599026805, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData9_false_cTau : vertexBlock false .cTau vertexData9 = (⟨1306024156186414510412852071377753749075838771818483553068822111660582127060765711, 1306024156186414510414497661814548631358960002165834813991793291305990050299482332, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData9_false_cMixed : vertexBlock false .cMixed vertexData9 = (⟨30548038595073548737824095397396071365076827911376375666563883503570881093680, 30548038595073548737862585926025864036486510520867767938480476283855355562413, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData9_true_aMu : vertexBlock true .aMu vertexData9 = (⟨248710472232776658962301834235136955293224958775921745853648619946873597316868004715504861461278242226969271383, 248710472232776658962343108041309438522190315901923511182894883203338314016820646087310703551764956833204709703, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData9_true_aTau : vertexBlock true .aTau vertexData9 = (⟨879532187466058637347297793815602647203699009022384822750608380979672796133023219675196353021760779171528822, 879532187466058637347443753254712868251711484900417379662422007107696657742935313804188547647223884420257876, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData9_true_cMu : vertexBlock true .cMu vertexData9 = (⟨369414022096596852174390209851795966771889474984598667978259035034933810337108683911, 369414022096596852174855671519637678805629499894229981165748387431590269724902501671, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData9_true_cTau : vertexBlock true .cTau vertexData9 = (⟨1306369344414919651089678664013814353811627030174444289605671480620566688270919256, 1306369344414919651091324689387777152572001062302531483570677494975057701463481521, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData9_true_cMixed : vertexBlock true .cMixed vertexData9 = (⟨30556115362646159913688571692454067298280541650931989804618272669662957235623, 30556115362646159913727072397811001459771813506966561368501294423595414843907, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
