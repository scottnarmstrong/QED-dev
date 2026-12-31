module

public import QED.FourLoop.MuonTau.VertexSumsAll
public import QED.FourLoop.MuonTau.VertexSlopeData0
public import QED.FourLoop.MuonTau.VertexSlopeData1
public import QED.FourLoop.MuonTau.VertexSlopeData2
public import QED.FourLoop.MuonTau.VertexSlopeData3
public import QED.FourLoop.MuonTau.VertexSlopeData4
public import QED.FourLoop.MuonTau.VertexSlopeData5
public import QED.FourLoop.MuonTau.VertexSlopeData6
public import QED.FourLoop.MuonTau.VertexSlopeData7
public import QED.FourLoop.MuonTau.VertexSlopeData8
public import QED.FourLoop.MuonTau.VertexSlopeData9
public import QED.FourLoop.MuonTau.VertexSlopeData10
public import QED.FourLoop.MuonTau.VertexSlopeData11
public import QED.FourLoop.MuonTau.VertexSlopeData12
public import QED.FourLoop.MuonTau.VertexSlopeData13
public import QED.FourLoop.MuonTau.VertexSlopeData14
public import QED.FourLoop.MuonTau.VertexSlopeData15
public import QED.FourLoop.MuonTau.VertexSlopeData16
public import QED.FourLoop.MuonTau.VertexSlopeData17
public import QED.FourLoop.MuonTau.VertexSlopeData18
public import QED.FourLoop.MuonTau.VertexSlopeData19
public import QED.FourLoop.MuonTau.VertexSlopeData20
public import QED.FourLoop.MuonTau.VertexSlopeData21
public import QED.FourLoop.MuonTau.VertexSlopeData22
public import QED.FourLoop.MuonTau.VertexSlopeData23
public import QED.FourLoop.MuonTau.VertexSlopeData24
public import QED.FourLoop.MuonTau.VertexSlopeData25
public import QED.FourLoop.MuonTau.VertexSlopeData26
public import QED.FourLoop.MuonTau.VertexSlopeData27
public import QED.FourLoop.MuonTau.VertexSlopeData28
public import QED.FourLoop.MuonTau.VertexSlopeData29
public import QED.FourLoop.MuonTau.VertexSlopeData30
public import QED.FourLoop.MuonTau.VertexSlopeData31
public import QED.FourLoop.MuonTau.VertexSlopeData32
public import QED.FourLoop.MuonTau.VertexSlopeData33
public import QED.FourLoop.MuonTau.VertexSlopeData34
public import QED.FourLoop.MuonTau.VertexSlopeData35
public import QED.FourLoop.MuonTau.VertexSlopeData36
public import QED.FourLoop.MuonTau.VertexSlopeData37
public import QED.FourLoop.MuonTau.VertexSlopeData38
public import QED.FourLoop.MuonTau.VertexSlopeData39
public import QED.FourLoop.MuonTau.VertexSlopeData40
public import QED.FourLoop.MuonTau.VertexSlopeData41
public import QED.FourLoop.MuonTau.VertexSlopeData42
public import QED.FourLoop.MuonTau.VertexSlopeData43

/-! Negative upper bounds for the six active finite mass differences. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Total enclosure of the normalized finite difference. -/
theorem slopeTotal_Q_true : slopeBlocks .Q true allVertexData = (⟨-1159112067822254881879661258381387234026340294104047319938459913564462403907422341616597533283331370746503760024465115927600454435655467520779954923718, -1023312902644990633646360098115308767409953878797840151883069258946222203211908097673192525646793153452381888396944576231523539614663929629085663741616, true⟩ : GridInterval) := by
  simp only [allVertexData,slopeBlocks, slopeData0_Q_true, slopeData1_Q_true, slopeData2_Q_true, slopeData3_Q_true, slopeData4_Q_true, slopeData5_Q_true, slopeData6_Q_true, slopeData7_Q_true, slopeData8_Q_true, slopeData9_Q_true, slopeData10_Q_true, slopeData11_Q_true, slopeData12_Q_true, slopeData13_Q_true, slopeData14_Q_true, slopeData15_Q_true, slopeData16_Q_true, slopeData17_Q_true, slopeData18_Q_true, slopeData19_Q_true, slopeData20_Q_true, slopeData21_Q_true, slopeData22_Q_true, slopeData23_Q_true, slopeData24_Q_true, slopeData25_Q_true, slopeData26_Q_true, slopeData27_Q_true, slopeData28_Q_true, slopeData29_Q_true, slopeData30_Q_true, slopeData31_Q_true, slopeData32_Q_true, slopeData33_Q_true, slopeData34_Q_true, slopeData35_Q_true, slopeData36_Q_true, slopeData37_Q_true, slopeData38_Q_true, slopeData39_Q_true, slopeData40_Q_true, slopeData41_Q_true, slopeData42_Q_true, slopeData43_Q_true]
  decide +kernel

/-- Total enclosure of the normalized finite difference. -/
theorem slopeTotal_single_true : slopeBlocks .single true allVertexData = (⟨-1303546990839652951813200535301771043523945282866360552279136488516123327316816853752825695214776991542685479022362429214801225628850261258098719877833, -907660914339399687577319340860805185442833588217378274088221854339604042217331679050384481031691134660839008629942229796755858950143504898177348947615, true⟩ : GridInterval) := by
  simp only [allVertexData,slopeBlocks, slopeData0_single_true, slopeData1_single_true, slopeData2_single_true, slopeData3_single_true, slopeData4_single_true, slopeData5_single_true, slopeData6_single_true, slopeData7_single_true, slopeData8_single_true, slopeData9_single_true, slopeData10_single_true, slopeData11_single_true, slopeData12_single_true, slopeData13_single_true, slopeData14_single_true, slopeData15_single_true, slopeData16_single_true, slopeData17_single_true, slopeData18_single_true, slopeData19_single_true, slopeData20_single_true, slopeData21_single_true, slopeData22_single_true, slopeData23_single_true, slopeData24_single_true, slopeData25_single_true, slopeData26_single_true, slopeData27_single_true, slopeData28_single_true, slopeData29_single_true, slopeData30_single_true, slopeData31_single_true, slopeData32_single_true, slopeData33_single_true, slopeData34_single_true, slopeData35_single_true, slopeData36_single_true, slopeData37_single_true, slopeData38_single_true, slopeData39_single_true, slopeData40_single_true, slopeData41_single_true, slopeData42_single_true, slopeData43_single_true]
  decide +kernel

/-- Total enclosure of the normalized finite difference. -/
theorem slopeTotal_mixed_true : slopeBlocks .mixed true allVertexData = (⟨-1593502109215118560093375701073305163221280528976223564743172379389191760244328008968729288958945377435149224349485425015195504038655849421941122561, -87143381358237300558916803413204465069938290509368720155245960712500026687007520483162185378743415980732073463847539119602831253568602199621778838, true⟩ : GridInterval) := by
  simp only [allVertexData,slopeBlocks, slopeData0_mixed_true, slopeData1_mixed_true, slopeData2_mixed_true, slopeData3_mixed_true, slopeData4_mixed_true, slopeData5_mixed_true, slopeData6_mixed_true, slopeData7_mixed_true, slopeData8_mixed_true, slopeData9_mixed_true, slopeData10_mixed_true, slopeData11_mixed_true, slopeData12_mixed_true, slopeData13_mixed_true, slopeData14_mixed_true, slopeData15_mixed_true, slopeData16_mixed_true, slopeData17_mixed_true, slopeData18_mixed_true, slopeData19_mixed_true, slopeData20_mixed_true, slopeData21_mixed_true, slopeData22_mixed_true, slopeData23_mixed_true, slopeData24_mixed_true, slopeData25_mixed_true, slopeData26_mixed_true, slopeData27_mixed_true, slopeData28_mixed_true, slopeData29_mixed_true, slopeData30_mixed_true, slopeData31_mixed_true, slopeData32_mixed_true, slopeData33_mixed_true, slopeData34_mixed_true, slopeData35_mixed_true, slopeData36_mixed_true, slopeData37_mixed_true, slopeData38_mixed_true, slopeData39_mixed_true, slopeData40_mixed_true, slopeData41_mixed_true, slopeData42_mixed_true, slopeData43_mixed_true]
  decide +kernel

/-- Total enclosure of the normalized finite difference. -/
theorem slopeTotal_Q_false : slopeBlocks .Q false allVertexData = (⟨-6125167081715229310474784169958508387460339387050780746459528408400638495545610272439808776886873866990197887920196846153567558042095846370256956680, -5641903913927444914830206195357226867975260675167867836608746216783688468823960623464817936324975423436885321503799545899935758305844702858842621356, true⟩ : GridInterval) := by
  simp only [allVertexData,slopeBlocks, slopeData0_Q_false, slopeData1_Q_false, slopeData2_Q_false, slopeData3_Q_false, slopeData4_Q_false, slopeData5_Q_false, slopeData6_Q_false, slopeData7_Q_false, slopeData8_Q_false, slopeData9_Q_false, slopeData10_Q_false, slopeData11_Q_false, slopeData12_Q_false, slopeData13_Q_false, slopeData14_Q_false, slopeData15_Q_false, slopeData16_Q_false, slopeData17_Q_false, slopeData18_Q_false, slopeData19_Q_false, slopeData20_Q_false, slopeData21_Q_false, slopeData22_Q_false, slopeData23_Q_false, slopeData24_Q_false, slopeData25_Q_false, slopeData26_Q_false, slopeData27_Q_false, slopeData28_Q_false, slopeData29_Q_false, slopeData30_Q_false, slopeData31_Q_false, slopeData32_Q_false, slopeData33_Q_false, slopeData34_Q_false, slopeData35_Q_false, slopeData36_Q_false, slopeData37_Q_false, slopeData38_Q_false, slopeData39_Q_false, slopeData40_Q_false, slopeData41_Q_false, slopeData42_Q_false, slopeData43_Q_false]
  decide +kernel

/-- Total enclosure of the normalized finite difference. -/
theorem slopeTotal_single_false : slopeBlocks .single false allVertexData = (⟨-9726716080762980438575093038087676400658566516290501303094172368235982891846550066935337757636639850997359699292549618251882293398662525698129224536, -7693777734030028790190789595033423462762176439695964516064957734058939844640791937012551715189348710718440015845728002537299887408068359253507663094, true⟩ : GridInterval) := by
  simp only [allVertexData,slopeBlocks, slopeData0_single_false, slopeData1_single_false, slopeData2_single_false, slopeData3_single_false, slopeData4_single_false, slopeData5_single_false, slopeData6_single_false, slopeData7_single_false, slopeData8_single_false, slopeData9_single_false, slopeData10_single_false, slopeData11_single_false, slopeData12_single_false, slopeData13_single_false, slopeData14_single_false, slopeData15_single_false, slopeData16_single_false, slopeData17_single_false, slopeData18_single_false, slopeData19_single_false, slopeData20_single_false, slopeData21_single_false, slopeData22_single_false, slopeData23_single_false, slopeData24_single_false, slopeData25_single_false, slopeData26_single_false, slopeData27_single_false, slopeData28_single_false, slopeData29_single_false, slopeData30_single_false, slopeData31_single_false, slopeData32_single_false, slopeData33_single_false, slopeData34_single_false, slopeData35_single_false, slopeData36_single_false, slopeData37_single_false, slopeData38_single_false, slopeData39_single_false, slopeData40_single_false, slopeData41_single_false, slopeData42_single_false, slopeData43_single_false]
  decide +kernel

/-- Total enclosure of the normalized finite difference. -/
theorem slopeTotal_mixed_false : slopeBlocks .mixed false allVertexData = (⟨-1593923134167566988679453143002531247184044861196185583506206637685990466494961518461237523270526301116588785963941950905927940279542971052996789962, -902482234133696833271071158807842159799567719494729657733901162288390158391495496719778472716786997823544777613490901355519135745843505627480624070, true⟩ : GridInterval) := by
  simp only [allVertexData,slopeBlocks, slopeData0_mixed_false, slopeData1_mixed_false, slopeData2_mixed_false, slopeData3_mixed_false, slopeData4_mixed_false, slopeData5_mixed_false, slopeData6_mixed_false, slopeData7_mixed_false, slopeData8_mixed_false, slopeData9_mixed_false, slopeData10_mixed_false, slopeData11_mixed_false, slopeData12_mixed_false, slopeData13_mixed_false, slopeData14_mixed_false, slopeData15_mixed_false, slopeData16_mixed_false, slopeData17_mixed_false, slopeData18_mixed_false, slopeData19_mixed_false, slopeData20_mixed_false, slopeData21_mixed_false, slopeData22_mixed_false, slopeData23_mixed_false, slopeData24_mixed_false, slopeData25_mixed_false, slopeData26_mixed_false, slopeData27_mixed_false, slopeData28_mixed_false, slopeData29_mixed_false, slopeData30_mixed_false, slopeData31_mixed_false, slopeData32_mixed_false, slopeData33_mixed_false, slopeData34_mixed_false, slopeData35_mixed_false, slopeData36_mixed_false, slopeData37_mixed_false, slopeData38_mixed_false, slopeData39_mixed_false, slopeData40_mixed_false, slopeData41_mixed_false, slopeData42_mixed_false, slopeData43_mixed_false]
  decide +kernel


end QED.FourLoop.MuonTau
end
