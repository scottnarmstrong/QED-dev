module

public import QED.FourLoop.MuonTau.VertexSums0
public import QED.FourLoop.MuonTau.VertexSums1
public import QED.FourLoop.MuonTau.VertexSums2
public import QED.FourLoop.MuonTau.VertexSums3
public import QED.FourLoop.MuonTau.VertexSums4
public import QED.FourLoop.MuonTau.VertexSums5
public import QED.FourLoop.MuonTau.VertexSums6
public import QED.FourLoop.MuonTau.VertexSums7
public import QED.FourLoop.MuonTau.VertexSums8
public import QED.FourLoop.MuonTau.VertexSums9
public import QED.FourLoop.MuonTau.VertexSums10
public import QED.FourLoop.MuonTau.VertexSums11
public import QED.FourLoop.MuonTau.VertexSums12
public import QED.FourLoop.MuonTau.VertexSums13
public import QED.FourLoop.MuonTau.VertexSums14
public import QED.FourLoop.MuonTau.VertexSums15
public import QED.FourLoop.MuonTau.VertexSums16
public import QED.FourLoop.MuonTau.VertexSums17
public import QED.FourLoop.MuonTau.VertexSums18
public import QED.FourLoop.MuonTau.VertexSums19
public import QED.FourLoop.MuonTau.VertexSums20
public import QED.FourLoop.MuonTau.VertexSums21
public import QED.FourLoop.MuonTau.VertexSums22
public import QED.FourLoop.MuonTau.VertexSums23
public import QED.FourLoop.MuonTau.VertexSums24
public import QED.FourLoop.MuonTau.VertexSums25
public import QED.FourLoop.MuonTau.VertexSums26
public import QED.FourLoop.MuonTau.VertexSums27
public import QED.FourLoop.MuonTau.VertexSums28
public import QED.FourLoop.MuonTau.VertexSums29
public import QED.FourLoop.MuonTau.VertexSums30
public import QED.FourLoop.MuonTau.VertexSums31
public import QED.FourLoop.MuonTau.VertexSums32
public import QED.FourLoop.MuonTau.VertexSums33
public import QED.FourLoop.MuonTau.VertexSums34
public import QED.FourLoop.MuonTau.VertexSums35
public import QED.FourLoop.MuonTau.VertexSums36
public import QED.FourLoop.MuonTau.VertexSums37
public import QED.FourLoop.MuonTau.VertexSums38
public import QED.FourLoop.MuonTau.VertexSums39
public import QED.FourLoop.MuonTau.VertexSums40
public import QED.FourLoop.MuonTau.VertexSums41
public import QED.FourLoop.MuonTau.VertexSums42
public import QED.FourLoop.MuonTau.VertexSums43

/-! The checked finite signed sums at both corners. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- All outer vertex blocks in increasing grid order. -/
def allVertexData : List (List VertexNodeData) := [vertexData0, vertexData1, vertexData2, vertexData3, vertexData4, vertexData5, vertexData6, vertexData7, vertexData8, vertexData9, vertexData10, vertexData11, vertexData12, vertexData13, vertexData14, vertexData15, vertexData16, vertexData17, vertexData18, vertexData19, vertexData20, vertexData21, vertexData22, vertexData23, vertexData24, vertexData25, vertexData26, vertexData27, vertexData28, vertexData29, vertexData30, vertexData31, vertexData32, vertexData33, vertexData34, vertexData35, vertexData36, vertexData37, vertexData38, vertexData39, vertexData40, vertexData41, vertexData42, vertexData43]

/-- All nodes have verified inputs and consecutive indices. -/
theorem allVertexData_valid : vertexBlocksValid (-638) allVertexData := by
  unfold allVertexData
  exact ⟨vertexData0_valid, vertexData0_indices, vertexData1_valid, vertexData1_indices, vertexData2_valid, vertexData2_indices, vertexData3_valid, vertexData3_indices, vertexData4_valid, vertexData4_indices, vertexData5_valid, vertexData5_indices, vertexData6_valid, vertexData6_indices, vertexData7_valid, vertexData7_indices, vertexData8_valid, vertexData8_indices, vertexData9_valid, vertexData9_indices, vertexData10_valid, vertexData10_indices, vertexData11_valid, vertexData11_indices, vertexData12_valid, vertexData12_indices, vertexData13_valid, vertexData13_indices, vertexData14_valid, vertexData14_indices, vertexData15_valid, vertexData15_indices, vertexData16_valid, vertexData16_indices, vertexData17_valid, vertexData17_indices, vertexData18_valid, vertexData18_indices, vertexData19_valid, vertexData19_indices, vertexData20_valid, vertexData20_indices, vertexData21_valid, vertexData21_indices, vertexData22_valid, vertexData22_indices, vertexData23_valid, vertexData23_indices, vertexData24_valid, vertexData24_indices, vertexData25_valid, vertexData25_indices, vertexData26_valid, vertexData26_indices, vertexData27_valid, vertexData27_indices, vertexData28_valid, vertexData28_indices, vertexData29_valid, vertexData29_indices, vertexData30_valid, vertexData30_indices, vertexData31_valid, vertexData31_indices, vertexData32_valid, vertexData32_indices, vertexData33_valid, vertexData33_indices, vertexData34_valid, vertexData34_indices, vertexData35_valid, vertexData35_indices, vertexData36_valid, vertexData36_indices, vertexData37_valid, vertexData37_indices, vertexData38_valid, vertexData38_indices, vertexData39_valid, vertexData39_indices, vertexData40_valid, vertexData40_indices, vertexData41_valid, vertexData41_indices, vertexData42_valid, vertexData42_indices, vertexData43_valid, vertexData43_indices, trivial⟩

/-- This is the full outer grid. -/
theorem allVertexData_length : vertexBlocksLength allVertexData = 1387 := by decide +kernel

/-- Accumulated interval sum of this vertex column. -/
theorem vertexTotal_false_aMu : vertexBlocks false .aMu allVertexData = (⟨-1159111866127011677628128381718092635231878156637977748112671198036895508649052088512928362830025997342650388716619773646668886167985047321144355200845, -1159111866127011578672868390069948050960427068553938454589185759652529407494209221958163509421457421522484829536702878626816731624561888154815855693420, true⟩ : GridInterval) := by
  simp only [allVertexData, vertexBlocks, vertexData0_false_aMu, vertexData1_false_aMu, vertexData2_false_aMu, vertexData3_false_aMu, vertexData4_false_aMu, vertexData5_false_aMu, vertexData6_false_aMu, vertexData7_false_aMu, vertexData8_false_aMu, vertexData9_false_aMu, vertexData10_false_aMu, vertexData11_false_aMu, vertexData12_false_aMu, vertexData13_false_aMu, vertexData14_false_aMu, vertexData15_false_aMu, vertexData16_false_aMu, vertexData17_false_aMu, vertexData18_false_aMu, vertexData19_false_aMu, vertexData20_false_aMu, vertexData21_false_aMu, vertexData22_false_aMu, vertexData23_false_aMu, vertexData24_false_aMu, vertexData25_false_aMu, vertexData26_false_aMu, vertexData27_false_aMu, vertexData28_false_aMu, vertexData29_false_aMu, vertexData30_false_aMu, vertexData31_false_aMu, vertexData32_false_aMu, vertexData33_false_aMu, vertexData34_false_aMu, vertexData35_false_aMu, vertexData36_false_aMu, vertexData37_false_aMu, vertexData38_false_aMu, vertexData39_false_aMu, vertexData40_false_aMu, vertexData41_false_aMu, vertexData42_false_aMu, vertexData43_false_aMu]
  decide +kernel

/-- Accumulated interval sum of this vertex column. -/
theorem vertexTotal_false_aTau : vertexBlocks false .aTau allVertexData = (⟨-6122025212710404061087579892443798567088161659039444794191813058097666719461641094188083964509314887061193861060421379168811186604510602057517676301, -6122025212710403379467202519642171672513312516239040222756686425479339994196997783999995307776259012761620754734475036297782563184411041851954716720, true⟩ : GridInterval) := by
  simp only [allVertexData, vertexBlocks, vertexData0_false_aTau, vertexData1_false_aTau, vertexData2_false_aTau, vertexData3_false_aTau, vertexData4_false_aTau, vertexData5_false_aTau, vertexData6_false_aTau, vertexData7_false_aTau, vertexData8_false_aTau, vertexData9_false_aTau, vertexData10_false_aTau, vertexData11_false_aTau, vertexData12_false_aTau, vertexData13_false_aTau, vertexData14_false_aTau, vertexData15_false_aTau, vertexData16_false_aTau, vertexData17_false_aTau, vertexData18_false_aTau, vertexData19_false_aTau, vertexData20_false_aTau, vertexData21_false_aTau, vertexData22_false_aTau, vertexData23_false_aTau, vertexData24_false_aTau, vertexData25_false_aTau, vertexData26_false_aTau, vertexData27_false_aTau, vertexData28_false_aTau, vertexData29_false_aTau, vertexData30_false_aTau, vertexData31_false_aTau, vertexData32_false_aTau, vertexData33_false_aTau, vertexData34_false_aTau, vertexData35_false_aTau, vertexData36_false_aTau, vertexData37_false_aTau, vertexData38_false_aTau, vertexData39_false_aTau, vertexData40_false_aTau, vertexData41_false_aTau, vertexData42_false_aTau, vertexData43_false_aTau]
  decide +kernel

/-- Accumulated interval sum of this vertex column. -/
theorem vertexTotal_false_cMu : vertexBlocks false .cMu allVertexData = (⟨-1275099205929817223347722959184915949421922073825521241534115546434435832683362726540706071738820643632284530577016443895988071953232773304596346300241, -1275099205929816214926611720269006740751293031121683269379826015377577468941478108734106920039381505220421919876340473967908022628657347383424588913057, true⟩ : GridInterval) := by
  simp only [allVertexData, vertexBlocks, vertexData0_false_cMu, vertexData1_false_cMu, vertexData2_false_cMu, vertexData3_false_cMu, vertexData4_false_cMu, vertexData5_false_cMu, vertexData6_false_cMu, vertexData7_false_cMu, vertexData8_false_cMu, vertexData9_false_cMu, vertexData10_false_cMu, vertexData11_false_cMu, vertexData12_false_cMu, vertexData13_false_cMu, vertexData14_false_cMu, vertexData15_false_cMu, vertexData16_false_cMu, vertexData17_false_cMu, vertexData18_false_cMu, vertexData19_false_cMu, vertexData20_false_cMu, vertexData21_false_cMu, vertexData22_false_cMu, vertexData23_false_cMu, vertexData24_false_cMu, vertexData25_false_cMu, vertexData26_false_cMu, vertexData27_false_cMu, vertexData28_false_cMu, vertexData29_false_cMu, vertexData30_false_cMu, vertexData31_false_cMu, vertexData32_false_cMu, vertexData33_false_cMu, vertexData34_false_cMu, vertexData35_false_cMu, vertexData36_false_cMu, vertexData37_false_cMu, vertexData38_false_cMu, vertexData39_false_cMu, vertexData40_false_cMu, vertexData41_false_cMu, vertexData42_false_cMu, vertexData43_false_cMu]
  decide +kernel

/-- Accumulated interval sum of this vertex column. -/
theorem vertexTotal_false_cTau : vertexBlocks false .cTau allVertexData = (⟨-9621292190042229806596367335905265511294659556377530278795034264525739638317921123019595188873178618592573549151323748630902875957241500569948106335, -9621292190041619565462527107730526927556848703971515170956440398178474626088906681311852195820230354026817518046427708254535096415086647031021646790, true⟩ : GridInterval) := by
  simp only [allVertexData, vertexBlocks, vertexData0_false_cTau, vertexData1_false_cTau, vertexData2_false_cTau, vertexData3_false_cTau, vertexData4_false_cTau, vertexData5_false_cTau, vertexData6_false_cTau, vertexData7_false_cTau, vertexData8_false_cTau, vertexData9_false_cTau, vertexData10_false_cTau, vertexData11_false_cTau, vertexData12_false_cTau, vertexData13_false_cTau, vertexData14_false_cTau, vertexData15_false_cTau, vertexData16_false_cTau, vertexData17_false_cTau, vertexData18_false_cTau, vertexData19_false_cTau, vertexData20_false_cTau, vertexData21_false_cTau, vertexData22_false_cTau, vertexData23_false_cTau, vertexData24_false_cTau, vertexData25_false_cTau, vertexData26_false_cTau, vertexData27_false_cTau, vertexData28_false_cTau, vertexData29_false_cTau, vertexData30_false_cTau, vertexData31_false_cTau, vertexData32_false_cTau, vertexData33_false_cTau, vertexData34_false_cTau, vertexData35_false_cTau, vertexData36_false_cTau, vertexData37_false_cTau, vertexData38_false_cTau, vertexData39_false_cTau, vertexData40_false_cTau, vertexData41_false_cTau, vertexData42_false_cTau, vertexData43_false_cTau]
  decide +kernel

/-- Accumulated interval sum of this vertex column. -/
theorem vertexTotal_false_cMixed : vertexBlocks false .cMixed allVertexData = (⟨-1593189988641623489983157135521819109697254393383985076078207068290149278585772591961704448146825196732531539543944636949667163620752124226290310983, -1593189988641619743830331367413510854641406207158424636506221255169624161339600293393674006337045429185208223405742256019465803461187663604567166735, true⟩ : GridInterval) := by
  simp only [allVertexData, vertexBlocks, vertexData0_false_cMixed, vertexData1_false_cMixed, vertexData2_false_cMixed, vertexData3_false_cMixed, vertexData4_false_cMixed, vertexData5_false_cMixed, vertexData6_false_cMixed, vertexData7_false_cMixed, vertexData8_false_cMixed, vertexData9_false_cMixed, vertexData10_false_cMixed, vertexData11_false_cMixed, vertexData12_false_cMixed, vertexData13_false_cMixed, vertexData14_false_cMixed, vertexData15_false_cMixed, vertexData16_false_cMixed, vertexData17_false_cMixed, vertexData18_false_cMixed, vertexData19_false_cMixed, vertexData20_false_cMixed, vertexData21_false_cMixed, vertexData22_false_cMixed, vertexData23_false_cMixed, vertexData24_false_cMixed, vertexData25_false_cMixed, vertexData26_false_cMixed, vertexData27_false_cMixed, vertexData28_false_cMixed, vertexData29_false_cMixed, vertexData30_false_cMixed, vertexData31_false_cMixed, vertexData32_false_cMixed, vertexData33_false_cMixed, vertexData34_false_cMixed, vertexData35_false_cMixed, vertexData36_false_cMixed, vertexData37_false_cMixed, vertexData38_false_cMixed, vertexData39_false_cMixed, vertexData40_false_cMixed, vertexData41_false_cMixed, vertexData42_false_cMixed, vertexData43_false_cMixed]
  decide +kernel

/-- Accumulated interval sum of this vertex column. -/
theorem vertexTotal_true_aMu : vertexBlocks true .aMu allVertexData = (⟨-1159111962353194879402428200583928831643013572259981196243539664545677665916272635811581860559989392327994123400173452229957089371619329478827103565281, -1159111962353194780447159244234610901824117565117632597852328537489981381154893227715112891453406981976601591222139998379143624112457094097433520593719, true⟩ : GridInterval) := by
  simp only [allVertexData, vertexBlocks, vertexData0_true_aMu, vertexData1_true_aMu, vertexData2_true_aMu, vertexData3_true_aMu, vertexData4_true_aMu, vertexData5_true_aMu, vertexData6_true_aMu, vertexData7_true_aMu, vertexData8_true_aMu, vertexData9_true_aMu, vertexData10_true_aMu, vertexData11_true_aMu, vertexData12_true_aMu, vertexData13_true_aMu, vertexData14_true_aMu, vertexData15_true_aMu, vertexData16_true_aMu, vertexData17_true_aMu, vertexData18_true_aMu, vertexData19_true_aMu, vertexData20_true_aMu, vertexData21_true_aMu, vertexData22_true_aMu, vertexData23_true_aMu, vertexData24_true_aMu, vertexData25_true_aMu, vertexData26_true_aMu, vertexData27_true_aMu, vertexData28_true_aMu, vertexData29_true_aMu, vertexData30_true_aMu, vertexData31_true_aMu, vertexData32_true_aMu, vertexData33_true_aMu, vertexData34_true_aMu, vertexData35_true_aMu, vertexData36_true_aMu, vertexData37_true_aMu, vertexData38_true_aMu, vertexData39_true_aMu, vertexData40_true_aMu, vertexData41_true_aMu, vertexData42_true_aMu, vertexData43_true_aMu]
  decide +kernel

/-- Accumulated interval sum of this vertex column. -/
theorem vertexTotal_true_aTau : vertexBlocks true .aTau allVertexData = (⟨-6123548511604455943603037168885968679835995696744343372336833170900963020164948554088931278696704707069629499647568340490700176081206265640079425726, -6123548511604455261885766014853132441058233779859332484252905751841173888212962948473194440019228368811313199917880663759686068287871461916703036487, true⟩ : GridInterval) := by
  simp only [allVertexData, vertexBlocks, vertexData0_true_aTau, vertexData1_true_aTau, vertexData2_true_aTau, vertexData3_true_aTau, vertexData4_true_aTau, vertexData5_true_aTau, vertexData6_true_aTau, vertexData7_true_aTau, vertexData8_true_aTau, vertexData9_true_aTau, vertexData10_true_aTau, vertexData11_true_aTau, vertexData12_true_aTau, vertexData13_true_aTau, vertexData14_true_aTau, vertexData15_true_aTau, vertexData16_true_aTau, vertexData17_true_aTau, vertexData18_true_aTau, vertexData19_true_aTau, vertexData20_true_aTau, vertexData21_true_aTau, vertexData22_true_aTau, vertexData23_true_aTau, vertexData24_true_aTau, vertexData25_true_aTau, vertexData26_true_aTau, vertexData27_true_aTau, vertexData28_true_aTau, vertexData29_true_aTau, vertexData30_true_aTau, vertexData31_true_aTau, vertexData32_true_aTau, vertexData33_true_aTau, vertexData34_true_aTau, vertexData35_true_aTau, vertexData36_true_aTau, vertexData37_true_aTau, vertexData38_true_aTau, vertexData39_true_aTau, vertexData40_true_aTau, vertexData41_true_aTau, vertexData42_true_aTau, vertexData43_true_aTau]
  decide +kernel

/-- Accumulated interval sum of this vertex column. -/
theorem vertexTotal_true_cMu : vertexBlocks true .cMu allVertexData = (⟨-1275099303198713527201003201695245799946440931183272145574188820973260634364167006278358321927680258354586515376196104660568341989531431513825852242717, -1275099303198712518779866555052570853410145992714243786193261868414177219167751342413557577167873920667385222970169015822112948873625101342114742145142, true⟩ : GridInterval) := by
  simp only [allVertexData, vertexBlocks, vertexData0_true_cMu, vertexData1_true_cMu, vertexData2_true_cMu, vertexData3_true_cMu, vertexData4_true_cMu, vertexData5_true_cMu, vertexData6_true_cMu, vertexData7_true_cMu, vertexData8_true_cMu, vertexData9_true_cMu, vertexData10_true_cMu, vertexData11_true_cMu, vertexData12_true_cMu, vertexData13_true_cMu, vertexData14_true_cMu, vertexData15_true_cMu, vertexData16_true_cMu, vertexData17_true_cMu, vertexData18_true_cMu, vertexData19_true_cMu, vertexData20_true_cMu, vertexData21_true_cMu, vertexData22_true_cMu, vertexData23_true_cMu, vertexData24_true_cMu, vertexData25_true_cMu, vertexData26_true_cMu, vertexData27_true_cMu, vertexData28_true_cMu, vertexData29_true_cMu, vertexData30_true_cMu, vertexData31_true_cMu, vertexData32_true_cMu, vertexData33_true_cMu, vertexData34_true_cMu, vertexData35_true_cMu, vertexData36_true_cMu, vertexData37_true_cMu, vertexData38_true_cMu, vertexData39_true_cMu, vertexData40_true_cMu, vertexData41_true_cMu, vertexData42_true_cMu, vertexData43_true_cMu]
  decide +kernel

/-- Accumulated interval sum of this vertex column. -/
theorem vertexTotal_true_cTau : vertexBlocks true .cTau allVertexData = (⟨-9623548725494194336753159153188798386056101883801770358721776547052937528724614485083562965125952034124476411008722564046436029495352687090797441188, -9623548725493584088858361584610643024658192819057477767311994292477098679286219417535048152574715453024601008412292377100838277087810357769433833069, true⟩ : GridInterval) := by
  simp only [allVertexData, vertexBlocks, vertexData0_true_cTau, vertexData1_true_cTau, vertexData2_true_cTau, vertexData3_true_cTau, vertexData4_true_cTau, vertexData5_true_cTau, vertexData6_true_cTau, vertexData7_true_cTau, vertexData8_true_cTau, vertexData9_true_cTau, vertexData10_true_cTau, vertexData11_true_cTau, vertexData12_true_cTau, vertexData13_true_cTau, vertexData14_true_cTau, vertexData15_true_cTau, vertexData16_true_cTau, vertexData17_true_cTau, vertexData18_true_cTau, vertexData19_true_cTau, vertexData20_true_cTau, vertexData21_true_cTau, vertexData22_true_cTau, vertexData23_true_cTau, vertexData24_true_cTau, vertexData25_true_cTau, vertexData26_true_cTau, vertexData27_true_cTau, vertexData28_true_cTau, vertexData29_true_cTau, vertexData30_true_cTau, vertexData31_true_cTau, vertexData32_true_cTau, vertexData33_true_cTau, vertexData34_true_cTau, vertexData35_true_cTau, vertexData36_true_cTau, vertexData37_true_cTau, vertexData38_true_cTau, vertexData39_true_cTau, vertexData40_true_cTau, vertexData41_true_cTau, vertexData42_true_cTau, vertexData43_true_cTau]
  decide +kernel

/-- Accumulated interval sum of this vertex column. -/
theorem vertexTotal_true_cMixed : vertexBlocks true .cMixed allVertexData = (⟨-1593501964241418668202201744558788756396375715804627564025128836788592778218953159999372552346637740021770458473131782957019805577702477615526116847, -1593501964241414921970875513851306274462461111029345665521041078440835007269844090048910357128406744958368256524175487504891932722977866087235116978, true⟩ : GridInterval) := by
  simp only [allVertexData, vertexBlocks, vertexData0_true_cMixed, vertexData1_true_cMixed, vertexData2_true_cMixed, vertexData3_true_cMixed, vertexData4_true_cMixed, vertexData5_true_cMixed, vertexData6_true_cMixed, vertexData7_true_cMixed, vertexData8_true_cMixed, vertexData9_true_cMixed, vertexData10_true_cMixed, vertexData11_true_cMixed, vertexData12_true_cMixed, vertexData13_true_cMixed, vertexData14_true_cMixed, vertexData15_true_cMixed, vertexData16_true_cMixed, vertexData17_true_cMixed, vertexData18_true_cMixed, vertexData19_true_cMixed, vertexData20_true_cMixed, vertexData21_true_cMixed, vertexData22_true_cMixed, vertexData23_true_cMixed, vertexData24_true_cMixed, vertexData25_true_cMixed, vertexData26_true_cMixed, vertexData27_true_cMixed, vertexData28_true_cMixed, vertexData29_true_cMixed, vertexData30_true_cMixed, vertexData31_true_cMixed, vertexData32_true_cMixed, vertexData33_true_cMixed, vertexData34_true_cMixed, vertexData35_true_cMixed, vertexData36_true_cMixed, vertexData37_true_cMixed, vertexData38_true_cMixed, vertexData39_true_cMixed, vertexData40_true_cMixed, vertexData41_true_cMixed, vertexData42_true_cMixed, vertexData43_true_cMixed]
  decide +kernel


end QED.FourLoop.MuonTau
end
