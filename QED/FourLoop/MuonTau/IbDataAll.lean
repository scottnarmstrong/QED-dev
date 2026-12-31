module

public import QED.FourLoop.MuonTau.IbData0
public import QED.FourLoop.MuonTau.IbData1
public import QED.FourLoop.MuonTau.IbData2
public import QED.FourLoop.MuonTau.IbData3
public import QED.FourLoop.MuonTau.IbData4
public import QED.FourLoop.MuonTau.IbData5
public import QED.FourLoop.MuonTau.IbData6
public import QED.FourLoop.MuonTau.IbData7
public import QED.FourLoop.MuonTau.IbData8
public import QED.FourLoop.MuonTau.IbData9
public import QED.FourLoop.MuonTau.IbData10
public import QED.FourLoop.MuonTau.IbData11
public import QED.FourLoop.MuonTau.IbData12
public import QED.FourLoop.MuonTau.IbData13
public import QED.FourLoop.MuonTau.IbData14
public import QED.FourLoop.MuonTau.IbData15
public import QED.FourLoop.MuonTau.IbData16
public import QED.FourLoop.MuonTau.IbData17
public import QED.FourLoop.MuonTau.IbData18
public import QED.FourLoop.MuonTau.IbData19
public import QED.FourLoop.MuonTau.IbData20
public import QED.FourLoop.MuonTau.IbData21
public import QED.FourLoop.MuonTau.IbData22
public import QED.FourLoop.MuonTau.IbData23
public import QED.FourLoop.MuonTau.IbData24
public import QED.FourLoop.MuonTau.IbData25
public import QED.FourLoop.MuonTau.IbData26
public import QED.FourLoop.MuonTau.IbData27
public import QED.FourLoop.MuonTau.IbData28
public import QED.FourLoop.MuonTau.IbData29
public import QED.FourLoop.MuonTau.IbData30
public import QED.FourLoop.MuonTau.IbData31
public import QED.FourLoop.MuonTau.IbData32
public import QED.FourLoop.MuonTau.IbData33
public import QED.FourLoop.MuonTau.IbData34
public import QED.FourLoop.MuonTau.IbData35
public import QED.FourLoop.MuonTau.IbData36
public import QED.FourLoop.MuonTau.IbData37
public import QED.FourLoop.MuonTau.IbData38
public import QED.FourLoop.MuonTau.IbData39
public import QED.FourLoop.MuonTau.IbData40
public import QED.FourLoop.MuonTau.IbData41
public import QED.FourLoop.MuonTau.IbData42
public import QED.FourLoop.MuonTau.IbData43

/-! Complete checked quadrature data for group I(b). -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- The complete sequence of checked outer blocks. -/
def ibAllData : List (List IbNodeData) := [ibData0, ibData1, ibData2, ibData3, ibData4, ibData5, ibData6, ibData7, ibData8, ibData9, ibData10, ibData11, ibData12, ibData13, ibData14, ibData15, ibData16, ibData17, ibData18, ibData19, ibData20, ibData21, ibData22, ibData23, ibData24, ibData25, ibData26, ibData27, ibData28, ibData29, ibData30, ibData31, ibData32, ibData33, ibData34, ibData35, ibData36, ibData37, ibData38, ibData39, ibData40, ibData41, ibData42, ibData43]

/-- The entire sequence is consecutive and has verified inputs. -/
theorem ibAllData_valid : ibBlocksValid (-638) ibAllData := by
  unfold ibAllData
  exact ⟨ibData0_valid, ibData0_indices, ibData1_valid, ibData1_indices, ibData2_valid, ibData2_indices, ibData3_valid, ibData3_indices, ibData4_valid, ibData4_indices, ibData5_valid, ibData5_indices, ibData6_valid, ibData6_indices, ibData7_valid, ibData7_indices, ibData8_valid, ibData8_indices, ibData9_valid, ibData9_indices, ibData10_valid, ibData10_indices, ibData11_valid, ibData11_indices, ibData12_valid, ibData12_indices, ibData13_valid, ibData13_indices, ibData14_valid, ibData14_indices, ibData15_valid, ibData15_indices, ibData16_valid, ibData16_indices, ibData17_valid, ibData17_indices, ibData18_valid, ibData18_indices, ibData19_valid, ibData19_indices, ibData20_valid, ibData20_indices, ibData21_valid, ibData21_indices, ibData22_valid, ibData22_indices, ibData23_valid, ibData23_indices, ibData24_valid, ibData24_indices, ibData25_valid, ibData25_indices, ibData26_valid, ibData26_indices, ibData27_valid, ibData27_indices, ibData28_valid, ibData28_indices, ibData29_valid, ibData29_indices, ibData30_valid, ibData30_indices, ibData31_valid, ibData31_indices, ibData32_valid, ibData32_indices, ibData33_valid, ibData33_indices, ibData34_valid, ibData34_indices, ibData35_valid, ibData35_indices, ibData36_valid, ibData36_indices, ibData37_valid, ibData37_indices, ibData38_valid, ibData38_indices, ibData39_valid, ibData39_indices, ibData40_valid, ibData40_indices, ibData41_valid, ibData41_indices, ibData42_valid, ibData42_indices, ibData43_valid, ibData43_indices, trivial⟩

/-- The complete outer grid has exactly 1387 nodes. -/
theorem ibAllData_length : ibBlocksLength ibAllData = 1387 := by decide +kernel

/-- Exact accumulated interval for one projected quadrature sum. -/
theorem ibTotal_false_muon : ibBlocks false .muon ibAllData = (⟨22848958550239418820231709586869737077632932716863099935729600616864107527909732348883311499350969605431984157793936462982028682990682008097245320986, 22848958550239418820329656308927430638431623397739208252620929016394251682484862747019060125692731690529040331209435754889699618561564587407121341747, true⟩ : GridInterval) := by
  simp only [ibAllData, ibBlocks, ibData0_false_muon, ibData1_false_muon, ibData2_false_muon, ibData3_false_muon, ibData4_false_muon, ibData5_false_muon, ibData6_false_muon, ibData7_false_muon, ibData8_false_muon, ibData9_false_muon, ibData10_false_muon, ibData11_false_muon, ibData12_false_muon, ibData13_false_muon, ibData14_false_muon, ibData15_false_muon, ibData16_false_muon, ibData17_false_muon, ibData18_false_muon, ibData19_false_muon, ibData20_false_muon, ibData21_false_muon, ibData22_false_muon, ibData23_false_muon, ibData24_false_muon, ibData25_false_muon, ibData26_false_muon, ibData27_false_muon, ibData28_false_muon, ibData29_false_muon, ibData30_false_muon, ibData31_false_muon, ibData32_false_muon, ibData33_false_muon, ibData34_false_muon, ibData35_false_muon, ibData36_false_muon, ibData37_false_muon, ibData38_false_muon, ibData39_false_muon, ibData40_false_muon, ibData41_false_muon, ibData42_false_muon, ibData43_false_muon]
  decide +kernel

/-- Exact accumulated interval for one projected quadrature sum. -/
theorem ibTotal_false_tau : ibBlocks false .tau ibAllData = (⟨80825245164361142504837985686523255944353340266888473966111997776463246335875187962815922761042889358637057038125180836960240744806330678477115544, 80825245164361142505352362319250124422782985826898101204303005811935113956290933489329303629421363242235011526903084060748297767746321051113351339, true⟩ : GridInterval) := by
  simp only [ibAllData, ibBlocks, ibData0_false_tau, ibData1_false_tau, ibData2_false_tau, ibData3_false_tau, ibData4_false_tau, ibData5_false_tau, ibData6_false_tau, ibData7_false_tau, ibData8_false_tau, ibData9_false_tau, ibData10_false_tau, ibData11_false_tau, ibData12_false_tau, ibData13_false_tau, ibData14_false_tau, ibData15_false_tau, ibData16_false_tau, ibData17_false_tau, ibData18_false_tau, ibData19_false_tau, ibData20_false_tau, ibData21_false_tau, ibData22_false_tau, ibData23_false_tau, ibData24_false_tau, ibData25_false_tau, ibData26_false_tau, ibData27_false_tau, ibData28_false_tau, ibData29_false_tau, ibData30_false_tau, ibData31_false_tau, ibData32_false_tau, ibData33_false_tau, ibData34_false_tau, ibData35_false_tau, ibData36_false_tau, ibData37_false_tau, ibData38_false_tau, ibData39_false_tau, ibData40_false_tau, ibData41_false_tau, ibData42_false_tau, ibData43_false_tau]
  decide +kernel

/-- Exact accumulated interval for one projected quadrature sum. -/
theorem ibTotal_false_mixed : ibBlocks false .mixed ibAllData = (⟨18901279219679867383110882009225141980897622517638293994921211582034530210799854379421628314653551770530485117685441029997512953198441662589725, 18901279219679867383129660594204772591300260731488490658238052202172100407522527131711763795183432768818209694952383960957763611037025505593878, true⟩ : GridInterval) := by
  simp only [ibAllData, ibBlocks, ibData0_false_mixed, ibData1_false_mixed, ibData2_false_mixed, ibData3_false_mixed, ibData4_false_mixed, ibData5_false_mixed, ibData6_false_mixed, ibData7_false_mixed, ibData8_false_mixed, ibData9_false_mixed, ibData10_false_mixed, ibData11_false_mixed, ibData12_false_mixed, ibData13_false_mixed, ibData14_false_mixed, ibData15_false_mixed, ibData16_false_mixed, ibData17_false_mixed, ibData18_false_mixed, ibData19_false_mixed, ibData20_false_mixed, ibData21_false_mixed, ibData22_false_mixed, ibData23_false_mixed, ibData24_false_mixed, ibData25_false_mixed, ibData26_false_mixed, ibData27_false_mixed, ibData28_false_mixed, ibData29_false_mixed, ibData30_false_mixed, ibData31_false_mixed, ibData32_false_mixed, ibData33_false_mixed, ibData34_false_mixed, ibData35_false_mixed, ibData36_false_mixed, ibData37_false_mixed, ibData38_false_mixed, ibData39_false_mixed, ibData40_false_mixed, ibData41_false_mixed, ibData42_false_mixed, ibData43_false_mixed]
  decide +kernel

/-- Exact accumulated interval for one projected quadrature sum. -/
theorem ibTotal_true_muon : ibBlocks true .muon ibAllData = (⟨22848960628060811327804455342249233190562580199032659190821184344827187014552938897836682935430669131554784328690946164186821625739389866875860631382, 22848960628060811327902402072451923761256480799906583461287583114693259975412519548315267406906612642725945905491606883599007594626078891583703836454, true⟩ : GridInterval) := by
  simp only [ibAllData, ibBlocks, ibData0_true_muon, ibData1_true_muon, ibData2_true_muon, ibData3_true_muon, ibData4_true_muon, ibData5_true_muon, ibData6_true_muon, ibData7_true_muon, ibData8_true_muon, ibData9_true_muon, ibData10_true_muon, ibData11_true_muon, ibData12_true_muon, ibData13_true_muon, ibData14_true_muon, ibData15_true_muon, ibData16_true_muon, ibData17_true_muon, ibData18_true_muon, ibData19_true_muon, ibData20_true_muon, ibData21_true_muon, ibData22_true_muon, ibData23_true_muon, ibData24_true_muon, ibData25_true_muon, ibData26_true_muon, ibData27_true_muon, ibData28_true_muon, ibData29_true_muon, ibData30_true_muon, ibData31_true_muon, ibData32_true_muon, ibData33_true_muon, ibData34_true_muon, ibData35_true_muon, ibData36_true_muon, ibData37_true_muon, ibData38_true_muon, ibData39_true_muon, ibData40_true_muon, ibData41_true_muon, ibData42_true_muon, ibData43_true_muon]
  decide +kernel

/-- Exact accumulated interval for one projected quadrature sum. -/
theorem ibTotal_true_tau : ibBlocks true .tau ibAllData = (⟨80846607564016709490486018993948085842912716568284172888505655002858316347222181495908189382093427723075173686302849149921897534616643556074745946, 80846607564016709491000523706741674680345034867880344197194424855024534713056746197679349437102412345077423750987274094804139293559784298857410657, true⟩ : GridInterval) := by
  simp only [ibAllData, ibBlocks, ibData0_true_tau, ibData1_true_tau, ibData2_true_tau, ibData3_true_tau, ibData4_true_tau, ibData5_true_tau, ibData6_true_tau, ibData7_true_tau, ibData8_true_tau, ibData9_true_tau, ibData10_true_tau, ibData11_true_tau, ibData12_true_tau, ibData13_true_tau, ibData14_true_tau, ibData15_true_tau, ibData16_true_tau, ibData17_true_tau, ibData18_true_tau, ibData19_true_tau, ibData20_true_tau, ibData21_true_tau, ibData22_true_tau, ibData23_true_tau, ibData24_true_tau, ibData25_true_tau, ibData26_true_tau, ibData27_true_tau, ibData28_true_tau, ibData29_true_tau, ibData30_true_tau, ibData31_true_tau, ibData32_true_tau, ibData33_true_tau, ibData34_true_tau, ibData35_true_tau, ibData36_true_tau, ibData37_true_tau, ibData38_true_tau, ibData39_true_tau, ibData40_true_tau, ibData41_true_tau, ibData42_true_tau, ibData43_true_tau]
  decide +kernel

/-- Exact accumulated interval for one projected quadrature sum. -/
theorem ibTotal_true_mixed : ibBlocks true .mixed ibAllData = (⟨18906263581798921750923006043227020073646929605476848913516043282506320933146847351016989779754293779034082459203091678811193676712535175382333, 18906263581798921750941789408990512850463283434443388246395316708310834995296774681426735828489248823810649576361141335779757236764222644330624, true⟩ : GridInterval) := by
  simp only [ibAllData, ibBlocks, ibData0_true_mixed, ibData1_true_mixed, ibData2_true_mixed, ibData3_true_mixed, ibData4_true_mixed, ibData5_true_mixed, ibData6_true_mixed, ibData7_true_mixed, ibData8_true_mixed, ibData9_true_mixed, ibData10_true_mixed, ibData11_true_mixed, ibData12_true_mixed, ibData13_true_mixed, ibData14_true_mixed, ibData15_true_mixed, ibData16_true_mixed, ibData17_true_mixed, ibData18_true_mixed, ibData19_true_mixed, ibData20_true_mixed, ibData21_true_mixed, ibData22_true_mixed, ibData23_true_mixed, ibData24_true_mixed, ibData25_true_mixed, ibData26_true_mixed, ibData27_true_mixed, ibData28_true_mixed, ibData29_true_mixed, ibData30_true_mixed, ibData31_true_mixed, ibData32_true_mixed, ibData33_true_mixed, ibData34_true_mixed, ibData35_true_mixed, ibData36_true_mixed, ibData37_true_mixed, ibData38_true_mixed, ibData39_true_mixed, ibData40_true_mixed, ibData41_true_mixed, ibData42_true_mixed, ibData43_true_mixed]
  decide +kernel


end QED.FourLoop.MuonTau
end
