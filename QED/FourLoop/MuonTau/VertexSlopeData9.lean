module

public import QED.FourLoop.MuonTau.VertexData9
public import QED.FourLoop.MuonTau.VertexSlopeBlocks

/-! Checked normalized mass-difference sums. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData9_Q_true : slopeBlock .Q true vertexData9 = (⟨248710449605585309692445820603923364634450148424735807069570503049025595892925608255050368627075976005849212630, 248710494859970066809911350518623270427286797350015608866208978664222153842165941055172607920001293005420511752, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData9_single_true : slopeBlock .single true vertexData9 = (⟨369418308752780384409524988543977693450094948904971607543646610667858778067295694389, 369418375971483169522403849879418076537995827196859219190065441728362978028336454296, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData9_mixed_true : slopeBlock .mixed true vertexData9 = (⟨30548038595073548737824095397387104141425383671122649181379919706987464554639, 30556118142581905667097849813832344421038764900168809168745143019809009811829, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData9_Q_false : slopeBlock .Q false vertexData9 = (⟨879299784473406139513619575969427952733742799413373902482716067520275277990797763306062519340707506497600958, 879764651883895068534508198640756114331993401604288236559041647885723579323975117671441185064015159447987537, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData9_single_false : slopeBlock .single false vertexData9 = (⟨1306024210186726510432345740194249527032325358002151727718992187768580824875717527, 1306714677907131885337598636965891230063266365138307481740476388347465310210652707, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData9_mixed_false : slopeBlock .mixed false vertexData9 = (⟨30548038595073548737824095397396039653658475287879446214659244009627807002964, 30564191485010237107416445092605465904875319210875319517722614610421659035462, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
