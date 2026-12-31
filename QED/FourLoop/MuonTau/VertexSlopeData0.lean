module

public import QED.FourLoop.MuonTau.VertexData0
public import QED.FourLoop.MuonTau.VertexSlopeBlocks

/-! Checked normalized mass-difference sums. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData0_Q_true : slopeBlock .Q true vertexData0 = (⟨-103551879924011838343283606911248711984873645215344293318407824791771883073624679873434067252211021463627797125185431195935435148, 103551879924011838343283606911248711984873645215344195064021793181894524418071935680983684880936173322696941905062311758147458903, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData0_single_true : slopeBlock .single true vertexData0 = (⟨-1629767468665424405903799089338387764687991105781329266591149801179250356278666, 1629767468665424405903799089338387764687991105781326618469059222307392856000518, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData0_mixed_true : slopeBlock .mixed true vertexData0 = (⟨-134804791955778527766592012397953464672156311532824883723218308776055181, 134804791955778527766592012397953464672156311532824664686113717218771960, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData0_Q_false : slopeBlock .Q false vertexData0 = (⟨-366294488877774821234268406033043533971787537783708107113095284076152288719648327701108036232726906281066889800636784323427720, 366294488877774821234268406033043533971787537783707759557453243987336042633030065273345415517224383149792399844681714135599064, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData0_single_false : slopeBlock .single false vertexData0 = (⟨-5764848776892075681260806322649394909703857729479944374261033724260467357346, 5764848776892075681260806322649394909703857729479935007266239408321323163680, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData0_mixed_false : slopeBlock .mixed false vertexData0 = (⟨-134840409217151867227773879211584994107872803678677467858567772177284684, 134840409217151867227773879211584994107872803678677248763590595443235644, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
