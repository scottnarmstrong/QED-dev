module

public import QED.FourLoop.MuonTau.VertexData7
public import QED.FourLoop.MuonTau.VertexSlopeBlocks

/-! Checked normalized mass-difference sums. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData7_Q_true : slopeBlock .Q true vertexData7 = (⟨6535536697023689273222751603901003546172499241624330030179070941989435116009761680871254080634861104047, 6535537886204492695037354475360661387382837940731443955128880972903542493697234754176404197040065534361, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData7_single_true : slopeBlock .single true vertexData7 = (⟨85801943267839806127173992004759385374877257872164383494100564006584344, 85801958880209811225445701725622503221171797894122377940586123272620802, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData7_mixed_true : slopeBlock .mixed true vertexData7 = (⟨7095157474266776387151268362175016584407106678513942009167894458, 7097034048493111724705685392046413859550161698522116691049123465, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData7_Q_false : slopeBlock .Q false vertexData7 = (⟨23105969283656156536585262323227967272628856479295545687324023197658858002078499263325272184811718306, 23118184926486278068202029438739005373090072999371199956661482630253890400964084457324636824484747239, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData7_single_false : slopeBlock .single false vertexData7 = (⟨303340177067018193259523205749682429513406496033366006392768588556419, 303500546682629592665307474127794376589622538246148196500186118979852, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData7_mixed_false : slopeBlock .mixed false vertexData7 = (⟨7095157474266776387151268362175016602750920980647094953688910237, 7098909181513335440695266483659585138473066664902624746151267611, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
