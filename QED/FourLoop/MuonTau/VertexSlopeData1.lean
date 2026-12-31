module

public import QED.FourLoop.MuonTau.VertexData1
public import QED.FourLoop.MuonTau.VertexSlopeBlocks

/-! Checked normalized mass-difference sums. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData1_Q_true : slopeBlock .Q true vertexData1 = (⟨-1803847884207750588887495619587638749404169888919440687212386187013196320343454337491985406149760464780628804244308578969915902806, 1803847884207750588887495619587638749404169888918834567604352530821069016784396194123776225234949836674088610944537472218650343945, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData1_single_true : slopeBlock .single true vertexData1 = (⟨-9544934496064173239517255118650750155310736319694154342397177883236266661487390446, 9544934496064173239517255118650750155310736319688659583384126677713680548382680805, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData1_mixed_true : slopeBlock .mixed true vertexData1 = (⟨-789500915751566258772075663248496011032765675576757856733943452266655707321, 789500915751566258772075663248496011032765675576303362543917642286313218891, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData1_Q_false : slopeBlock .Q false vertexData1 = (⟨-6380758507175298513346355631299417166473226615043266608578261074135438435865174153840961653916265028446762411272951713099956807, 6380758507175298513346355631299417166473226615041122579206834827091692698135346396040482286794129788295023125865862467664363895, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData1_single_false : slopeBlock .single false vertexData1 = (⟨-33762548960563805889251018861995742306360062476473809101345037243390952339851306, 33762548960563805889251018861995742306360062476454372920794910050536389088640450, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData1_mixed_false : slopeBlock .mixed false vertexData1 = (⟨-789709512642395175704809960399534913761698770528047656102209864820209885522, 789709512642395175704809960399534913761698770527593041828631208114965223820, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
