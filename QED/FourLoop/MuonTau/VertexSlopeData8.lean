module

public import QED.FourLoop.MuonTau.VertexData8
public import QED.FourLoop.MuonTau.VertexSlopeBlocks

/-! Checked normalized mass-difference sums. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData8_Q_true : slopeBlock .Q true vertexData8 = (⟨40316947681245667157560729581249345765387969102079546850725106815449885107388460220359253844352563054542328, 40316955017160444735498533691782775675874251039815918094048060147266314416809566208284672610213261674393813, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData8_single_true : slopeBlock .single true vertexData8 = (⟨178035976054704247499780990837614652511932944561235646147736133463582894015764, 178036008449815902583842518494695885700201895073896691923010692328814547129442, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData8_mixed_true : slopeBlock .mixed true vertexData8 = (⟨14722199032832213767734747525913864838940702541543419707672799110614878, 14726092857509142028661864013821805743350006055160072782962303001343622, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData8_Q_false : slopeBlock .Q false vertexData8 = (⟨142537973225346892774597027603306983463657453924499831658028660468421863966830344642761208964858878496332, 142613330071418781397396208619948575743813004523163570323734108919390939106523986948877308379006496951235, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData8_single_false : slopeBlock .single false vertexData8 = (⟨629420062575385385350451146428826189636105557879343599412662771365173134906, 629752823815486515962879680614137720104533659124672829139470474760283564332, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData8_mixed_false : slopeBlock .mixed false vertexData8 = (⟨14722199032832213767734747525913877641728566852323265444813315479985587, 14729983691734723778841255829507944343299073039078034014609409986266944, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
