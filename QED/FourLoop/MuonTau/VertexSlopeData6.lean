module

public import QED.FourLoop.MuonTau.VertexData6
public import QED.FourLoop.MuonTau.VertexSlopeBlocks

/-! Checked normalized mass-difference sums. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData6_Q_true : slopeBlock .Q true vertexData6 = (⟨1059436350584889334935211226028265214561266003203656594614932603086963587687054894560785220461001491, 1059436543355801498363208831273070409758818399502666146258284109739802038482993810603084882486204661, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData6_single_true : slopeBlock .single true vertexData6 = (⟨41351043938866422067140513538131707152272302889364375674619370106, 41351051463029319583208274723100254347262593950496362602108435867, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData6_mixed_true : slopeBlock .mixed true vertexData6 = (⟨3419411697421903483208779049695066200308056557210190136518, 3420316086067805191118507309406357016784048252319037882138, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData6_Q_false : slopeBlock .Q false vertexData6 = (⟨3745569018953134391012500750747091501702156019443046549144729654384142183544747344664291909796980, 3747549222976146935215349908074237892462851079304359894433726631835055195084374088638085950996504, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData6_single_false : slopeBlock .single false vertexData6 = (⟨146190546654242343088701862598986503576632819265617815589720292, 146267834542710152288231531393775917547916807617769121018556120, true⟩ : GridInterval) := by decide +kernel

/-- Checked interval enclosing the normalized mass difference on this block. -/
theorem slopeData6_mixed_false : slopeBlock .mixed false vertexData6 = (⟨3419411697421903483208779049695066200334339545471608867206, 3421219780144621667556220916963180147085385682290512256056, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
