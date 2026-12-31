module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock20 : gridBlock (gridIaSingle 0.00483633159) (-318) 16 = (⟨97981009292632922286132773526998874788159152291864463938076890, 97981009292632922286132773526998874788159152291864463938076906, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock21 : gridBlock (gridIaSingle 0.00483633159) (-302) 16 = (⟨2588507101918207716293201515678209154204213252609559285343908440373, 2588507101918207716293201515678209154204213252609559285343908440389, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock22 : gridBlock (gridIaSingle 0.00483633159) (-286) 16 = (⟨68384364119373216666717527027447569430104798119512585198782294352544775, 68384364119373216666717527027447569430104798119512585198782294352544791, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock23 : gridBlock (gridIaSingle 0.00483633159) (-270) 16 = (⟨1806609397077037590678746007572424594568882383105741021164420286410584423734, 1806609397077037590678746007572424594568882383105741021164420286410584423750, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
