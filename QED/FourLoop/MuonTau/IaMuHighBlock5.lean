module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock20 : gridBlock (gridIaSingle 0.00483633181) (-318) 16 = (⟨97981018206962439417280177713554630358030520413310657601844929, 97981018206962439417280177713554630358030520413310657601844945, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock21 : gridBlock (gridIaSingle 0.00483633181) (-302) 16 = (⟨2588507337421040668515607581662664479785002634348637412629133211220, 2588507337421040668515607581662664479785002634348637412629133211236, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock22 : gridBlock (gridIaSingle 0.00483633181) (-286) 16 = (⟨68384370340994732719093790185483140565310471112319216418933857214457598, 68384370340994732719093790185483140565310471112319216418933857214457614, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock23 : gridBlock (gridIaSingle 0.00483633181) (-270) 16 = (⟨1806609561442679367153448098324947494269107626825079975642270043171828380856, 1806609561442679367153448098324947494269107626825079975642270043171828380872, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
