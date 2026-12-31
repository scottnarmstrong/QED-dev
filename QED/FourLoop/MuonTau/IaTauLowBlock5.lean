module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock20 : gridBlock (gridIaSingle 0.000287566) (-318) 16 = (⟨346397477383855894056245959903258275343101252990110900623114, 346397477383855894056245959903258275343101252990110900623139, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock21 : gridBlock (gridIaSingle 0.000287566) (-302) 16 = (⟨9151286935784616001107836585282974119349656926541258853891273926, 9151286935784616001107836585282974119349656926541258853891273968, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock22 : gridBlock (gridIaSingle 0.000287566) (-286) 16 = (⟨241762882363276862529053118815701435927560316354993743723264517535397, 241762882363276862529053118815701435927560316354993743723264517535538, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock23 : gridBlock (gridIaSingle 0.000287566) (-270) 16 = (⟨6387002361818987754894172843127102611399566375895536367742869038467098584, 6387002361818987754894172843127102611399566375895536367742869038467099136, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
