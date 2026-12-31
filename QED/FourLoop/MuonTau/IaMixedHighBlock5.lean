module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock20 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-318) 16 = (⟨16209018825946305478744665126638375999439674020925847642, 16209018825946305478744665126638375999439674020925847658, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock21 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-302) 16 = (⟨428217270356722594458001604826939696790930055095136114240688, 428217270356722594458001604826939696790930055095136114240704, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock22 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-286) 16 = (⟨11312839635084572284912014466400612287875964325053826468786304588, 11312839635084572284912014466400612287875964325053826468786304604, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock23 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-270) 16 = (⟨298867769782761247174958067866624662146117797106284062754923842427468, 298867769782761247174958067866624662146117797106284062754923842427484, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
