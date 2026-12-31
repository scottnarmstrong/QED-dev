module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock20 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-318) 16 = (⟨16204734364979280444468101361300776085057670874269823913, 16204734364979280444468101361300776085057670874269823929, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock21 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-302) 16 = (⟨428104081507974232725879648745273028101485252462661041340532, 428104081507974232725879648745273028101485252462661041340548, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock22 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-286) 16 = (⟨11309849360326846234268813135893523379808640201399648364512898590, 11309849360326846234268813135893523379808640201399648364512898606, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock23 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-270) 16 = (⟨298788771337038774031405123978622797449525251357132083612589795822265, 298788771337038774031405123978622797449525251357132083612589795822281, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
