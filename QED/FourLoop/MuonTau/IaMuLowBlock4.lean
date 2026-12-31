module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock16 : gridBlock (gridIaSingle 0.00483633159) (-382) 16 = (⟨201146324096645801548573241559905395174751337, 201146324096645801548573241559905395174751353, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock17 : gridBlock (gridIaSingle 0.00483633159) (-366) 16 = (⟨5313975557283878309564103520129794598534839426166, 5313975557283878309564103520129794598534839426182, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock18 : gridBlock (gridIaSingle 0.00483633159) (-350) 16 = (⟨140387035906444410069884894709160059842509202659946499, 140387035906444410069884894709160059842509202659946515, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock19 : gridBlock (gridIaSingle 0.00483633159) (-334) 16 = (⟨3708808901758439528271053631345518840481557053961709452521, 3708808901758439528271053631345518840481557053961709452537, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
