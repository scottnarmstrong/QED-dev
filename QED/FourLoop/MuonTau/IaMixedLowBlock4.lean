module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock16 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-382) 16 = (⟨33266882776673498196643313689017685225, 33266882776673498196643313689017685241, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock17 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-366) 16 = (⟨878859719342089013812577059653028043924077, 878859719342089013812577059653028043924093, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock18 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-350) 16 = (⟨23218117894217176416977596466408254894810347768, 23218117894217176416977596466408254894810347784, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock19 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-334) 16 = (⟨613386854221605958740274583768383910394324674044121, 613386854221605958740274583768383910394324674044137, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
