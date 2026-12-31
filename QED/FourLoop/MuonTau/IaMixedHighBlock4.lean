module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock16 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-382) 16 = (⟨33275678395135426451446635674197615139, 33275678395135426451446635674197615155, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock17 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-366) 16 = (⟨879092086012112893062467966176371446147984, 879092086012112893062467966176371446148000, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock18 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-350) 16 = (⟨23224256663147603507550142167496593972138887986, 23224256663147603507550142167496593972138888002, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock19 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-334) 16 = (⟨613549031025952612763673018352921829619543888848963, 613549031025952612763673018352921829619543888848979, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
