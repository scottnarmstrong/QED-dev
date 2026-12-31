module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock16 : gridBlock (gridIaSingle 0.00483633181) (-382) 16 = (⟨201146342396973866162394143961948071525104045, 201146342396973866162394143961948071525104061, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock17 : gridBlock (gridIaSingle 0.00483633181) (-366) 16 = (⟨5313976040750312321597184861789816133037935970991, 5313976040750312321597184861789816133037935971007, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock18 : gridBlock (gridIaSingle 0.00483633181) (-350) 16 = (⟨140387048678881712340695333763574435366837979120316723, 140387048678881712340695333763574435366837979120316739, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock19 : gridBlock (gridIaSingle 0.00483633181) (-334) 16 = (⟨3708809239186527940806627512116211574212658576706435460376, 3708809239186527940806627512116211574212658576706435460392, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
