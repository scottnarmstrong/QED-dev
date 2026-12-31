module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock16 : gridBlock (gridIaSingle 0.000287604) (-382) 16 = (⟨711311259175419547471384928797187568210776, 711311259175419547471384928797187568210792, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock17 : gridBlock (gridIaSingle 0.000287604) (-366) 16 = (⟨18791746067717617981921231643605541717709186557, 18791746067717617981921231643605541717709186573, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock18 : gridBlock (gridIaSingle 0.000287604) (-350) 16 = (⟨496448939502061713858433468869655191512114693583255, 496448939502061713858433468869655191512114693583271, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock19 : gridBlock (gridIaSingle 0.000287604) (-334) 16 = (⟨13115415068103609549608523708822502574739601344451668890, 13115415068103609549608523708822502574739601344451668906, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
