module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock20 : gridBlock (gridIaSingle 0.000287604) (-318) 16 = (⟨346489031843974923830829815369175029121484824446202237001611, 346489031843974923830829815369175029121484824446202237001635, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock21 : gridBlock (gridIaSingle 0.000287604) (-302) 16 = (⟨9153705663372148770507356529033023607223430854121977700646871880, 9153705663372148770507356529033023607223430854121977700646871928, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock22 : gridBlock (gridIaSingle 0.000287604) (-286) 16 = (⟨241826781414559682036743335368095552623018253212717930144826814679153, 241826781414559682036743335368095552623018253212717930144826814679293, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock23 : gridBlock (gridIaSingle 0.000287604) (-270) 16 = (⟨6388690476170834817709940350788186183852110609001290974442346945373016218, 6388690476170834817709940350788186183852110609001290974442346945373016767, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
