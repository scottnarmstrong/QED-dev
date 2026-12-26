/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Lepton.LeptonFlavors

@[expose] public section

open QED.WickModel (Params)

namespace QED.FourLoop

/-- The fermion flavours of the pure electron theory: the electron and its two Pauli–Villars
regulator fermions, and no heavy lepton. -/
noncomputable abbrev electronFlavors (P : Params) : Lepton.Flavors (Fin 3 ⊕ Fin 0 × Fin 3) :=
  Lepton.leptonFlavors P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)

end QED.FourLoop

end
