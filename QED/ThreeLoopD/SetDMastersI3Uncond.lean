/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Final
public import QED.ThreeLoopD.SetDMastersI12Final

/-!
# Set (d), master I₃: the unconditional Laurent expansion

`hasTruncLaurent_setDMasterI3_of_I12` reduces the truncated Laurent expansion of `I₃` to that of
`I₁₂`, which `hasTruncLaurent_setDMasterI12` proves.
-/

@[expose] public section

namespace QED.ThreeLoopD

/-- **Set (d), master `I₃`**: the truncated Laurent expansion, unconditionally. -/
theorem hasTruncLaurent_setDMasterI3 : HasTruncLaurent setDMasterI3 setDLaurentI3 1 :=
  hasTruncLaurent_setDMasterI3_of_I12 hasTruncLaurent_setDMasterI12

end QED.ThreeLoopD
