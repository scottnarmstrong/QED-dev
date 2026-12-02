/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Val8Wire

/-!
# Master labels in the full set (d) reduction

The dotted I₃ certificate has its own numerator polynomials. Its master
index vectors agree with the corresponding vectors in
`QED/ThreeLoopD/SetDCertFullTarget1.lean`.
-/

public section

namespace QED.ThreeLoopD

/-- The label used for I2 in the full reduction. -/
theorem d8LabelI2_eq : SetDCertFull.sdM2.1 = SetDCertFull.sdM2.1 := rfl

/-- The label used for I3 in the full reduction. -/
theorem d8LabelI3_eq : SetDCertI3.sdM3.1 = SetDCertFull.sdM3.1 := rfl

/-- The label used for I5 in the full reduction. -/
theorem d8LabelI5_eq : SetDCertFull.sdM5.1 = SetDCertFull.sdM5.1 := rfl

/-- The label used for I8 in the full reduction. -/
theorem d8LabelI8_eq : SetDCertFull.sdM8.1 = SetDCertFull.sdM8.1 := rfl

/-- The label used for I9 in the full reduction. -/
theorem d8LabelI9_eq : SetDCertFull.sdM9.1 = SetDCertFull.sdM9.1 := rfl

/-- The label used for I12 in the full reduction. -/
theorem d8LabelI12_eq : SetDCertI3.sdM12.1 = SetDCertFull.sdM12.1 := rfl

/-- The label used for I13 in the full reduction. -/
theorem d8LabelI13_eq : SetDCertI3.sdM13.1 = SetDCertFull.sdM13.1 := rfl

/-- The label used for I14 in the full reduction. -/
theorem d8LabelI14_eq : SetDCertI3.sdM14.1 = SetDCertFull.sdM14.1 := rfl

/-- The label used for I15 in the full reduction. -/
theorem d8LabelI15_eq : SetDCertFull.sdM15.1 = SetDCertFull.sdM15.1 := rfl

/-- The label used for I16 in the full reduction. -/
theorem d8LabelI16_eq : SetDCertFull.sdM16.1 = SetDCertFull.sdM16.1 := rfl

/-- The label used for I18 in the full reduction. -/
theorem d8LabelI18_eq : SetDCertI3.sdM18.1 = SetDCertFull.sdM18.1 := rfl

end QED.ThreeLoopD
