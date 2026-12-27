/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalLiteral
public import QED.FourLoop.SetFourA.Num.NodeCheck

/-!
# Group IV(a), the sum over the grid: logarithms, arctangents and series, part 1

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk

namespace QED.FourLoop.SetFourA.Num.GridData

/-- The numbers for 96 binary places. -/
noncomputable def constants96 : Constants :=
  evaluated% Constants.build 96

theorem constants96_valid : constants96.Valid :=
  Constants.valid_of_ok (by decide +kernel)

/-- The numbers for 112 binary places. -/
noncomputable def constants112 : Constants :=
  evaluated% Constants.build 112

theorem constants112_valid : constants112.Valid :=
  Constants.valid_of_ok (by decide +kernel)

/-- The numbers for 128 binary places. -/
noncomputable def constants128 : Constants :=
  evaluated% Constants.build 128

theorem constants128_valid : constants128.Valid :=
  Constants.valid_of_ok (by decide +kernel)

/-- The numbers for 144 binary places. -/
noncomputable def constants144 : Constants :=
  evaluated% Constants.build 144

theorem constants144_valid : constants144.Valid :=
  Constants.valid_of_ok (by decide +kernel)

/-- The numbers for 160 binary places. -/
noncomputable def constants160 : Constants :=
  evaluated% Constants.build 160

theorem constants160_valid : constants160.Valid :=
  Constants.valid_of_ok (by decide +kernel)

/-- The numbers for 176 binary places. -/
noncomputable def constants176 : Constants :=
  evaluated% Constants.build 176

theorem constants176_valid : constants176.Valid :=
  Constants.valid_of_ok (by decide +kernel)

/-- The numbers for 192 binary places. -/
noncomputable def constants192 : Constants :=
  evaluated% Constants.build 192

theorem constants192_valid : constants192.Valid :=
  Constants.valid_of_ok (by decide +kernel)

/-- The numbers for 208 binary places. -/
noncomputable def constants208 : Constants :=
  evaluated% Constants.build 208

theorem constants208_valid : constants208.Valid :=
  Constants.valid_of_ok (by decide +kernel)

/-- The numbers for 224 binary places. -/
noncomputable def constants224 : Constants :=
  evaluated% Constants.build 224

theorem constants224_valid : constants224.Valid :=
  Constants.valid_of_ok (by decide +kernel)

/-- The numbers for 240 binary places. -/
noncomputable def constants240 : Constants :=
  evaluated% Constants.build 240

theorem constants240_valid : constants240.Valid :=
  Constants.valid_of_ok (by decide +kernel)

/-- The numbers for 256 binary places. -/
noncomputable def constants256 : Constants :=
  evaluated% Constants.build 256

theorem constants256_valid : constants256.Valid :=
  Constants.valid_of_ok (by decide +kernel)

/-- The numbers for 272 binary places. -/
noncomputable def constants272 : Constants :=
  evaluated% Constants.build 272

theorem constants272_valid : constants272.Valid :=
  Constants.valid_of_ok (by decide +kernel)

/-- The numbers for 288 binary places. -/
noncomputable def constants288 : Constants :=
  evaluated% Constants.build 288

theorem constants288_valid : constants288.Valid :=
  Constants.valid_of_ok (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
