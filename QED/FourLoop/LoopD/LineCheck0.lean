/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineTerms

/-!
# Group IV(d): the comparison with the table of the open line, class 0

* `check_class0`: **the words of letters and the table agree in the class 0**, in which the
  letter in the place of the photon `0` is the vector `0`, `1` or `2`. The kernel evaluates
  the program.
-/

public section

namespace QED.FourLoop.LoopD.LineRun

theorem check_class0 : lineCheck 0 lineTerms lineWords = true := by decide +kernel

end QED.FourLoop.LoopD.LineRun

end
