/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceAverages
public import QED.FourLoop.SetTwoB.TwinSpaceExchange
public import QED.FourLoop.SetTwoB.TwinSpaceFinite
public import QED.FourLoop.SetTwoB.TwinSpaceFull
public import QED.FourLoop.SetTwoB.TwinSpaceGaussMoment
public import QED.FourLoop.SetTwoB.TwinSpaceLocalReadings
public import QED.FourLoop.SetTwoB.TwinSpaceMomentum
public import QED.FourLoop.SetTwoB.TwinSpaceParts
public import QED.FourLoop.SetTwoB.TwinSpacePolar
public import QED.FourLoop.SetTwoB.TwinSpaceRay
public import QED.FourLoop.SetTwoB.TwinSpaceRotations
public import QED.FourLoop.SetTwoB.TwinSpaceRowsCombine
public import QED.FourLoop.SetTwoB.TwinSpaceRowsCorner
public import QED.FourLoop.SetTwoB.TwinSpaceRowsCross
public import QED.FourLoop.SetTwoB.TwinSpaceRowsLadder
public import QED.FourLoop.SetTwoB.TwinSpaceRowsSelf
public import QED.FourLoop.SetTwoB.TwinSpaceTraceMain

/-!
# Group II(b): the statements behind the spectral form

`steps` collects the proofs of all statements of `Steps`.
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space

/-- **All statements behind the spectral form.** -/
theorem steps : Steps where
  moments := gaussMoment
  traceL := traceL
  traceS := traceS
  traceC := traceC
  traceX := traceX
  param := paramFinite gaussMoment
  momentum := momentumFinite
  exchange := exchange (paramFinite gaussMoment)
  parts := selfParts gaussMoment (paramFinite gaussMoment)
  radial := radial
  rayL := rayL
  rayS := rayS
  rayC := rayC
  rayX := rayX
  polar := polar
  rotations := rotations
  certL := certificateL
  certS := certificateS
  certC := certificateC
  certX := certificateX
  averages := averages
  combine := combine
  locals := QED.ChainPilot.Twin.Space.Local.localReadings

end QED.ChainPilot.Twin.Space

end
