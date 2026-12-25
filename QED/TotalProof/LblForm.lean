/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LeptonAssembly
public import QED.TotalProof.LblRedStatements
import QED.TotalProof.LblCertZero
import QED.TotalProof.LblEuclidAssembly
import QED.TotalProof.LblRedMain
import QED.TotalProof.LblRemInt
import QED.TotalProof.LblSplitKernel
import QED.TotalProof.LblSplitMain
import QED.TotalProof.LblSplitStart
import QED.TotalProof.LblStd
import QED.TotalProof.LblTraceElectron
import QED.TotalProof.LblTraceReverse
import QED.TotalProof.LblTraceSlots
import QED.TotalProof.LblTraceValue
import QED.TotalProof.LblTraceWords

/-!
# The light-by-light term of a heavy lepton is the 12-term integral

`lblLepton y`, the coefficient that the definition of the anomalous magnetic moment assigns to the
light-by-light diagrams with a closed loop of a lepton of mass `1/y` in units of the electron mass,
equals the absolutely convergent three-dimensional integral `lblMaster y`.

The proof puts together the Euclidean form of the diagrams at fixed photon regulators
(`lblEuclidForm`), the evaluation of the matrix traces (`traceForm`), the exact certificate for the
Feynman integrals (`certForm`) and the removal of the photon regulators.
-/

public section

namespace QED.TotalProof.Lbl

/-- The contracted traces are the explicit integer polynomial. -/
theorem traceForm : TraceForm :=
  Tr.traceForm_of_words Tr.partWords Tr.partReverse Tr.partElectron Tr.partTrace

/-- The averaged and integrated polynomial is the 12-term formula. -/
theorem certForm : CertForm :=
  certAssembly loopStdForm kernelSplit startSplit certZero

/-- **The light-by-light term of a heavy lepton is the 12-term integral.** -/
theorem lblLepton_eq_lblMaster {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1 / 100) :
    lblLepton y = lblMaster y :=
  lblLepton_eq_lblMaster_of_forms lblEuclidForm traceForm certForm
    (fun _ h _ => integrableOn_lblMaster h) y hy hy1

end QED.TotalProof.Lbl

end
