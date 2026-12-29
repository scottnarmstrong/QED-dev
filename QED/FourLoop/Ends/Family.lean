/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.ShellRate

/-!
# The hypotheses on a family of labels

* `Fam`: the hypotheses on a family that the theorems on the limits of its labels share. The
  external square is `-z`; on the mass shell it is `-1`.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopA
open QED.Algebra.CompactCert (dgt idx)
open QED.FourLoop.SetThree.Num (toFour)
open QED.DimReg.GaussCert hiding lineQ wgt labOk

namespace QED.FourLoop.Ends

noncomputable section

/-- The hypotheses on the family `k` of the label `κ`, the same as in `exists_shell_rate`. -/
structure Fam (L : ℕ) (secs : List Sec) (k K : ℕ) (D : ℤ) (R κ : ℕ) : Prop where
  shell : (⟨L, -1, 0, secs⟩ : Prob).Shell k 0 D
  b : ∀ i : Fin (((⟨L, 0, -1, secs⟩ : Prob).sec k).N + ((⟨L, 0, -1, secs⟩ : Prob).sec k).M),
    (((⟨L, 0, -1, secs⟩ : Prob).sec k).var i).b = 0
  fine : ∀ d z : ℝ, Irr d → z ≤ 1 → (⟨L, 0, -1, secs⟩ : Prob).Fine d z k
  hK : ((⟨L, 0, -1, secs⟩ : Prob).sec k).N + ((⟨L, 0, -1, secs⟩ : Prob).sec k).M = K
  hk : κ / 16 ^ K = k
  rank : rankOk ((⟨L, 0, -1, secs⟩ : Prob).sec k).N ((⟨L, 0, -1, secs⟩ : Prob).bases k) R = true

end

end QED.FourLoop.Ends

end
