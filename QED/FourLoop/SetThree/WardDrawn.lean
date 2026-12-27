/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RowsList
public import QED.ChainProof.SetESplit

/-!
# The self-energy of order `e⁴` without a closed loop

The five classes of contractions `repX`, `repR`, `repF`, `repC1`, `repC2` are the graphs `0`, …, `4`
of `graphSelf` (`self_drawn`). So the inner classes `innerSE` are sums of values of these graphs
(`innerSE_sum`). The kernel checks every vertex, chord and sign.
-/

@[expose] public section
open QED.WickModel QED.OrderNine
open QED.TwoLoop.Enumeration QED.TwoLoop.Relabel
open QED.GradedProof.SE2
open QED.ChainPilot QED.ChainPilot.Marked
open QED.ChainPilot.Mixed (Ends light)
open QED.FourLoop.Rows

namespace QED.FourLoop.SetThree.Ward

section Data

/-- The crossed graph. -/
def dataX : Shares.Line.Data repX (graphSelf 0).plain where
  v := Sum.elim ![fvK k_gggg 0, fvK k_gggg 1, fvK k_gggg 2, fvK k_gggg 3] fun y => y.1.elim0
  z := fun y => y.1.elim0
  a := Sum.elim (atProbe (psK k_gggg 0 0)
    ![psK k_gggg 0 0, psK k_gggg 2 0, psK k_gggg 1 0, psK k_gggg 3 0]) fun y => y.1.elim0
  e := Sum.elim ![⟨fvK k_gggg 1, by decide +kernel⟩,
    ⟨fvK k_gggg 2, by decide +kernel⟩,
    ⟨fvK k_gggg 3, by decide +kernel⟩] fun y => y.1.elim0
  g := Sum.elim ![⟨psK k_gggg 0 0, by decide +kernel⟩,
    ⟨psK k_gggg 1 0, by decide +kernel⟩]
    fun y => y.1.elim0
  rev := Sum.elim ![false, false] fun y => y.1.elim0
  labels := ![.inl ⟨0, by decide⟩, .inl ⟨1, by decide⟩]

theorem drawn_X : SelfDrawn repX 0 (graphSelf 0) := by
  refine ⟨dataX, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Shares.Line.Conserved
    decide +kernel
  · refine ⟨Matrix.of ![![1, 0], ![-1, 1]], ?_⟩
    simp only [Matrix.mul_apply, Matrix.one_apply]
    decide +kernel

/-- The rainbow graph. -/
def dataR : Shares.Line.Data repR (graphSelf 1).plain where
  v := Sum.elim ![fvK k_gggg 0, fvK k_gggg 1, fvK k_gggg 2, fvK k_gggg 3] fun y => y.1.elim0
  z := fun y => y.1.elim0
  a := Sum.elim (atProbe (psK k_gggg 0 0)
    ![psK k_gggg 0 0, psK k_gggg 3 0, psK k_gggg 1 0, psK k_gggg 2 0]) fun y => y.1.elim0
  e := Sum.elim ![⟨fvK k_gggg 1, by decide +kernel⟩,
    ⟨fvK k_gggg 2, by decide +kernel⟩,
    ⟨fvK k_gggg 3, by decide +kernel⟩] fun y => y.1.elim0
  g := Sum.elim ![⟨psK k_gggg 0 0, by decide +kernel⟩,
    ⟨psK k_gggg 1 0, by decide +kernel⟩]
    fun y => y.1.elim0
  rev := Sum.elim ![false, false] fun y => y.1.elim0
  labels := ![.inl ⟨0, by decide⟩, .inl ⟨1, by decide⟩]

theorem drawn_R : SelfDrawn repR 0 (graphSelf 1) := by
  refine ⟨dataR, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Shares.Line.Conserved
    decide +kernel
  · refine ⟨Matrix.of ![![1, 0], ![-1, 1]], ?_⟩
    simp only [Matrix.mul_apply, Matrix.one_apply]
    decide +kernel

/-- The graph with a counterterm on the line. -/
def dataF : Shares.Line.Data repF (graphSelf 2).plain where
  v := Sum.elim ![fvK k_ggf 0, fvK k_ggf 2, fvK k_ggf 1] fun y => y.1.elim0
  z := fun y => y.1.elim0
  a := Sum.elim (atProbe (psK k_ggf 0 0)
    ![psK k_ggf 0 0, psK k_ggf 1 0]) fun y => y.1.elim0
  e := Sum.elim ![⟨fvK k_ggf 2, by decide +kernel⟩,
    ⟨fvK k_ggf 1, by decide +kernel⟩] fun y => y.1.elim0
  g := Sum.elim ![⟨psK k_ggf 0 0, by decide +kernel⟩]
    fun y => y.1.elim0
  rev := Sum.elim ![false] fun y => y.1.elim0
  labels := ![.inl ⟨1, by decide⟩]

theorem drawn_F : SelfDrawn repF 0 (graphSelf 2) := by
  refine ⟨dataF, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Shares.Line.Conserved
    decide +kernel
  · refine ⟨Matrix.of ![![1]], ?_⟩
    simp only [Matrix.mul_apply, Matrix.one_apply]
    decide +kernel

/-- The graph with a counterterm at the first vertex. -/
def dataC1 : Shares.Line.Data repC1 (graphSelf 3).plain where
  v := Sum.elim ![fvK k_gC 1, fvK k_gC 0] fun y => y.1.elim0
  z := fun y => y.1.elim0
  a := Sum.elim (atProbe (psK k_gC 1 0)
    ![psK k_gC 1 0, psK k_gC 0 0]) fun y => y.1.elim0
  e := Sum.elim ![⟨fvK k_gC 0, by decide +kernel⟩] fun y => y.1.elim0
  g := Sum.elim ![⟨psK k_gC 0 0, by decide +kernel⟩]
    fun y => y.1.elim0
  rev := Sum.elim ![true] fun y => y.1.elim0
  labels := ![.inl ⟨0, by decide⟩]

theorem drawn_C1 : SelfDrawn repC1 0 (graphSelf 3) := by
  refine ⟨dataC1, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Shares.Line.Conserved
    decide +kernel
  · refine ⟨Matrix.of ![![1]], ?_⟩
    simp only [Matrix.mul_apply, Matrix.one_apply]
    decide +kernel

/-- The graph with a counterterm at the last vertex. -/
def dataC2 : Shares.Line.Data repC2 (graphSelf 4).plain where
  v := Sum.elim ![fvK k_gC 0, fvK k_gC 1] fun y => y.1.elim0
  z := fun y => y.1.elim0
  a := Sum.elim (atProbe (psK k_gC 0 0)
    ![psK k_gC 0 0, psK k_gC 1 0]) fun y => y.1.elim0
  e := Sum.elim ![⟨fvK k_gC 1, by decide +kernel⟩] fun y => y.1.elim0
  g := Sum.elim ![⟨psK k_gC 0 0, by decide +kernel⟩]
    fun y => y.1.elim0
  rev := Sum.elim ![false] fun y => y.1.elim0
  labels := ![.inl ⟨0, by decide⟩]

theorem drawn_C2 : SelfDrawn repC2 0 (graphSelf 4) := by
  refine ⟨dataC2, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Shares.Line.Conserved
    decide +kernel
  · refine ⟨Matrix.of ![![1]], ?_⟩
    simp only [Matrix.mul_apply, Matrix.one_apply]
    decide +kernel

end Data

end QED.FourLoop.SetThree.Ward
end
