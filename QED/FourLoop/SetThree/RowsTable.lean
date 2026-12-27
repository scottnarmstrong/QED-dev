/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RowsGraph

/-!
# The open-line graphs that carry the dressed photon in group III

Three lists of words, each graph once:
* `graphThree`: the 121 one-particle-irreducible open-line vertex graphs of order `e⁷` with at least
  one photon, 50 without counterterm, 54 with one counterterm of level `0` and two photons, 12 with
  two counterterms of level `0` and 5 with one counterterm of level `1`, these 17 with one photon.
  The graph `5 * f + j`, for `f < 10` and `j < 5`, has the photons of the family `f` of
  `QED.ChainProof.SetEEnum.seDiag` and the external photon on the segment `j`;
* `graphTwo`: the 11 vertex graphs of order `e⁵`, 6 without counterterm;
* `graphSelf`: the 5 self-energy graphs of order `e⁴`, 2 without counterterm.
-/

@[expose] public section

namespace QED.FourLoop.Rows

open Step

namespace Step

variable {c : ℕ}

/-- The first end of the photon `k`. -/
abbrev out (k : Fin c) : Step c := .gauge (some (k, 0))

/-- The second end of the photon `k`. -/
abbrev back (k : Fin c) : Step c := .gauge (some (k, 1))

/-- The external photon. -/
abbrev ext : Step c := .gauge none

/-- The first end of the photon `k` at a vertex counterterm of level `l`. -/
abbrev outCt (l : ℕ) (k : Fin c) : Step c := .current l (some (k, 0))

/-- The second end of the photon `k` at a vertex counterterm of level `l`. -/
abbrev backCt (l : ℕ) (k : Fin c) : Step c := .current l (some (k, 1))

/-- The external photon at a vertex counterterm of level `l`. -/
abbrev extCt (l : ℕ) : Step c := .current l none

/-- The counterterm of level `l` on the electron line. -/
abbrev line (l : ℕ) : Step c := .kinetic l

end Step

/-- The 50 graphs of order `e⁷` without counterterm. -/
def bareList : List LineGraph :=
  [⟨6, 3, ![out 0, ext, out 1, back 0, out 2, back 1, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, ext, back 0, out 2, back 1, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, back 0, ext, out 2, back 1, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, back 0, out 2, ext, back 1, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, back 0, out 2, back 1, ext, back 2]⟩,
   ⟨6, 3, ![out 0, ext, out 1, back 0, out 2, back 2, back 1]⟩,
   ⟨6, 3, ![out 0, out 1, ext, back 0, out 2, back 2, back 1]⟩,
   ⟨6, 3, ![out 0, out 1, back 0, ext, out 2, back 2, back 1]⟩,
   ⟨6, 3, ![out 0, out 1, back 0, out 2, ext, back 2, back 1]⟩,
   ⟨6, 3, ![out 0, out 1, back 0, out 2, back 2, ext, back 1]⟩,
   ⟨6, 3, ![out 0, ext, out 1, out 2, back 0, back 1, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, ext, out 2, back 0, back 1, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, ext, back 0, back 1, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, back 0, ext, back 1, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, back 0, back 1, ext, back 2]⟩,
   ⟨6, 3, ![out 0, ext, out 1, out 2, back 0, back 2, back 1]⟩,
   ⟨6, 3, ![out 0, out 1, ext, out 2, back 0, back 2, back 1]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, ext, back 0, back 2, back 1]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, back 0, ext, back 2, back 1]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, back 0, back 2, ext, back 1]⟩,
   ⟨6, 3, ![out 0, ext, out 1, back 1, out 2, back 0, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, ext, back 1, out 2, back 0, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, back 1, ext, out 2, back 0, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, back 1, out 2, ext, back 0, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, back 1, out 2, back 0, ext, back 2]⟩,
   ⟨6, 3, ![out 0, ext, out 1, out 2, back 1, back 0, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, ext, out 2, back 1, back 0, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, ext, back 1, back 0, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, back 1, ext, back 0, back 2]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, back 1, back 0, ext, back 2]⟩,
   ⟨6, 3, ![out 0, ext, out 1, out 2, back 2, back 0, back 1]⟩,
   ⟨6, 3, ![out 0, out 1, ext, out 2, back 2, back 0, back 1]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, ext, back 2, back 0, back 1]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, back 2, ext, back 0, back 1]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, back 2, back 0, ext, back 1]⟩,
   ⟨6, 3, ![out 0, ext, out 1, back 1, out 2, back 2, back 0]⟩,
   ⟨6, 3, ![out 0, out 1, ext, back 1, out 2, back 2, back 0]⟩,
   ⟨6, 3, ![out 0, out 1, back 1, ext, out 2, back 2, back 0]⟩,
   ⟨6, 3, ![out 0, out 1, back 1, out 2, ext, back 2, back 0]⟩,
   ⟨6, 3, ![out 0, out 1, back 1, out 2, back 2, ext, back 0]⟩,
   ⟨6, 3, ![out 0, ext, out 1, out 2, back 1, back 2, back 0]⟩,
   ⟨6, 3, ![out 0, out 1, ext, out 2, back 1, back 2, back 0]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, ext, back 1, back 2, back 0]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, back 1, ext, back 2, back 0]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, back 1, back 2, ext, back 0]⟩,
   ⟨6, 3, ![out 0, ext, out 1, out 2, back 2, back 1, back 0]⟩,
   ⟨6, 3, ![out 0, out 1, ext, out 2, back 2, back 1, back 0]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, ext, back 2, back 1, back 0]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, back 2, ext, back 1, back 0]⟩,
   ⟨6, 3, ![out 0, out 1, out 2, back 2, back 1, ext, back 0]⟩]

/-- The 54 graphs of order `e⁷` with two photons and one counterterm. -/
def pairList : List LineGraph :=
  [⟨5, 2, ![out 0, line 0, out 1, back 0, ext, back 1]⟩,
   ⟨5, 2, ![out 0, line 0, out 1, ext, back 0, back 1]⟩,
   ⟨5, 2, ![out 0, line 0, ext, out 1, back 0, back 1]⟩,
   ⟨5, 2, ![out 0, line 0, out 1, back 1, ext, back 0]⟩,
   ⟨5, 2, ![out 0, line 0, out 1, ext, back 1, back 0]⟩,
   ⟨5, 2, ![out 0, line 0, ext, out 1, back 1, back 0]⟩,
   ⟨5, 2, ![out 0, out 1, line 0, back 0, ext, back 1]⟩,
   ⟨5, 2, ![out 0, out 1, line 0, ext, back 0, back 1]⟩,
   ⟨5, 2, ![out 0, ext, line 0, out 1, back 0, back 1]⟩,
   ⟨5, 2, ![out 0, out 1, line 0, back 1, ext, back 0]⟩,
   ⟨5, 2, ![out 0, out 1, line 0, ext, back 1, back 0]⟩,
   ⟨5, 2, ![out 0, ext, line 0, out 1, back 1, back 0]⟩,
   ⟨5, 2, ![out 0, out 1, back 0, line 0, ext, back 1]⟩,
   ⟨5, 2, ![out 0, out 1, ext, line 0, back 0, back 1]⟩,
   ⟨5, 2, ![out 0, ext, out 1, line 0, back 0, back 1]⟩,
   ⟨5, 2, ![out 0, out 1, back 1, line 0, ext, back 0]⟩,
   ⟨5, 2, ![out 0, out 1, ext, line 0, back 1, back 0]⟩,
   ⟨5, 2, ![out 0, ext, out 1, line 0, back 1, back 0]⟩,
   ⟨5, 2, ![out 0, out 1, back 0, ext, line 0, back 1]⟩,
   ⟨5, 2, ![out 0, out 1, ext, back 0, line 0, back 1]⟩,
   ⟨5, 2, ![out 0, ext, out 1, back 0, line 0, back 1]⟩,
   ⟨5, 2, ![out 0, out 1, back 1, ext, line 0, back 0]⟩,
   ⟨5, 2, ![out 0, out 1, ext, back 1, line 0, back 0]⟩,
   ⟨5, 2, ![out 0, ext, out 1, back 1, line 0, back 0]⟩,
   ⟨4, 2, ![outCt 0 0, out 1, back 0, ext, back 1]⟩,
   ⟨4, 2, ![outCt 0 0, out 1, ext, back 0, back 1]⟩,
   ⟨4, 2, ![outCt 0 0, ext, out 1, back 0, back 1]⟩,
   ⟨4, 2, ![outCt 0 0, out 1, back 1, ext, back 0]⟩,
   ⟨4, 2, ![outCt 0 0, out 1, ext, back 1, back 0]⟩,
   ⟨4, 2, ![outCt 0 0, ext, out 1, back 1, back 0]⟩,
   ⟨4, 2, ![out 0, outCt 0 1, back 0, ext, back 1]⟩,
   ⟨4, 2, ![out 0, outCt 0 1, ext, back 0, back 1]⟩,
   ⟨4, 2, ![out 0, extCt 0, out 1, back 0, back 1]⟩,
   ⟨4, 2, ![out 0, outCt 0 1, back 1, ext, back 0]⟩,
   ⟨4, 2, ![out 0, outCt 0 1, ext, back 1, back 0]⟩,
   ⟨4, 2, ![out 0, extCt 0, out 1, back 1, back 0]⟩,
   ⟨4, 2, ![out 0, out 1, backCt 0 0, ext, back 1]⟩,
   ⟨4, 2, ![out 0, out 1, extCt 0, back 0, back 1]⟩,
   ⟨4, 2, ![out 0, ext, outCt 0 1, back 0, back 1]⟩,
   ⟨4, 2, ![out 0, out 1, backCt 0 1, ext, back 0]⟩,
   ⟨4, 2, ![out 0, out 1, extCt 0, back 1, back 0]⟩,
   ⟨4, 2, ![out 0, ext, outCt 0 1, back 1, back 0]⟩,
   ⟨4, 2, ![out 0, out 1, back 0, extCt 0, back 1]⟩,
   ⟨4, 2, ![out 0, out 1, ext, backCt 0 0, back 1]⟩,
   ⟨4, 2, ![out 0, ext, out 1, backCt 0 0, back 1]⟩,
   ⟨4, 2, ![out 0, out 1, back 1, extCt 0, back 0]⟩,
   ⟨4, 2, ![out 0, out 1, ext, backCt 0 1, back 0]⟩,
   ⟨4, 2, ![out 0, ext, out 1, backCt 0 1, back 0]⟩,
   ⟨4, 2, ![out 0, out 1, back 0, ext, backCt 0 1]⟩,
   ⟨4, 2, ![out 0, out 1, ext, back 0, backCt 0 1]⟩,
   ⟨4, 2, ![out 0, ext, out 1, back 0, backCt 0 1]⟩,
   ⟨4, 2, ![out 0, out 1, back 1, ext, backCt 0 0]⟩,
   ⟨4, 2, ![out 0, out 1, ext, back 1, backCt 0 0]⟩,
   ⟨4, 2, ![out 0, ext, out 1, back 1, backCt 0 0]⟩]

/-- The 17 graphs of order `e⁷` with one photon. -/
def singleList : List LineGraph :=
  [⟨3, 1, ![out 0, line 1, ext, back 0]⟩,
   ⟨3, 1, ![out 0, ext, line 1, back 0]⟩,
   ⟨2, 1, ![outCt 1 0, ext, back 0]⟩,
   ⟨2, 1, ![out 0, extCt 1, back 0]⟩,
   ⟨2, 1, ![out 0, ext, backCt 1 0]⟩,
   ⟨4, 1, ![out 0, line 0, line 0, ext, back 0]⟩,
   ⟨4, 1, ![out 0, line 0, ext, line 0, back 0]⟩,
   ⟨4, 1, ![out 0, ext, line 0, line 0, back 0]⟩,
   ⟨3, 1, ![outCt 0 0, line 0, ext, back 0]⟩,
   ⟨3, 1, ![outCt 0 0, ext, line 0, back 0]⟩,
   ⟨3, 1, ![out 0, line 0, extCt 0, back 0]⟩,
   ⟨3, 1, ![out 0, line 0, ext, backCt 0 0]⟩,
   ⟨3, 1, ![out 0, extCt 0, line 0, back 0]⟩,
   ⟨3, 1, ![out 0, ext, line 0, backCt 0 0]⟩,
   ⟨2, 1, ![outCt 0 0, extCt 0, back 0]⟩,
   ⟨2, 1, ![outCt 0 0, ext, backCt 0 0]⟩,
   ⟨2, 1, ![out 0, extCt 0, backCt 0 0]⟩]

/-- The 11 vertex graphs of order `e⁵`. -/
def twoList : List LineGraph :=
  [⟨4, 2, ![out 0, out 1, back 0, ext, back 1]⟩,
   ⟨4, 2, ![out 0, out 1, ext, back 0, back 1]⟩,
   ⟨4, 2, ![out 0, ext, out 1, back 0, back 1]⟩,
   ⟨4, 2, ![out 0, out 1, back 1, ext, back 0]⟩,
   ⟨4, 2, ![out 0, out 1, ext, back 1, back 0]⟩,
   ⟨4, 2, ![out 0, ext, out 1, back 1, back 0]⟩,
   ⟨3, 1, ![out 0, line 0, ext, back 0]⟩,
   ⟨3, 1, ![out 0, ext, line 0, back 0]⟩,
   ⟨2, 1, ![outCt 0 0, ext, back 0]⟩,
   ⟨2, 1, ![out 0, extCt 0, back 0]⟩,
   ⟨2, 1, ![out 0, ext, backCt 0 0]⟩]

/-- The 5 self-energy graphs of order `e⁴`. -/
def selfList : List LineGraph :=
  [⟨3, 2, ![out 0, out 1, back 0, back 1]⟩,
   ⟨3, 2, ![out 0, out 1, back 1, back 0]⟩,
   ⟨2, 1, ![out 0, line 0, back 0]⟩,
   ⟨1, 1, ![outCt 0 0, back 0]⟩,
   ⟨1, 1, ![out 0, backCt 0 0]⟩]

/-- The 121 vertex graphs of order `e⁷`. -/
def graphThree (i : Fin 121) : LineGraph := (bareList ++ (pairList ++ singleList)).get i

/-- The 11 vertex graphs of order `e⁵`. -/
def graphTwo (i : Fin 11) : LineGraph := twoList.get i

/-- The 5 self-energy graphs of order `e⁴`. -/
def graphSelf (i : Fin 5) : LineGraph := selfList.get i

/-- No graph occurs twice. -/
theorem graph_injective : Function.Injective graphThree ∧ Function.Injective graphTwo ∧
    Function.Injective graphSelf := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Every counterterm in `graphThree` has level `0` or `1`, and in the two other lists level `0`. -/
theorem graph_level : (∀ i j, ((graphThree i).step j).level ≤ 1) ∧
    (∀ i j, ((graphTwo i).step j).level = 0) ∧ ∀ i j, ((graphSelf i).step j).level = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The number of pairs of a graph and one of its photons, and of pairs of a graph and one of its
counterterms. -/
theorem graph_count :
    (∑ i, (graphThree i).c = 275 ∧ ∑ i, (graphThree i).ctSites.card = 83) ∧
    (∑ i, (graphTwo i).c = 17 ∧ ∑ i, (graphTwo i).ctSites.card = 5) ∧
    ∑ i, (graphSelf i).c = 7 ∧ ∑ i, (graphSelf i).ctSites.card = 3 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide +kernel

end QED.FourLoop.Rows

end
