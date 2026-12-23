/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEFixedTree
public import QED.ChainProof.SetESplit

/-!
# The vertex of one self-energy family of set (e)

The 50 diagrams of set (e) form ten families `f` (a, …, j) of five. A counterterm graph belongs to
the family of the diagrams that it renormalizes:

* each of the 66 graphs with only level-`0` counterterms comes from exactly one diagram, its
  **parent**, by contracting one-loop subgraphs. The parents `parTwoF`, …, `parOneGG` are given as
  pairs (family, segment of the external photon) and are checked below against the photon lines
  `SetEEnum.seChord`: putting a one-loop self-energy on the line of each `fermionCt` and a one-loop
  vertex at each `gaugeCt` gives the parent;
* the five graphs with a level-`1` counterterm belong to several families. Family `f` has the share
  `SetESplit.InnerSplit.share x f k` of the level-`1` counterterm of graph `k`.

`famVertex P Φ D x f` is the resulting vertex of family `f`: five diagrams, the level-`0`
counterterm graphs with parent in `f`, and the five level-`1` graphs at the shares of `f`.
-/

@[expose] public section

open Complex Matrix
open QED.WickModel

namespace QED.ChainProof.SetEFixed

open QED.ChainProof.SetEEnum QED.ChainProof.SetCPauli QED.ChainProof.SetESplit

/-! ### Parents of the graphs with level-`0` counterterms -/

/-- The parent of `seTwoF s j l`. -/
def parTwoF (s : Fin 2) (j : Fin 3) (l : Fin 4) : Fin 10 × Fin 5 :=
  ![![![(4, 2), (4, 0), (6, 0), (1, 0)], ![(4, 3), (6, 3), (6, 1), (1, 1)],
      ![(4, 4), (6, 4), (1, 4), (1, 2)]],
    ![![(7, 2), (7, 0), (9, 0), (7, 0)], ![(7, 3), (9, 3), (9, 1), (7, 1)],
      ![(7, 4), (9, 4), (7, 4), (7, 2)]]] s j l

/-- The parent of `seTwoG s j v`. -/
def parTwoG (s : Fin 2) (j : Fin 3) (v : Fin 5) : Fin 10 × Fin 5 :=
  ![![![(0, 2), (4, 1), (5, 0), (3, 0), (0, 0)], ![(0, 3), (5, 3), (6, 2), (3, 1), (0, 1)],
      ![(0, 4), (5, 4), (3, 4), (1, 3), (0, 2)]],
    ![![(1, 2), (7, 1), (8, 0), (8, 0), (4, 0)], ![(1, 3), (8, 3), (9, 2), (8, 1), (4, 1)],
      ![(1, 4), (8, 4), (8, 4), (7, 3), (4, 2)]]] s j v

/-- The parent of `seOneFF m`. -/
def parOneFF (m : Fin 3) : Fin 10 × Fin 5 := ![(7, 4), (7, 2), (7, 0)] m

/-- The parent of `seOneGF v l`. -/
def parOneGF (v : Fin 3) (l : Fin 2) : Fin 10 × Fin 5 :=
  ![![(1, 4), (1, 2)], ![(7, 3), (7, 1)], ![(4, 2), (4, 0)]] v l

/-- The parent of `seOneGG v`. -/
def parOneGG (v : Fin 3) : Fin 10 × Fin 5 := ![(4, 1), (0, 2), (1, 3)] v

/-! ### The parents are the insertions of one-loop subgraphs -/

/-- A graph of `gauge` vertices on the open line: the position of the external photon and the
photon lines, as pairs of positions counted from the incoming end. -/
abbrev LineGraph : Type := ℕ × Finset (ℕ × ℕ)

/-- Moving the positions of a line graph. -/
def LineGraph.map (e : ℕ → ℕ) (G : LineGraph) : LineGraph :=
  (e G.1, G.2.image fun c => (e c.1, e c.2))

/-- A one-loop self-energy put on the line between the positions `l` and `l + 1`. -/
def putSE (l : ℕ) (G : LineGraph) : LineGraph :=
  let H := LineGraph.map (fun u => if u ≤ l then u else u + 2) G
  (H.1, insert (l + 1, l + 2) H.2)

/-- A one-loop vertex put at the position `v`: its middle vertex takes the photon of `v`. -/
def putVtx (v : ℕ) (G : LineGraph) : LineGraph :=
  let H := LineGraph.map (fun u => if u < v then u else if u = v then v + 1 else u + 2) G
  (H.1, insert (v, v + 2) H.2)

/-- The one-loop vertex. -/
def graphOne : LineGraph := (1, {(0, 2)})

/-- The two-loop skeleton `(s, j)`. -/
def graphTwo (s : Fin 2) (j : Fin 3) : LineGraph :=
  (seExt2 j, Finset.univ.image fun c =>
    ((sePos2 j (seChord2 s c).1 : ℕ), (sePos2 j (seChord2 s c).2 : ℕ)))

/-- The diagram of family `f` with the external photon on segment `j`. -/
def graphThree (d : Fin 10 × Fin 5) : LineGraph :=
  (seExt d.2, Finset.univ.image fun c =>
    ((sePos d.2 (seChord d.1 c).1 : ℕ), (sePos d.2 (seChord d.1 c).2 : ℕ)))

/-- The fifty diagrams are distinct, so each graph below has one parent. -/
theorem graphThree_injective : Function.Injective graphThree := by decide +kernel

theorem parTwoF_spec : ∀ s j l, graphThree (parTwoF s j l) = putSE l (graphTwo s j) := by
  decide +kernel

theorem parTwoG_spec : ∀ s j v, graphThree (parTwoG s j v) = putVtx v (graphTwo s j) := by
  decide +kernel

theorem parOneFF_spec : ∀ m, graphThree (parOneFF m) =
    ![putSE 0 (putSE 0 graphOne), putSE 0 (putSE 1 graphOne), putSE 1 (putSE 1 graphOne)] m := by
  decide +kernel

/-- The self-energy goes first; a vertex after it has moved by two. -/
theorem parOneGF_spec : ∀ v l, graphThree (parOneGF v l) =
    putVtx (if (v : ℕ) ≤ l then v else v + 2) (putSE l graphOne) := by
  decide +kernel

theorem parOneGG_spec : ∀ v, graphThree (parOneGG v) =
    ![putVtx 1 (putVtx 2 graphOne), putVtx 0 (putVtx 2 graphOne),
      putVtx 0 (putVtx 1 graphOne)] v := by
  decide +kernel

/-! ### The family vertex -/

section Vertex

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F)

/-- The five diagrams of family `f`. -/
noncomputable def famDiag (f : Fin 10) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ j, clsVal P Φ D (seDiag f j) 0 p' p μ

/-- The graphs with only level-`0` counterterms whose parent is in family `f`. -/
noncomputable def famCt (f : Fin 10) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (∑ s, ∑ j, ∑ l, if (parTwoF s j l).1 = f then clsVal P Φ D (seTwoF s j l) 0 p' p μ else 0) +
  (∑ s, ∑ j, ∑ v, if (parTwoG s j v).1 = f then clsVal P Φ D (seTwoG s j v) 0 p' p μ else 0) +
  (∑ m, if (parOneFF m).1 = f then clsVal P Φ D (seOneFF m) 0 p' p μ else 0) +
  (∑ v, ∑ l, if (parOneGF v l).1 = f then clsVal P Φ D (seOneGF v l) 0 p' p μ else 0) +
  ∑ v, if (parOneGG v).1 = f then clsVal P Φ D (seOneGG v) 0 p' p μ else 0

/-- The five level-`1` graphs (`SetCPauli.sVal`, graph `k` is `SetCLink.repSk`), each at the share
of family `f` of its own counterterm. -/
noncomputable def famLevelOne (x : InnerSplit) (f : Fin 10) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ k, sVal P Φ (D.withLevel 1 (fun _ => x.share f k) (D.d₃ 1)) p' p μ k

/-- **The vertex of family `f` of set (e)** at fixed `ε`: `1/i` times the sum of the graded values
(G₅) of the five diagrams, of the level-`0` counterterm graphs with parent in `f`, and of the five
level-`1` graphs at the shares of `f` in the split `x`. All the fermionic signs are `+1`
(`SetEEnum.repsE_props`). Apart from `x` it reads only the level `0` of `D`. -/
noncomputable def famVertex (x : InnerSplit) (f : Fin 10) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / I) • (famDiag P Φ D f p' p μ + famCt P Φ D f p' p μ + famLevelOne P Φ D x f p' p μ)

end Vertex

end QED.ChainProof.SetEFixed

end
