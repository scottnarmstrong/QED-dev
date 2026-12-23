/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCLinkClassStd
public import QED.Frozen.ThreeLoop.IsOpenLineOnly

/-!
# Set (e): the 122 representatives of the open-line family at graded order `7`

Helper for the set (e) headline (HE₆), the enumeration step. The selection
`IsOnePI C ∧ IsOpenLineOnly C` (Se₁) at graded order `7` has 122 relabelling orbits: the 50
three-loop diagrams, 71 counterterm graphs and the tree of the level-`2` `gaugeCt`. This file
defines one representative of each; the list by vertex number is `repsE N`. The checks, the
classification and the sum are in the other `SetEEnum*` files.

**Numbering.** Except for the five level-`1` graphs, vertices are numbered along the open line from
the *incoming* end: `Ψ(x) → N - 1 → ⋯ → 1 → 0 → Ψ̄(y)`. This is the incoming-to-outgoing order of
`QED.ThreeLoopE.SetETrace.seTracePhotonOrder`; numbering from `Ψ(x)` would exchange the families
b and e, and d and f. The level-`1` graphs are the set (c) representatives `SetCLink.repS0`, …,
`SetCLink.repS4` themselves, which are numbered from `Ψ(x)`.

| representatives | vertices | loops | classes |
| --- | --- | --- | --- |
| `seDiag f j`: family `f`, external photon on segment `j` | 7 | 3 | 50 |
| `seTwoF s j l`: level-`0` `fermionCt` on line `l` of the skeleton `(s, j)` | 6 | 2 | 24 |
| `seTwoG s j v`: level-`0` `gaugeCt` at vertex `v` of the skeleton `(s, j)` | 5 | 2 | 30 |
| `seOneFF m`: two level-`0` `fermionCt` | 5 | 1 | 3 |
| `seOneGF v l`: level-`0` `gaugeCt` at `v` and `fermionCt` on line `l` | 4 | 1 | 6 |
| `seOneGG v`: level-`0` `gaugeCt` at the two vertices other than `v` | 3 | 1 | 3 |
| `repS0`, `repS1`: level-`1` `fermionCt` | 4 | 1 | 2 |
| `repS2`, `repS3`, `repS4`: level-`1` `gaugeCt` | 3 | 1 | 3 |
| `seTree`: level-`2` `gaugeCt` | 1 | 0 | 1 |

The two-loop skeletons are crossed (`s = 0`) and rainbow (`s = 1`), with the external photon on
segment `j` of the three.
-/

@[expose] public section

open QED.WickModel QED.TwoLoop.Enumeration
open QED.ChainProof.SetCLink (RepC mkSigma mkTau gOne)

namespace QED.ChainProof.SetEEnum

/-- The open line `Ψ(x) → N - 1 → ⋯ → 0 → Ψ̄(y)` through all vertices. -/
def seSigma {N : ℕ} (κ : Fin N → Wick.VertexKind) (h : ∀ t, κ t ≠ .photonCt) :
    Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex κ) :=
  mkSigma ((List.finRange N).reverse.map fun t => ⟨t, h t⟩) []

/-! ### The fifty diagrams -/

/-- The two ends of photon `c` of family `f`, on the six photon vertices of the electron line in
incoming-to-outgoing order (the families are a, …, j). -/
def seChord (f : Fin 10) : Fin 3 → Fin 6 × Fin 6 :=
  ![![(0, 2), (1, 4), (3, 5)],
    ![(0, 2), (1, 5), (3, 4)],
    ![(0, 3), (1, 4), (2, 5)],
    ![(0, 3), (1, 5), (2, 4)],
    ![(0, 4), (1, 2), (3, 5)],
    ![(0, 4), (1, 3), (2, 5)],
    ![(0, 4), (1, 5), (2, 3)],
    ![(0, 5), (1, 2), (3, 4)],
    ![(0, 5), (1, 3), (2, 4)],
    ![(0, 5), (1, 4), (2, 3)]] f

/-- The position of the external photon on segment `j`. -/
def seExt (j : Fin 5) : Fin 7 := j.castSucc.succ

/-- The position of photon vertex `i` when the external photon is on segment `j`. -/
def sePos (j : Fin 5) (i : Fin 6) : Fin 7 := (seExt j).succAbove i

/-- The photon field of vertex `t` of the seven gauge vertices. -/
def seSlot7 (t : Fin 7) : Wick.PhotonSlot (gauges 7) := ⟨t, ⟨0, Nat.one_pos⟩⟩

/-- The photon pairing of family `f` with the external photon on segment `j`. -/
def seTau7 (f : Fin 10) (j : Fin 5) : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot (gauges 7)) :=
  mkTau (seSlot7 (seExt j)) ((List.finRange 3).map fun c =>
    (seSlot7 (sePos j (seChord f c).1), seSlot7 (sePos j (seChord f c).2)))

theorem seTau7_invol : ∀ (f : Fin 10) (j : Fin 5) x,
    seTau7 f j (seTau7 f j x) = x ∧ seTau7 f j x ≠ x := by decide +kernel

/-- **The diagram of family `f` with the external photon on segment `j`** (50 orbits). -/
def seDiag (f : Fin 10) (j : Fin 5) : Contraction 1 1 (gauges 7) :=
  ⟨(seSigma (gauges 7) fun _ h => Wick.VertexKind.noConfusion h, seTau7 f j), seTau7_invol f j⟩

/-! ### One level-`0` counterterm on a two-loop skeleton -/

/-- The photon ends of the two-loop skeletons: crossed (`0`) and rainbow (`1`). -/
def seChord2 (s : Fin 2) : Fin 2 → Fin 4 × Fin 4 :=
  ![![(0, 2), (1, 3)], ![(0, 3), (1, 2)]] s

/-- The position of the external photon on segment `j` of a two-loop skeleton. -/
def seExt2 (j : Fin 3) : Fin 5 := j.castSucc.succ

/-- The position of photon vertex `i` of a two-loop skeleton. -/
def sePos2 (j : Fin 3) (i : Fin 4) : Fin 5 := (seExt2 j).succAbove i

/-- A `gaugeCt` at `v`, and four `gauge` vertices. -/
def seKG (v : Fin 5) : Fin 5 → Wick.VertexKind := fun t => if t = v then .gaugeCt else .gauge

theorem seKG_ne : ∀ v t, seKG v t ≠ .photonCt := by decide

theorem seKG_slots : ∀ v t, 0 < (seKG v t).photonSlots := by decide

/-- The photon field of vertex `t` of `seKG v`. -/
def seSlotG (v t : Fin 5) : Wick.PhotonSlot (seKG v) := ⟨t, ⟨0, seKG_slots v t⟩⟩

/-- The photon pairing of `seTwoG`. -/
def seTauG (s : Fin 2) (j : Fin 3) (v : Fin 5) :
    Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot (seKG v)) :=
  mkTau (seSlotG v (seExt2 j)) ((List.finRange 2).map fun c =>
    (seSlotG v (sePos2 j (seChord2 s c).1), seSlotG v (sePos2 j (seChord2 s c).2)))

theorem seTauG_invol : ∀ s j v x,
    seTauG s j v (seTauG s j v x) = x ∧ seTauG s j v x ≠ x := by decide +kernel

/-- **The two-loop skeleton `(s, j)` with a `gaugeCt` at vertex `v`** (30 orbits). -/
def seTwoG (s : Fin 2) (j : Fin 3) (v : Fin 5) : Contraction 1 1 (seKG v) :=
  ⟨(seSigma (seKG v) (seKG_ne v), seTauG s j v), seTauG_invol s j v⟩

/-- The position of a `fermionCt` on line `l`, between the skeleton vertices `l` and `l + 1`. -/
def seIns (l : Fin 4) : Fin 6 := l.succ.castSucc

/-- A `fermionCt` on line `l` of five `gauge` vertices. -/
def seKF (l : Fin 4) : Fin 6 → Wick.VertexKind :=
  fun t => if t = seIns l then .fermionCt else .gauge

theorem seKF_ne : ∀ l t, seKF l t ≠ .photonCt := by decide

theorem seKF_slots : ∀ l (i : Fin 5), 0 < (seKF l ((seIns l).succAbove i)).photonSlots := by
  decide

/-- The photon field of the skeleton vertex `i` of `seKF l`. -/
def seSlotF (l : Fin 4) (i : Fin 5) : Wick.PhotonSlot (seKF l) :=
  ⟨(seIns l).succAbove i, ⟨0, seKF_slots l i⟩⟩

/-- The photon pairing of `seTwoF`. -/
def seTauF (s : Fin 2) (j : Fin 3) (l : Fin 4) :
    Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot (seKF l)) :=
  mkTau (seSlotF l (seExt2 j)) ((List.finRange 2).map fun c =>
    (seSlotF l (sePos2 j (seChord2 s c).1), seSlotF l (sePos2 j (seChord2 s c).2)))

theorem seTauF_invol : ∀ s j l x,
    seTauF s j l (seTauF s j l x) = x ∧ seTauF s j l x ≠ x := by decide +kernel

/-- **The two-loop skeleton `(s, j)` with a `fermionCt` on line `l`** (24 orbits). -/
def seTwoF (s : Fin 2) (j : Fin 3) (l : Fin 4) : Contraction 1 1 (seKF l) :=
  ⟨(seSigma (seKF l) (seKF_ne l), seTauF s j l), seTauF_invol s j l⟩

/-! ### Two level-`0` counterterms on the one-loop vertex -/

/-- A `gauge` vertex at `v` and two `gaugeCt`. -/
def seKGG (v : Fin 3) : Fin 3 → Wick.VertexKind := fun t => if t = v then .gauge else .gaugeCt

theorem seKGG_ne : ∀ v t, seKGG v t ≠ .photonCt := by decide

theorem seKGG_slots : ∀ v t, 0 < (seKGG v t).photonSlots := by decide

/-- The photon field of vertex `t` of `seKGG v`. -/
def seSlotGG (v t : Fin 3) : Wick.PhotonSlot (seKGG v) := ⟨t, ⟨0, seKGG_slots v t⟩⟩

theorem seTauGG_invol : ∀ v x,
    mkTau (seSlotGG v 1) [(seSlotGG v 0, seSlotGG v 2)]
      (mkTau (seSlotGG v 1) [(seSlotGG v 0, seSlotGG v 2)] x) = x ∧
    mkTau (seSlotGG v 1) [(seSlotGG v 0, seSlotGG v 2)] x ≠ x := by decide +kernel

/-- **The one-loop vertex with `gaugeCt` at the two vertices other than `v`** (3 orbits). -/
def seOneGG (v : Fin 3) : Contraction 1 1 (seKGG v) :=
  ⟨(seSigma (seKGG v) (seKGG_ne v), mkTau (seSlotGG v 1) [(seSlotGG v 0, seSlotGG v 2)]),
    seTauGG_invol v⟩

/-- The position of a `fermionCt` on line `l` of the one-loop vertex. -/
def seIns1 (l : Fin 2) : Fin 4 := l.succ.castSucc

/-- A `fermionCt` on line `l` and a `gaugeCt` at the skeleton vertex `v`. -/
def seKGF (v : Fin 3) (l : Fin 2) : Fin 4 → Wick.VertexKind :=
  fun t => if t = seIns1 l then .fermionCt else
    if t = (seIns1 l).succAbove v then .gaugeCt else .gauge

theorem seKGF_ne : ∀ v l t, seKGF v l t ≠ .photonCt := by decide

theorem seKGF_slots : ∀ v l (i : Fin 3),
    0 < (seKGF v l ((seIns1 l).succAbove i)).photonSlots := by decide

/-- The photon field of the skeleton vertex `i` of `seKGF v l`. -/
def seSlotGF (v : Fin 3) (l : Fin 2) (i : Fin 3) : Wick.PhotonSlot (seKGF v l) :=
  ⟨(seIns1 l).succAbove i, ⟨0, seKGF_slots v l i⟩⟩

theorem seTauGF_invol : ∀ v l x,
    mkTau (seSlotGF v l 1) [(seSlotGF v l 0, seSlotGF v l 2)]
      (mkTau (seSlotGF v l 1) [(seSlotGF v l 0, seSlotGF v l 2)] x) = x ∧
    mkTau (seSlotGF v l 1) [(seSlotGF v l 0, seSlotGF v l 2)] x ≠ x := by decide +kernel

/-- **The one-loop vertex with a `gaugeCt` at `v` and a `fermionCt` on line `l`** (6 orbits). -/
def seOneGF (v : Fin 3) (l : Fin 2) : Contraction 1 1 (seKGF v l) :=
  ⟨(seSigma (seKGF v l) (seKGF_ne v l),
    mkTau (seSlotGF v l 1) [(seSlotGF v l 0, seSlotGF v l 2)]), seTauGF_invol v l⟩

/-- Two `fermionCt` on the lines of the one-loop vertex: both on line `0` (`m = 0`), one on each
(`m = 1`), both on line `1` (`m = 2`). -/
def seKFF (m : Fin 3) : Fin 5 → Wick.VertexKind :=
  ![![.gauge, .fermionCt, .fermionCt, .gauge, .gauge],
    ![.gauge, .fermionCt, .gauge, .fermionCt, .gauge],
    ![.gauge, .gauge, .fermionCt, .fermionCt, .gauge]] m

/-- The position of the skeleton vertex `i` of `seKFF m`. -/
def sePosFF (m : Fin 3) : Fin 3 → Fin 5 := ![0, ![3, 2, 1] m, 4]

theorem seKFF_ne : ∀ m t, seKFF m t ≠ .photonCt := by decide

theorem seKFF_slots : ∀ m i, 0 < (seKFF m (sePosFF m i)).photonSlots := by decide

/-- The photon field of the skeleton vertex `i` of `seKFF m`. -/
def seSlotFF (m i : Fin 3) : Wick.PhotonSlot (seKFF m) := ⟨sePosFF m i, ⟨0, seKFF_slots m i⟩⟩

theorem seTauFF_invol : ∀ m x,
    mkTau (seSlotFF m 1) [(seSlotFF m 0, seSlotFF m 2)]
      (mkTau (seSlotFF m 1) [(seSlotFF m 0, seSlotFF m 2)] x) = x ∧
    mkTau (seSlotFF m 1) [(seSlotFF m 0, seSlotFF m 2)] x ≠ x := by decide +kernel

/-- **The one-loop vertex with two `fermionCt`** (3 orbits). -/
def seOneFF (m : Fin 3) : Contraction 1 1 (seKFF m) :=
  ⟨(seSigma (seKFF m) (seKFF_ne m), mkTau (seSlotFF m 1) [(seSlotFF m 0, seSlotFF m 2)]),
    seTauFF_invol m⟩

/-! ### The tree -/

/-- One `gaugeCt`. -/
def seKTree : Fin 1 → Wick.VertexKind := fun _ => .gaugeCt

/-- The level-`2` grading. -/
def seLevelTwo {N : ℕ} (κ : Fin N → Wick.VertexKind) : Graded.Grading κ := fun _ => 2

/-- **The tree graph of one `gaugeCt`**, used at level `2`. -/
def seTree : Contraction 1 1 seKTree :=
  ⟨(seSigma seKTree (by decide), mkTau ⟨0, ⟨0, by decide⟩⟩ []), by decide +kernel⟩

/-! ### The list by vertex number -/

/-- The set (e) representatives with `N` vertices: kinds, contraction and grading. -/
def repsE : (N : ℕ) → List (RepC N)
  | 7 => (List.finRange 10).flatMap fun f => (List.finRange 5).map fun j =>
      ⟨gauges 7, seDiag f j, 0⟩
  | 6 => (List.finRange 2).flatMap fun s => (List.finRange 3).flatMap fun j =>
      (List.finRange 4).map fun l => ⟨seKF l, seTwoF s j l, 0⟩
  | 5 => ((List.finRange 2).flatMap fun s => (List.finRange 3).flatMap fun j =>
      (List.finRange 5).map fun v => ⟨seKG v, seTwoG s j v, 0⟩) ++
      (List.finRange 3).map fun m => ⟨seKFF m, seOneFF m, 0⟩
  | 4 => ((List.finRange 3).flatMap fun v => (List.finRange 2).map fun l =>
      ⟨seKGF v l, seOneGF v l, 0⟩) ++
      [⟨SetCLink.kS0, SetCLink.repS0, gOne _⟩, ⟨SetCLink.kS1, SetCLink.repS1, gOne _⟩]
  | 3 => ((List.finRange 3).map fun v => ⟨seKGG v, seOneGG v, 0⟩) ++
      [⟨SetCLink.kS2, SetCLink.repS2, gOne _⟩, ⟨SetCLink.kS3, SetCLink.repS3, gOne _⟩,
        ⟨SetCLink.kS4, SetCLink.repS4, gOne _⟩]
  | 1 => [⟨seKTree, seTree, seLevelTwo _⟩]
  | _ => []

theorem repsE_length : (repsE 7).length = 50 ∧ (repsE 6).length = 24 ∧ (repsE 5).length = 33 ∧
    (repsE 4).length = 8 ∧ (repsE 3).length = 6 ∧ (repsE 1).length = 1 := by decide

theorem repsE_eq_nil {N : ℕ} (h1 : N ≠ 1) (h3 : N ≠ 3) (h4 : N ≠ 4) (h5 : N ≠ 5) (h6 : N ≠ 6)
    (h7 : N ≠ 7) : repsE N = [] := by
  unfold repsE
  split <;> simp_all

/-- A property of all representatives is checked one vertex number at a time. -/
theorem repsE_cases {N : ℕ} (P : ∀ N, RepC N → Prop) (h1 : ∀ R ∈ repsE 1, P 1 R)
    (h3 : ∀ R ∈ repsE 3, P 3 R) (h4 : ∀ R ∈ repsE 4, P 4 R) (h5 : ∀ R ∈ repsE 5, P 5 R)
    (h6 : ∀ R ∈ repsE 6, P 6 R) (h7 : ∀ R ∈ repsE 7, P 7 R) : ∀ R ∈ repsE N, P N R := by
  by_cases e1 : N = 1
  · subst e1; exact h1
  by_cases e3 : N = 3
  · subst e3; exact h3
  by_cases e4 : N = 4
  · subst e4; exact h4
  by_cases e5 : N = 5
  · subst e5; exact h5
  by_cases e6 : N = 6
  · subst e6; exact h6
  by_cases e7 : N = 7
  · subst e7; exact h7
  rw [repsE_eq_nil e1 e3 e4 e5 e6 e7]
  simp

end QED.ChainProof.SetEEnum

end
