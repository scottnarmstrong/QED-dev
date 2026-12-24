/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEEnumReps
public import QED.GradedProof.SE2Classes
public import QED.TwoLoop.RelabelCountertermClasses
public import QED.Frozen.Graded.ContractionValue
public import QED.Frozen.ThreeLoop.NoLoopRemainder
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Set (e): the split of the level-`1` counterterms by inner topology

Helper for the set (e) headline (HE₆), packet P8. The five set (e) graphs with a level-`1`
counterterm (`SetCLink.repS0`, …, `repS4`) are the counterterm graphs of the two-loop subgraphs of
several of the ten families, so the level-`1` data `noLoopRemainder D s` have to be shared. This
file has the definitions; existence, uniqueness and the sum rule are in `SetESplitMain.lean`.

**Inner classes.** `s : Fin 2` is the two-loop skeleton, crossed (`0`) or rainbow (`1`), and
`j : Fin 3` the electron segment carrying the external photon, counted from the incoming end, as for
`SetEEnum.seTwoF`, `seTwoG`. Each class contains its one-loop counterterm insertions, at level `0`:

| inner class | two-loop graph | counterterm graphs |
| --- | --- | --- |
| self-energy, `s = 0` | `X` | `C1`, `C2` (`δ₁` at either end) |
| self-energy, `s = 1` | `R` | `F` (`δ₂`, `δ_m` on the line) |
| vertex `(0, 0)`, `(0, 1)`, `(0, 2)` | `C₊`, `X`, `C₋` | `δ₁` at `v₃`; none; `δ₁` at `v₁` |
| vertex `(1, 0)`, `(1, 1)`, `(1, 2)` | `S₊`, `L`, `S₋` | `F` outgoing; `δ₁` at `v₂`; `F` incoming |

**The split.** `InnerSplit` has one pair `(δ₂, δ_m)` per self-energy class and one `δ₁` per vertex
class: 10 numbers. `IsInnerSplit` says that each class together with its own share of the level-`1`
tree is on shell, respectively charge normalized, separately.

**The family shares** `InnerSplit.share x f k` depend on the family `f` *and* on the level-`1`
graph `k`. One triple per family does not suffice: family d, for instance, contains the vertex class
`(1, 1)` at the outgoing end and `(0, 0)` at the incoming end, and family i has level-`1` parts at
the middle vertex and on the lines but none at the two ends.
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.WickModel (Params Contraction)

namespace QED.ChainProof.SetESplit

/-! ### Conditions on a family of limits -/

/-- The on-shell conditions (Gs₂) at mass `M` for a family `G ε p α β`: a covariant `ε → 0⁺` limit
`A(p²) p̸ + B(p²) M` near the shell, with shell value and slope `0`. -/
def IsShellZero (M : ℝ) (G : ℝ → (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℂ) : Prop :=
  ∃ r > 0, ∃ A B : ℝ → ℂ,
    (∀ p : Fin 4 → ℝ, -(M + r) ^ 2 < Minkowski.dot p p → ∀ α β : Fin 4,
      Tendsto (fun ε : ℝ => G ε p α β) (𝓝[>] 0)
        (𝓝 ((A (Minkowski.dot p p) • Dirac.slash p
          + (B (Minkowski.dot p p) * M) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) α β))) ∧
    A (-M ^ 2) * ((-M : ℝ) : ℂ) + B (-M ^ 2) * M = 0 ∧
    HasDerivAt (fun z : ℝ => A (-z ^ 2) * (z : ℂ) + B (-z ^ 2) * M) 0 (-M)

/-- The charge condition (Gs₃) at mass `M` for a family of vertices `V ε p μ` at `p' = p`: it tends
to `0` between on-shell spinors. -/
def IsChargeZero (M : ℝ) (V : ℝ → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ p : Fin 4 → ℝ, Minkowski.dot p p = -M ^ 2 → 0 < p 0 → ∀ (μ : Fin 4)
    (u w : Fin 4 → ℂ), Dirac.slash p *ᵥ u = -((M : ℂ) • u) →
    w ᵥ* Dirac.slash p = -((M : ℂ) • w) →
    Tendsto (fun ε : ℝ => w ⬝ᵥ (V ε p μ *ᵥ u)) (𝓝[>] 0) (𝓝 0)

/-! ### The inner classes -/

section Inner

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F)

/-- The level-`0` graded value of an inner self-energy contraction at momentum `p`. -/
noncomputable def seVal {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ)
    (p : Fin 4 → ℝ) (α β : Fin 4) : ℂ :=
  Graded.contractionValue P Φ D C 0 ![p] ![p] ![] ![α] ![β] ![]

/-- The level-`0` graded value of an inner vertex contraction at momenta `p'`, `p`. -/
noncomputable def vtxVal {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
    (p' p : Fin 4 → ℝ) (μ α β : Fin 4) : ℂ :=
  Graded.contractionValue P Φ D C 0 (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => α)
    (fun _ => β) (fun _ => μ)

/-- **The inner self-energy class `s`** (crossed, rainbow) with its level-`0` insertions, at fixed
`ε`. -/
noncomputable def innerSE (s : Fin 2) (p : Fin 4 → ℝ) (α β : Fin 4) : ℂ :=
  (1 / I) * ![seVal P Φ D GradedProof.SE2.repX p α β + seVal P Φ D GradedProof.SE2.repC1 p α β +
      seVal P Φ D GradedProof.SE2.repC2 p α β,
    seVal P Φ D GradedProof.SE2.repR p α β + seVal P Φ D GradedProof.SE2.repF p α β] s

/-- The two-loop graph of the inner vertex class `(s, j)`. -/
def innerRep (s : Fin 2) (j : Fin 3) : TwoLoop.Enumeration.Class5 :=
  ![![.Cp, .X, .Cm], ![.Sp, .L, .Sm]] s j

/-- The level-`0` counterterm graph of the inner vertex class `(s, j)`; none for `(0, 1)`. -/
def innerCt (s : Fin 2) (j : Fin 3) : Option TwoLoop.Relabel.CtClass :=
  ![![some .d1At3, none, some .d1At1], ![some .d2Out, some .d1At2, some .d2In]] s j

/-- **The inner vertex class `(s, j)`** with its level-`0` insertion, at fixed `ε`. -/
noncomputable def innerVtx (s : Fin 2) (j : Fin 3) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun α β => (1 / I) * (vtxVal P Φ D (innerRep s j).rep p' p μ α β +
    (innerCt s j).elim 0 fun c => vtxVal P Φ D c.rep p' p μ α β)

end Inner

/-! ### The split -/

/-- The level-`1` shares of the inner classes. -/
@[ext] structure InnerSplit where
  /-- `δ₂` of the inner self-energy class `s` -/
  d₂ : Fin 2 → ℝ
  /-- `δ_m` of the inner self-energy class `s` -/
  dm : Fin 2 → ℝ
  /-- `δ₁` of the inner vertex class `(s, j)` -/
  d₁ : Fin 2 → Fin 3 → ℝ

/-- **The level-`1` split by inner topology**: each inner class of the data `D`, with its own share
of the level-`1` tree graph, satisfies the order-`e⁴` on-shell conditions, respectively the
order-`e⁵` charge condition, of the open-line flavour. Only level `0` of `D` is read. -/
structure IsInnerSplit (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (x : InnerSplit) : Prop where
  /-- the self-energy classes are on shell -/
  se : ∀ s, IsShellZero (Φ.mass Φ.openLine) fun ε p α β =>
    innerSE { P with ε := ε } Φ D s p α β -
      (((P.e ^ 4 * x.d₂ s : ℝ) : ℂ) • Dirac.slash p +
        ((P.e ^ 4 * x.dm s * Φ.mass Φ.openLine : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) α β
  /-- the vertex classes are charge normalized -/
  vtx : ∀ s j, IsChargeZero (Φ.mass Φ.openLine) fun ε p μ =>
    innerVtx { P with ε := ε } Φ D s j p p μ +
      ((P.e ^ 5 * x.d₁ s j : ℝ) : ℂ) • Dirac.gamma μ

/-! ### The family shares -/

/-- The family of the inner vertex class `(s, j)` at the outgoing vertex (`SetCLink.repS2`). -/
def outFam (s : Fin 2) (j : Fin 3) : Fin 10 := ![![0, 2, 5], ![1, 3, 6]] s j

/-- The family of the inner vertex class `(s, j)` at the incoming vertex (`SetCLink.repS4`). -/
def inFam (s : Fin 2) (j : Fin 3) : Fin 10 := ![![3, 2, 0], ![6, 5, 4]] s j

/-- The family of the inner skeleton `s` inside the outer photon: the middle vertex
(`SetCLink.repS3`) and the two lines (`repS0`, `repS1`). Families i and j. -/
def midFam (s : Fin 2) : Fin 10 := ![8, 9] s

namespace InnerSplit

variable (x : InnerSplit)

/-- The part of family `f` of the level-`1` `fermionCt`, as level data `(d₁, d₂, d_m)`. -/
def lineShare (f : Fin 10) : ℝ × ℝ × ℝ :=
  ∑ s, if midFam s = f then (0, x.d₂ s, x.dm s) else 0

/-- The part of family `f` of the level-`1` `gaugeCt` at a vertex with family map `fam`. -/
def vtxShare (fam : Fin 2 → Fin 3 → Fin 10) (f : Fin 10) : ℝ × ℝ × ℝ :=
  ∑ s, ∑ j, if fam s j = f then (x.d₁ s j, 0, 0) else 0

/-- **The share of family `f` in the level-`1` graph `k`** (`SetCLink.repSk`), as level data
`(d₁, d₂, d_m)`; the entries that the graph does not read are `0`. -/
def share (f : Fin 10) (k : Fin 5) : ℝ × ℝ × ℝ :=
  ![x.lineShare f, x.lineShare f, x.vtxShare outFam f, x.vtxShare (fun s _ => midFam s) f,
    x.vtxShare inFam f] k

/-- The sum of all shares, `(∑ d₁, ∑ d₂, ∑ d_m)`. -/
def total : ℝ × ℝ × ℝ := (∑ s, ∑ j, x.d₁ s j, ∑ s, x.d₂ s, ∑ s, x.dm s)

theorem sum_lineShare : ∑ f, x.lineShare f = (0, x.total.2) := by
  simp only [lineShare, total]
  rw [Finset.sum_comm]
  simp [Fin.sum_univ_two]

theorem sum_vtxShare (fam : Fin 2 → Fin 3 → Fin 10) :
    ∑ f, x.vtxShare fam f = (x.total.1, 0, 0) := by
  simp only [vtxShare, total]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin 10)))]
  simp [Fin.sum_univ_two, Fin.sum_univ_three]

/-- **The family shares of a level-`1` graph add up to the entries that the graph reads**:
`(0, d₂, d_m)` on the two lines, `(d₁, 0, 0)` at the three vertices. -/
theorem sum_share (k : Fin 5) : ∑ f, x.share f k =
    if (k : ℕ) < 2 then (0, x.total.2) else (x.total.1, 0, 0) := by
  fin_cases k <;> simp [share, sum_lineShare, sum_vtxShare]

end InnerSplit

/-! ### The family maps are the insertions of the inner skeletons -/

/-- An unordered pair of positions. -/
def pr (a b : ℕ) : Finset ℕ := {a, b}

/-- The photon lines of family `f`. -/
def chords (f : Fin 10) : Finset (Finset ℕ) :=
  Finset.univ.image fun c => pr (SetEEnum.seChord f c).1 (SetEEnum.seChord f c).2

/-- The photon lines of the inner skeleton `s` at the positions `e 0, …, e 3`, and the line of the
outer photon. -/
def glued (s : Fin 2) (e : Fin 4 → ℕ) (a b : ℕ) : Finset (Finset ℕ) :=
  insert (pr a b) (Finset.univ.image fun c =>
    pr (e (SetEEnum.seChord2 s c).1) (e (SetEEnum.seChord2 s c).2))

/-- At the incoming vertex the inner graph takes the positions `0, …, 4`, its open photon at
`j + 1` ending at `5`. -/
theorem chords_inFam : ∀ s j, chords (inFam s j) =
    glued s (fun i => ((SetEEnum.sePos2 j i : Fin 5) : ℕ)) (j + 1) 5 := by decide

/-- At the outgoing vertex the inner graph takes the positions `1, …, 5`, its open photon at
`j + 2` ending at `0`. -/
theorem chords_outFam : ∀ s j, chords (outFam s j) =
    glued s (fun i => ((SetEEnum.sePos2 j i : Fin 5) : ℕ) + 1) (j + 2) 0 := by decide

/-- Inside the outer photon `(0, 5)` the inner skeleton takes the positions `1, …, 4`. -/
theorem chords_midFam : ∀ s, chords (midFam s) = glued s (fun i => (i : ℕ) + 1) 0 5 := by decide

end QED.ChainProof.SetESplit

end
