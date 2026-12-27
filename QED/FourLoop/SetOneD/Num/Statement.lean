/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.GroupTheoremFinal
public import QED.FourLoop.SetOneD.ElectronFanPiece
public import QED.FourLoop.SetOneD.ElectronMassTables
public import QED.DimReg.DilVal
public import QED.Quadrature.LimitSystemResult
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Decimals of group I(d): definitions and statements

The coefficient of group I(d) is `∫₀¹ (1 - y) U (y² / (1 - y)) dy` with the function
`U = renormalized` of the squared momentum (`coefficientId_eq_renormalized`). The tables of the
loops have a dimension `d` as a parameter. For `d < 4` the function `renormalizedAt M d` is given
by the same formula as `U`, with the tables at `d` divided by a power of `Γ(3 - d / 2)` and with a
rational function of `d` in place of the integral of the first mass counterterm.

For irrational `d` the loops are combinations of finitely many integrals `Label.val` with
rational coefficients (`WordTwo`, `WordOne`, `WordNone`, `Relations`, `Slope`). Certificates lead
to the data `Reduction`: a linear system in `s` for combinations of master integrals, one of which
is `renormalizedAt M d - z insertOne d`. Here `insertOne` is the loop with one mass insertion and
`z` is a number, the finite part of a mass counterterm. Because it is split off, all data of the
system are rational. The identities for these data are stated near `d = 4`, locally uniformly in
`s > 0` (`Near`), because their denominators may vanish at some `s > 0` for `d < 4`.
In the limit `d → 4` it becomes a system for `U - z insertOne 4` (`exists_solution`), which is
integrated numerically (`Numbers`); the integral of `z insertOne 4` is added at the end.
`decimals` and `decimals_of_words` prove the bound for the coefficient from these propositions.

The propositions of this file are the steps from the tables to the decimals. They are definitions
of what has to be proved, not theorems, unless a theorem says so.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Interval
open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine QED.FourLoop.Nested
open QED.ChainProof.SetEThree (posT)
open QED.TwoLoop.UnitVPLink (photonVar)
open QED.FourLoop.QuenchedLoop.Copies QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

/-! ### The renormalized function in four dimensions -/

/-- **The renormalized function** of the squared momentum `s`: the three-loop polarization of one
closed electron loop, without the terms of order zero and one in `s`, divided by `s`. -/
def renormalized (s : ℝ) : ℝ := ∫ t in quadrant, copyDensity 1 t s

/-- The integral of the first mass counterterm without its singular part. -/
def shiftInt : ℝ := ∫ a in Ioi (0 : ℝ), restShift a

/-- The integral of the second mass counterterm without its singular parts. -/
def shiftTwoInt : ℝ := ∫ t in quadrant, restShiftTwo massRatio t

/-- The coefficient is a one-dimensional integral of the renormalized function. -/
theorem coefficientId_eq_renormalized : coefficientId =
    ∫ y in Ioo (0 : ℝ) 1, (1 - y) * renormalized (photonVar y) := by
  rw [coefficientId_eq_integral, Measure.volume_eq_prod, setIntegral_prod _ density_integrable]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
  simp only
  rw [integral_const_mul]
  rfl

/-- The renormalized function grows at most like `√s`. -/
theorem renormalized_growth : Growth renormalized := by
  obtain ⟨_, _, h⟩ := remainders_exist
  exact parts_growth h 0

/-! ### The tables in the dimension `d` -/

/-- **The piece of a table in the dimension `d`** with `N` parameters of lines. For `d = 4` it is
`Fan.piece`. -/
def pieceAt {N : ℕ} (S : Data) (d s : ℝ) (α : Fin N → ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..s, (s - u) * (S.dens (d : ℂ) (Fan.point α √u)).re) / (8 * s)

/-- The piece of a table, integrated over its `N` parameters. -/
def tableInt (N : ℕ) (S : Data) (d s : ℝ) : ℝ := ∫ α in posT N, pieceAt S d s α

/-- The factor `Γ(3 - d / 2)` of one loop momentum. It is `1` at `d = 4`. -/
def loopGamma (d : ℝ) : ℝ := Real.Gamma (3 - d / 2)

/-- The sum of the loops with two photons, divided by the factors `loopGamma`, where `F` selects
terms of the tables. -/
def photonTwo (F : Data → Data) (d s : ℝ) : ℝ :=
  (1 / 48 * ∑ i, (classCount i : ℝ) * tableInt 8 (F (classTable i)) d s) / loopGamma d ^ 3

/-- The sum of the loops with one photon and one mass insertion for the tables `M`, divided by the
factors `loopGamma`, where `F` selects terms of the tables. -/
def photonOne (M : List (Letter 1) → Data) (F : Data → Data) (d s : ℝ) : ℝ :=
  (1 / 12 * ∑ l ∈ loopWords 1 1, tableInt 6 (F (M l)) d s) / loopGamma d ^ 2

/-- The loop with one mass insertion and no photon in the dimension `d`, divided by
`loopGamma d`. -/
def insertOne (d s : ℝ) : ℝ :=
  4 * (d - 1) / 3 * ∫ x in (0 : ℝ)..1, x * (1 - x) * ((1 + x * (1 - x) * s) ^ (d / 2 - 3) - 1)

/-- The loop with two mass insertions and no photon in the dimension `d`, divided by
`loopGamma d`. -/
def insertTwo (d s : ℝ) : ℝ :=
  -(4 * (d - 1) / 3) *
    ∫ x in (0 : ℝ)..1, x * (1 - x) * ((3 - d / 2) * (1 + x * (1 - x) * s) ^ (d / 2 - 4) -
      1 / 2 * (1 + x * (1 - x) * s) ^ (d / 2 - 3) - (5 - d) / 2)

/-- A rational function of `d` in place of `shiftInt`, with the value `3 / 8` at `d = 4`. -/
def shiftRat (d : ℝ) : ℝ := (d - 1) * (6 - d) / (2 * (d - 3) * (d - 2) * d)

/-- **The renormalized function with the tables in the dimension `d`.** -/
def renormalizedAt (M : List (Letter 1) → Data) (d s : ℝ) : ℝ :=
  photonTwo id d s - shiftRat d * photonOne M id d s + shiftRat d ^ 2 * insertTwo d s +
    shiftTwoInt * insertOne d s

/-! ### Statements about the tables -/

/-- **The tables `M` at `d = 4`**: they have the values of the tables `oneTable`, as a whole and
for each of the two terms. Below `d = 4` the values differ, because the traces of `oneTable` are
taken at `d = 4`. -/
def MassTablesAtFour (M : List (Letter 1) → Data) : Prop :=
  ∀ l ∈ loopWords 1 1, ∀ (n : ℕ) (α : Fin n → ℝ),
    (M l).dens 4 α = (oneTable l).dens 4 α ∧
    (only (M l) 0).dens 4 α = (only (oneTable l) 0).dens 4 α ∧
    (only (M l) 1).dens 4 α = (only (oneTable l) 1).dens 4 α

/-- **The integral of the first mass counterterm** without its singular part. -/
def ShiftValue : Prop := shiftInt = 3 / 8

/-- **The loops without photon at `d = 4`.** -/
def InsertionsAtFour : Prop :=
  ∀ s, 0 < s → insertOne 4 s = nonePart 1 s ∧ insertTwo 4 s = nonePart 2 s

/-- **The limit `d → 4` of the tables**, locally uniformly for `s > 0`. -/
def TablesLimit (M : List (Letter 1) → Data) : Prop :=
  TendstoLocallyUniformlyOn (renormalizedAt M) renormalized (𝓝[<] 4) (Ioi 0)

/-- For small `s > 0` the function `f` is the sum of the power series with the coefficients `u`. -/
def HasSeries (f : ℝ → ℝ) (u : ℕ → ℝ) : Prop :=
  ∃ ρ, 0 < ρ ∧ ∀ s, 0 < s → s < ρ → HasSum (fun k => u k * s ^ k) (f s)

/-- **The Taylor series at `s = 0`** of the renormalized function has the coefficients `u`, and
they are the limits `d → 4` of the coefficients in the dimension `d`. -/
def SeriesLimit (M : List (Letter 1) → Data) (u : ℕ → ℝ) : Prop :=
  HasSeries renormalized u ∧ ∃ w : ℝ → ℕ → ℝ,
    (∀ᶠ d in 𝓝[<] 4, HasSeries (renormalizedAt M d) (w d)) ∧
    ∀ k, Tendsto (fun d => w d k) (𝓝[<] 4) (𝓝 (u k))

/-! ### The dimensions -/

/-- The irrational dimensions between `4 - 1 / 6` and `4`. -/
def Dims : Set ℝ := {d | 4 - 1 / 6 < d ∧ d < 4 ∧ Irrational d}

/-- The limit `d → 4` through the dimensions `Dims`. -/
def toFour : Filter ℝ := 𝓝[Dims] 4

instance : toFour.NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  obtain ⟨d, h1, h2, h3⟩ := exists_irrational_btwn
    (show (4 : ℝ) - min ε (1 / 6) < 4 from sub_lt_self _ (lt_min hε (by norm_num)))
  refine ⟨d, ⟨by have := min_le_right ε (1 / 6); linarith, h3, h1⟩, ?_⟩
  rw [Real.dist_eq, abs_of_pos (by linarith)]
  linarith [min_le_left ε (1 / 6)]

instance : toFour.IsCountablyGenerated := by unfold toFour; infer_instance

theorem toFour_le : toFour ≤ 𝓝[<] 4 := nhdsWithin_mono _ fun _ h => h.2.1

theorem toFour_dims : ∀ᶠ d in toFour, d ∈ Dims := self_mem_nhdsWithin

/-! ### The subtraction terms in the dimension `d` -/

/-- The factor of the subtraction term of an inner loop with one photon, divided by
`loopGamma d`. -/
def shiftAt (d : ℝ) : ℝ := -(4 * (d - 1)) / ((4 - d) * (d - 2) * d)

/-- **The subtraction terms of the inner loops**, for the sums over the words and for one function
`ρ` of `d`: they are the loops with mass insertions, with the factors `shiftAt` and `ρ`. -/
def Subtraction (M : List (Letter 1) → Data) (ρ : ℝ → ℝ) : Prop :=
  ∀ d ∈ Dims, ∀ s, 0 < s →
    photonTwo id d s = photonTwo (only · 0) d s + shiftAt d * photonOne M (only · 0) d s +
      shiftAt d ^ 2 * insertTwo d s + ρ d * insertOne d s ∧
    photonOne M id d s = photonOne M (only · 0) d s +
      shiftAt d * (2 * insertTwo d s + insertOne d s)

/-- The four factors with which the loops without subtraction terms enter in
`renormalizedAt M d - z insertOne d`. -/
def factor (ρ : ℝ → ℝ) (z d : ℝ) : Fin 4 → ℝ :=
  ![1, shiftAt d - shiftRat d, (shiftAt d - shiftRat d) ^ 2,
    ρ d - shiftAt d * shiftRat d + shiftTwoInt - z]

/-- The second factor is a simple rational function. -/
theorem shiftAt_sub {d : ℝ} (h : 3 < d) (h' : d < 4) :
    shiftAt d - shiftRat d = -(d - 1) / (2 * (4 - d) * (d - 3)) := by
  have h1 : 4 - d ≠ 0 := by linarith
  have h2 : d - 3 ≠ 0 := by linarith
  have h3 : d - 2 ≠ 0 := by linarith
  have h4 : d ≠ 0 := by linarith
  rw [shiftAt, shiftRat]
  field_simp
  ring

/-- **The poles and the finite part of the last factor** at `d = 4`: with the finite part `z`
subtracted it is `a / (4 - d)² + b / (4 - d)` up to a function with the limit zero. -/
def FactorLimit (ρ : ℝ → ℝ) (a b z : ℝ) : Prop :=
  Tendsto (fun d => factor ρ z d 3 - a / (4 - d) ^ 2 - b / (4 - d)) toFour (𝓝 0)

/-- The four sums of loops without subtraction terms: two photons, one photon and one mass
insertion, two mass insertions, one mass insertion. -/
def bareLoop (M : List (Letter 1) → Data) (d s : ℝ) : Fin 4 → ℝ :=
  ![photonTwo (only · 0) d s, photonOne M (only · 0) d s, insertTwo d s, insertOne d s]

theorem renormalizedAt_eq {M : List (Letter 1) → Data} {ρ : ℝ → ℝ} (h : Subtraction M ρ)
    {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) (z : ℝ) :
    renormalizedAt M d s - z * insertOne d s = ∑ w, factor ρ z d w * bareLoop M d s w := by
  obtain ⟨h1, h2⟩ := h d hd s hs
  simp only [renormalizedAt, h1, h2, factor, bareLoop, Fin.sum_univ_four, Matrix.cons_val]
  ring

/-! ### Values of integrals with numerators -/

/-- **A sector**: the number of loop momenta; the lines, with the squared mass and the
coefficients of the loop momenta and of the external momentum (last); the scalar products
`p i · p j` that occur as numerators, by the numbers of the momenta. -/
structure Sector where
  loops : ℕ
  lines : List (ℕ × List ℤ)
  dots : List (ℕ × ℕ)

/-- **A label**: a sector, the powers of the lines as denominators, which are at least `1`, and the
powers of the scalar products `p i · p j` (without a factor `2`) as numerators. -/
structure Label where
  sector : Sector
  den : List ℕ
  num : List ℕ

namespace Label

/-- The quadratic form of the exponent, for the parameters `x` of the lines and, after them, of the
scalar products. The last momentum is the external one. -/
def form (S : Sector) (x : ℕ → ℝ) : Matrix (Fin (S.loops + 1)) (Fin (S.loops + 1)) ℝ :=
  fun i j => (∑ k ∈ Finset.range S.lines.length, let v := (S.lines.getD k (0, [])).2
      x k * v.getD i 0 * v.getD j 0) +
    ∑ k ∈ Finset.range S.dots.length, let p := S.dots.getD k (0, 0)
      x (S.lines.length + k) * ((if (i : ℕ) = p.1 ∧ (j : ℕ) = p.2 then 1 else 0) +
        if (i : ℕ) = p.2 ∧ (j : ℕ) = p.1 then 1 else 0) / 2

/-- The integral over the loop momenta of the exponential of the lines and scalar products in the
dimension `d`, with the measure `π ^ (-d / 2) dᵈp`, at the squared external momentum `s`. -/
def gauss (S : Sector) (d s : ℝ) (x : ℕ → ℝ) : ℝ :=
  let Q := form S x
  let U := Q.submatrix Fin.castSucc Fin.castSucc
  let b : Fin S.loops → ℝ := fun i => Q i.castSucc (Fin.last _)
  U.det ^ (-d / 2) * Real.exp (-(∑ k ∈ Finset.range S.lines.length,
    ((S.lines.getD k (0, [])).1 : ℝ) * x k) -
      s * (Q (Fin.last _) (Fin.last _) - b ⬝ᵥ U⁻¹.mulVec b))

/-- Minus the partial derivative in each of the variables of a list. -/
def lower : List ℕ → ((ℕ → ℝ) → ℝ) → (ℕ → ℝ) → ℝ
  | [], F => F
  | k :: l, F => fun x => -deriv (fun t => lower l F (Function.update x k t)) (x k)

/-- The variables of the scalar products, each as often as its power. -/
def slots (l : Label) : List ℕ :=
  (List.range l.num.length).flatMap fun k =>
    List.replicate (l.num.getD k 0) (l.sector.lines.length + k)

/-- **The density of a label** in the parameters of the lines. -/
def dens (l : Label) (d s : ℝ) (x : Fin l.sector.lines.length → ℝ) : ℝ :=
  (∏ i, x i ^ (l.den.getD i 0 - 1) / (l.den.getD i 0 - 1).factorial) *
    lower l.slots (gauss l.sector d s) fun k => if h : k < _ then x ⟨k, h⟩ else 0

open Classical in
/-- **The value of a label** in the dimension `d` at the squared momentum `s`: the integral of its
density, extended by dilations to divergent integrals (`DilVal.HasVal`), and `0` if the density has
no value. -/
def val (l : Label) (d s : ℝ) : ℝ :=
  if h : ∃ v, DimReg.DilVal.HasVal (fun x => (l.dens d s x : ℂ)) v then h.choose.re else 0

/-- The value is the one of `HasVal`. -/
theorem val_eq {l : Label} {d s v : ℝ}
    (h : DimReg.DilVal.HasVal (fun x => (l.dens d s x : ℂ)) (v : ℂ)) : l.val d s = v := by
  have h' : ∃ v, DimReg.DilVal.HasVal (fun x => (l.dens d s x : ℂ)) v := ⟨_, h⟩
  rw [val, dite_eq_left h', h'.choose_spec.unique h, Complex.ofReal_re]

end Label

/-! ### Linear combinations of values -/

/-- A label at the momentum `s`, or at rest, that is at `s = 0`. -/
structure Point where
  label : Label
  rest : Bool

/-- The value of a point, divided by a factor `loopGamma d` for each loop momentum. -/
def Point.val (p : Point) (d s : ℝ) : ℝ :=
  p.label.val d (if p.rest then 0 else s) / loopGamma d ^ p.label.sector.loops

/-- **A linear combination of values** with coefficients that depend on `d` and `s`. -/
abbrev Comb : Type := List ((ℝ → ℝ → ℝ) × Point)

/-- The value of a linear combination. -/
def Comb.val (E : Comb) (d s : ℝ) : ℝ := (E.map fun t => t.1 d s * t.2.val d s).sum

/-- **The function `F` is the linear combination `E`** in the dimensions `Dims`. -/
def Expands (F : ℝ → ℝ → ℝ) (E : Comb) : Prop := ∀ d ∈ Dims, ∀ s, 0 < s → F d s = E.val d s

/-- **A word with two photons as a combination of values**: `s` times the integral of term 0 of the
table of the class `i`, divided by the factors `loopGamma`. If `H` is the function of the word with
`H'' = (term 0) / 8`, this is `H s - H 0 - s H' 0`; the last two terms are the values at rest. -/
def WordTwo (i : Fin 8) (E : Comb) : Prop :=
  Expands (fun d s => s * tableInt 8 (only (classTable i) 0) d s / loopGamma d ^ 3) E

/-- **A word with one photon and one mass insertion as a combination of values.** -/
def WordOne (M : List (Letter 1) → Data) (l : List (Letter 1)) (E : Comb) : Prop :=
  Expands (fun d s => s * tableInt 6 (only (M l) 0) d s / loopGamma d ^ 2) E

/-- **The loops without photon as combinations of values.** -/
def WordNone (E₁ E₂ : Comb) : Prop := Expands insertOne E₁ ∧ Expands insertTwo E₂

/-- **Relations**: the combinations of a list vanish. -/
def Relations (L : List Comb) : Prop := ∀ E ∈ L, Expands (fun _ _ => 0) E

/-- **The derivative of a value** in `s` is the combination `E`. -/
def Slope (p : Point) (E : Comb) : Prop :=
  ∀ d ∈ Dims, ∀ s, 0 < s → HasDerivAt (p.val d) (E.val d s) s

/-! ### The closed system -/

/-- **The relation `R` holds near `d = 4`, locally uniformly in `s > 0`**: for `d` in `Dims` close
to `4` and `s` close to `s₀`, for each `s₀ > 0`. A common denominator of the coefficients may have
zeros `s > 0` for `d < 4` that tend to `0` for `d → 4`, so the identities between the coefficients
are not stated for all `d` and `s`. -/
def Near (R : ℝ → ℝ → Prop) : Prop :=
  ∀ s₀, 0 < s₀ → ∀ᶠ p : ℝ × ℝ in toFour ×ˢ 𝓝 s₀, R p.1 p.2

theorem Near.of_forall {R : ℝ → ℝ → Prop} (h : ∀ d ∈ Dims, ∀ s, 0 < s → R d s) : Near R :=
  fun _ h0 => (toFour_dims.prod_mk (lt_mem_nhds h0)).mono fun p hp => h p.1 hp.1 p.2 hp.2

theorem Near.and {R R' : ℝ → ℝ → Prop} (h : Near R) (h' : Near R') :
    Near fun d s => R d s ∧ R' d s :=
  fun s₀ h0 => (h s₀ h0).and (h' s₀ h0)

theorem Near.mono {R R' : ℝ → ℝ → Prop} (h : Near R) (e : ∀ d s, R d s → R' d s) : Near R' :=
  fun s₀ h0 => (h s₀ h0).mono fun p => e p.1 p.2

/-- A relation near `d = 4` holds, for fixed `d`, also at all points near `s`. So an identity
between functions of `s` can be differentiated. -/
theorem Near.eventually {R : ℝ → ℝ → Prop} (h : Near R) : Near fun d s => ∀ᶠ t in 𝓝 s, R d t :=
  fun s₀ h0 => by
    obtain ⟨P, hP, T, hT, e⟩ := Filter.eventually_prod_iff.1 (h s₀ h0)
    exact (hP.prod_mk (eventually_eventually_nhds.2 hT)).mono fun p hp =>
      hp.2.mono fun t ht => e hp.1 ht

/-- **The data of the reduction**: `m` masters; their coefficients `P` in the four sums `bareLoop`;
the matrix `D` of their derivatives; `n` combinations `C` of the masters, the one with the number
`i₀` is the renormalized function without `z insertOne d` (`C` may contain the factors); the matrix
`B` of the system for the combinations, the remainder `R` in terms of the masters, and the limit
`A` of `B`; the orders of the poles of the masters at `d = 4`; the rows `c` near the point `s₀`. -/
structure Reduction where
  m : ℕ
  n : ℕ
  point : Fin m → Point
  P : ℝ → ℝ → Fin 4 → Fin m → ℝ
  i₀ : Fin n
  D : ℝ → ℝ → Fin m → Fin m → ℝ
  C : ℝ → ℝ → Fin n → Fin m → ℝ
  B : ℝ → ℝ → Fin n → Fin n → ℝ
  R : ℝ → ℝ → Fin n → Fin m → ℝ
  A : ℝ → Fin n → Fin n → ℝ
  order : Fin m → ℕ
  c : ℕ → ℝ → Fin n → ℝ
  s₀ : ℝ

namespace Reduction

variable (Q : Reduction)

/-- **The four sums in terms of the masters.** A master may occur in several sums. -/
def Parts (M : List (Letter 1) → Data) : Prop :=
  Near fun d s => ∀ w, bareLoop M d s w = ∑ a, Q.P d s w a * (Q.point a).val d s

/-- **The row `i₀`** has the coefficients of the four sums times the factors. -/
def FirstRow (ρ : ℝ → ℝ) (z : ℝ) : Prop :=
  Near fun d s => ∀ a, Q.C d s Q.i₀ a = ∑ w, factor ρ z d w * Q.P d s w a

/-- **The derivatives of the masters.** -/
def Slopes : Prop :=
  Near fun d s => ∀ a,
    HasDerivAt ((Q.point a).val d) (∑ b, Q.D d s a b * (Q.point b).val d s) s

/-- **The identities between the coefficients**, `C' + C D = B C + R`. A finite check for rational
functions of `d`, `s` and the last factor, whose denominators do not vanish at `d = 4`, `s > 0`. -/
def Closed : Prop :=
  Near fun d s => ∀ i a, HasDerivAt (fun s => Q.C d s i a)
    (∑ j, Q.B d s i j * Q.C d s j a + Q.R d s i a - ∑ b, Q.C d s i b * Q.D d s b a) s

/-- **The orders of the poles of the masters**, locally uniformly in `s`. -/
def MasterPoles : Prop :=
  ∀ a, ∀ s₀, 0 < s₀ → ∃ K, ∀ᶠ p : ℝ × ℝ in toFour ×ˢ 𝓝 s₀,
    |(Q.point a).val p.1 p.2| ≤ K * ((4 - p.1) ^ Q.order a)⁻¹

/-- **The remainder is small**: its coefficients vanish at `d = 4` to a higher order than the poles
of the masters. With `FactorLimit` a finite check for rational functions. -/
def SmallRest : Prop :=
  ∀ i a, ∀ s₀, 0 < s₀ → Tendsto (fun p : ℝ × ℝ => Q.R p.1 p.2 i a * ((4 - p.1) ^ Q.order a)⁻¹)
    (toFour ×ˢ 𝓝 s₀) (𝓝 0)

/-- **The limit of the matrix.** A finite check for rational functions. -/
def MatrixLimit : Prop :=
  ContinuousOn Q.A (Ioi 0) ∧ ∀ i j, ∀ s₀, 0 < s₀ →
    Tendsto (fun p : ℝ × ℝ => Q.B p.1 p.2 i j) (toFour ×ˢ 𝓝 s₀) (𝓝 (Q.A s₀ i j))

/-- **The rows are independent** at `s₀`. A finite check at a rational point over the rational
numbers. -/
def Independent : Prop :=
  0 < Q.s₀ ∧ (∀ᶠ s in 𝓝 Q.s₀, Q.c 0 s = Pi.single Q.i₀ 1) ∧
    (∀ k, k + 1 < Q.n → ∀ᶠ s in 𝓝 Q.s₀,
      HasDerivAt (Q.c k) (fun j => Q.c (k + 1) s j - ∑ i, Q.c k s i * Q.A s i j) s) ∧
    LinearIndependent ℝ (fun k : Fin Q.n => Q.c k Q.s₀)

/-- A solution of the limit system for `s > 0`. -/
def Solves (F : ℝ → Fin Q.n → ℝ) : Prop :=
  ∀ s, 0 < s → HasDerivAt F (fun i => ∑ j, Q.A s i j * F s j) s

/-- The combinations of the masters. -/
def comb (d s : ℝ) (i : Fin Q.n) : ℝ := ∑ a, Q.C d s i a * (Q.point a).val d s

/-- The remainder of the system. -/
def rest (d s : ℝ) (i : Fin Q.n) : ℝ := ∑ a, Q.R d s i a * (Q.point a).val d s

end Reduction

/-! ### The limit of a system of differential equations -/

/-- **The limit of solutions of linear systems**, a general statement. Let `f x` solve
`f' = B x f + r x` near each `s > 0`, for `x` far enough in the filter, where `B x → A` and
`r x → 0` locally uniformly, and let the component `i₀` of `f x` converge locally uniformly
to `U`. The rows `c k` are the functions with `c k · F = (d/ds)ᵏ F i₀` for the solutions `F` of
`F' = A F`. If the first `n` of them are linearly independent at one point `s₀`, then `f x`
converges locally uniformly to a solution of `F' = A F` with the component `U`. -/
def LimitTheorem : Prop :=
  ∀ (n : ℕ) (X : Type) (l : Filter X) [l.NeBot] [l.IsCountablyGenerated]
    (f r : X → ℝ → Fin n → ℝ) (B : X → ℝ → Fin n → Fin n → ℝ) (A : ℝ → Fin n → Fin n → ℝ)
    (i₀ : Fin n) (U : ℝ → ℝ) (c : ℕ → ℝ → Fin n → ℝ) (s₀ : ℝ),
    (∀ s₁, 0 < s₁ → ∀ᶠ p : X × ℝ in l ×ˢ 𝓝 s₁, HasDerivAt (f p.1)
      (fun i => ∑ j, B p.1 p.2 i j * f p.1 p.2 j + r p.1 p.2 i) p.2) →
    TendstoLocallyUniformlyOn B A l (Ioi 0) → ContinuousOn A (Ioi 0) →
    TendstoLocallyUniformlyOn r 0 l (Ioi 0) →
    TendstoLocallyUniformlyOn (fun x s => f x s i₀) U l (Ioi 0) →
    0 < s₀ → (∀ᶠ s in 𝓝 s₀, c 0 s = Pi.single i₀ 1) →
    (∀ k, k + 1 < n → ∀ᶠ s in 𝓝 s₀,
      HasDerivAt (c k) (fun j => c (k + 1) s j - ∑ i, c k s i * A s i j) s) →
    LinearIndependent ℝ (fun k : Fin n => c k s₀) →
    ∃ F : ℝ → Fin n → ℝ, (∀ s, 0 < s → HasDerivAt F (fun i => ∑ j, A s i j * F s j) s) ∧
      (∀ s, 0 < s → F s i₀ = U s) ∧ TendstoLocallyUniformlyOn f F l (Ioi 0)

theorem limitTheorem : LimitTheorem :=
  fun n X l _ _ => QED.Quadrature.LimitSystem.halfline_limit_local n X l

/-- **The certificates**, as an implication: the words in terms of the values, the relations `L`
and the derivatives `T` of some points give the four sums and the derivatives of the masters in
terms of the masters. The points of `T` need not be the masters: if the masters are combinations of
these points, their derivatives follow with the product rule (`Near.eventually`). The hypotheses
hold for all `d` in `Dims` and `s > 0`, the conclusion only near `d = 4` (`Near`), since the
reduction to the masters divides by polynomials in `d` and `s`. The proof is a finite check of
identities between polynomials. -/
def Certificates (Q : Reduction) (M : List (Letter 1) → Data) (E₂ : Fin 8 → Comb)
    (E₁ : List (Letter 1) → Comb) (F₁ F₂ : Comb) (L : List Comb) (T : List (Point × Comb)) : Prop :=
  (∀ i, WordTwo i (E₂ i)) → (∀ l ∈ loopWords 1 1, WordOne M l (E₁ l)) → WordNone F₁ F₂ →
    Relations L → (∀ t ∈ T, Slope t.1 t.2) → Q.Parts M ∧ Q.Slopes

/-! ### The start values and the numbers -/

/-- The number with the rational coefficients `q` of `1`, `ζ(3)`, `π²` and `π² log 2`. -/
def startValue (q : Fin 4 → ℚ) : ℝ :=
  q 0 + q 1 * (riemannZeta 3).re + q 2 * Real.pi ^ 2 + q 3 * (Real.pi ^ 2 * Real.log 2)

/-- The coefficients of the power series of `insertOne 4`. They are rational numbers. -/
def insertCoeff (k : ℕ) : ℝ :=
  if k = 0 then 0 else 4 * ∫ x in (0 : ℝ)..1, x * (1 - x) * (-(x * (1 - x))) ^ k

/-- **The first Taylor coefficients** of the renormalized function without `z insertOne 4` are
combinations of `1`, `ζ(3)`, `π²` and `π² log 2` with the rational coefficients `q`; `u` are the
coefficients of the renormalized function. -/
def StartValues {K : ℕ} (z : ℝ) (u : ℕ → ℝ) (q : Fin K → Fin 4 → ℚ) : Prop :=
  ∀ k : Fin K, u k - z * insertCoeff k = startValue (q k)

/-- **The numbers**: the integral of a solution of the limit system that grows at most like `√s`
and has a Taylor series at `s = 0` with the first coefficients given by `q`. The numerical
integration proves this for the data of `Q` and `q`, without reference to diagrams. -/
def Numbers (Q : Reduction) {K : ℕ} (q : Fin K → Fin 4 → ℚ) (v ε : ℝ) : Prop :=
  ∀ (F : ℝ → Fin Q.n → ℝ) (u : ℕ → ℝ), Q.Solves F → Growth (fun s => F s Q.i₀) →
    HasSeries (fun s => F s Q.i₀) u → (∀ k : Fin K, u k = startValue (q k)) →
    |(∫ y in Ioo (0 : ℝ) 1, (1 - y) * F (photonVar y) Q.i₀) - v| ≤ ε

/-- **The part that is split off**: the factor `z` times an elementary integral. -/
def SplitPart (z v ε : ℝ) : Prop :=
  |z * (∫ y in Ioo (0 : ℝ) 1, (1 - y) * insertOne 4 (photonVar y)) - v| ≤ ε

/-! ### The loop with one mass insertion -/

theorem photonVar_pos {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < photonVar y :=
  div_pos (pow_pos hy.1 2) (sub_pos.mpr hy.2)

/-- A function that grows at most like `√s` is integrable with the weight of the coefficient. -/
theorem weighted_integrable {U : ℝ → ℝ} (h : Growth U) :
    IntegrableOn (fun y => (1 - y) * U (photonVar y)) (Ioo 0 1) := by
  obtain ⟨C, hC⟩ := h
  have hc : ContinuousOn (fun y => (1 - y) * U (photonVar y)) (Ioo 0 1) := by
    intro y hy
    have h1 : ContinuousAt photonVar y := by
      unfold photonVar
      exact (continuousAt_id.pow 2).div (continuousAt_const.sub continuousAt_id)
        (sub_pos.mpr hy.2).ne'
    exact ((continuousAt_const.sub continuousAt_id).mul
      ((hC _ (photonVar_pos hy)).1.continuousAt.comp h1)).continuousWithinAt
  refine Integrable.mono' (integrable_const |C|) (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have h0 : 0 < 1 - y := sub_pos.mpr hy.2
  have h1 := (hC _ (photonVar_pos hy)).2.1
  have h2 : (1 - y) * √(photonVar y) ≤ 1 := by
    have e : photonVar y = (y / (1 - y)) ^ 2 * (1 - y) := by unfold photonVar; field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hy.1 h0).le, ← mul_assoc,
      mul_div_cancel₀ _ h0.ne']
    exact (mul_le_of_le_one_right hy.1.le (Real.sqrt_le_one.mpr (by linarith [hy.1]))).trans
      hy.2.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos h0]
  calc _ ≤ (1 - y) * (|C| * √(photonVar y)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) h0.le
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
    _ = |C| * ((1 - y) * √(photonVar y)) := by ring
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    _ = |C| := mul_one _

/-- The integrand of `insertOne` for all `d` and `s`. -/
theorem insertOne_tendsto {s : ℝ} (hs : 0 < s) :
    ContinuousAt (fun p : ℝ × ℝ => insertOne p.1 p.2) (4, s) := by
  have hX {x : ℝ} (hx : x ∈ Ι (0 : ℝ) 1) : 0 ≤ x * (1 - x) ∧ x * (1 - x) ≤ 1 := by
    rw [uIoc_of_le zero_le_one] at hx
    constructor <;> nlinarith [hx.1, hx.2]
  have hU : ∀ᶠ p : ℝ × ℝ in 𝓝 (4, s), p.1 < 5 ∧ 0 < p.2 :=
    (continuous_fst.continuousAt.tendsto.eventually_lt_const (by norm_num : (4 : ℝ) < 5)).and
      (continuous_snd.continuousAt.tendsto.eventually_const_lt hs)
  refine ContinuousAt.mul (by fun_prop) ?_
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => 1) ?_ ?_
    (by simp) ?_
  · filter_upwards [hU] with p hp
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [hU] with p hp
    refine ae_of_all _ fun x hx => ?_
    obtain ⟨h1, h2⟩ := hX hx
    have h3 : 1 ≤ 1 + x * (1 - x) * p.2 := by nlinarith [mul_nonneg h1 hp.2.le]
    have h4 : (1 + x * (1 - x) * p.2) ^ (p.1 / 2 - 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h3 (by linarith [hp.1])
    have h5 : 0 ≤ (1 + x * (1 - x) * p.2) ^ (p.1 / 2 - 3) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
    exact (mul_le_of_le_one_right h1 (abs_le.mpr ⟨by linarith, by linarith⟩)).trans h2
  · refine ae_of_all _ fun x hx => ?_
    obtain ⟨h1, -⟩ := hX hx
    have h3 : (1 + x * (1 - x) * s) ≠ 0 := by positivity
    refine continuousAt_const.mul (ContinuousAt.sub ?_ continuousAt_const)
    exact ContinuousAt.rpow (by fun_prop) (by fun_prop) (Or.inl h3)

/-- `insertOne d` converges to `insertOne 4` locally uniformly. -/
theorem insertOne_limit (z : ℝ) : TendstoLocallyUniformlyOn (fun d s => z * insertOne d s)
    (fun s => z * insertOne 4 s) toFour (Ioi 0) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro s hs
  have hc := (insertOne_tendsto (mem_Ioi.mp hs)).tendsto.const_mul z
  have h1 : Tendsto (fun p : ℝ × ℝ => ((4 : ℝ), p.2)) (toFour ×ˢ 𝓝[Ioi 0] s) (𝓝 (4, s)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
  have h2 : Tendsto (fun p : ℝ × ℝ => (p.1, p.2)) (toFour ×ˢ 𝓝[Ioi 0] s) (𝓝 (4, s)) :=
    (tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds
      (tendsto_snd.mono_right nhdsWithin_le_nhds)
  exact ((hc.comp h1).prodMk_nhds (hc.comp h2)).mono_right (nhds_le_uniformity _)

/-- **The power series** of `insertOne 4` at `s = 0`. -/
theorem insertSeries : HasSeries (insertOne 4) insertCoeff := by
  refine ⟨1, one_pos, fun s h0 h1 => ?_⟩
  let g (k : ℕ) (x : ℝ) : ℝ := if k = 0 then 0 else x * (1 - x) * (-(x * (1 - x))) ^ k * s ^ k
  have hX {x : ℝ} (hx : x ∈ Ι (0 : ℝ) 1) : 0 ≤ x * (1 - x) ∧ x * (1 - x) ≤ 1 := by
    rw [uIoc_of_le zero_le_one] at hx
    constructor <;> nlinarith [hx.1, hx.2]
  have hg := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0 : ℝ)) (b := 1) (F := g)
    (f := fun x => x * (1 - x) * ((1 + x * (1 - x) * s) ^ ((4 : ℝ) / 2 - 3) - 1))
    (fun k _ => s ^ k) (fun k => ?_) (fun k => ae_of_all _ fun x hx => ?_)
    (ae_of_all _ fun x _ => summable_geometric_of_lt_one h0.le h1) (by simp)
    (ae_of_all _ fun x hx => ?_)
  · have e : insertOne 4 s = 4 * ∫ x in (0 : ℝ)..1,
        x * (1 - x) * ((1 + x * (1 - x) * s) ^ ((4 : ℝ) / 2 - 3) - 1) := by
      rw [insertOne]; norm_num
    rw [e]
    refine (hg.mul_left 4).congr_fun fun k => ?_
    by_cases hk : k = 0
    · simp [g, insertCoeff, hk]
    · simp only [g, insertCoeff, hk, ite_false, intervalIntegral.integral_mul_const]
      ring
  · refine Continuous.aestronglyMeasurable ?_
    by_cases hk : k = 0
    · simp only [g, hk, ite_true]; fun_prop
    · simp only [g, hk, ite_false]; fun_prop
  · obtain ⟨h2, h3⟩ := hX hx
    by_cases hk : k = 0
    · simp [g, hk]
    · simp only [g, hk, ite_false]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Real.norm_of_nonneg h2,
        Real.norm_of_nonneg h0.le]
      exact mul_le_of_le_one_left (pow_nonneg h0.le k)
        ((mul_le_of_le_one_right h2 (pow_le_one₀ h2 h3)).trans h3)
  · obtain ⟨h2, h3⟩ := hX hx
    have h5 : |-(x * (1 - x) * s)| < 1 := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg h2 h0.le)]
      nlinarith
    have h6 := ((hasSum_geometric_of_abs_lt_one h5).sub (hasSum_ite_eq 0 (1 : ℝ))).mul_left
      (x * (1 - x))
    have e : (4 : ℝ) / 2 - 3 = -1 := by norm_num
    rw [e, Real.rpow_neg_one]
    rw [sub_neg_eq_add] at h6
    refine h6.congr_fun fun k => ?_
    by_cases hk : k = 0
    · simp [g, hk]
    · simp only [g, hk, ite_false, sub_zero]
      rw [show -(x * (1 - x) * s) = -(x * (1 - x)) * s by ring, mul_pow, mul_assoc _ (_ ^ k)]

/-! ### The chain -/

namespace Reduction

variable {Q : Reduction} {M : List (Letter 1) → Data} {ρ : ℝ → ℝ} {z : ℝ}

/-- The combination number `i₀` is the renormalized function in the dimension `d` without
`z insertOne d`. -/
theorem comb_first (h1 : Subtraction M ρ) (h2 : Q.Parts M) (h3 : Q.FirstRow ρ z) :
    Near fun d s => Q.comb d s Q.i₀ = renormalizedAt M d s - z * insertOne d s := by
  refine ((Near.of_forall fun d hd s hs => renormalizedAt_eq h1 hd hs).and
    (h2.and h3)).mono fun d s ⟨e1, e2, e3⟩ => ?_
  simp only [e1, comb, e2, e3, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The system in the dimension `d`.** -/
theorem comb_deriv (h1 : Q.Slopes) (h2 : Q.Closed) : Near fun d s =>
    HasDerivAt (Q.comb d) (fun i => ∑ j, Q.B d s i j * Q.comb d s j + Q.rest d s i) s := by
  refine (h1.and h2).mono fun d s ⟨h1, h2⟩ => hasDerivAt_pi.mpr fun i => ?_
  refine (HasDerivAt.fun_sum fun a _ => (h2 i a).mul (h1 a)).congr_deriv ?_
  have e2 : ∑ a, Q.C d s i a * ∑ b, Q.D d s a b * (Q.point b).val d s =
      ∑ a, (∑ b, Q.C d s i b * Q.D d s b a) * (Q.point a).val d s := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e3 : ∑ j, Q.B d s i j * Q.comb d s j =
      ∑ a, (∑ j, Q.B d s i j * Q.C d s j a) * (Q.point a).val d s := by
    simp only [comb, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_add_distrib, e2, e3, rest, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The remainder tends to zero. -/
theorem rest_tendsto (h1 : Q.MasterPoles) (h3 : Q.SmallRest) {s : ℝ} (hs : 0 < s) (i : Fin Q.n) :
    Tendsto (fun p : ℝ × ℝ => Q.rest p.1 p.2 i) (toFour ×ˢ 𝓝 s) (𝓝 0) := by
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin Q.m)))]
  refine tendsto_finsetSum _ fun a _ => ?_
  obtain ⟨K, hK⟩ := h1 a s hs
  have h4 := (h3 i a s hs).norm.mul_const K
  rw [norm_zero, zero_mul] at h4
  refine squeeze_zero_norm' ?_ h4
  filter_upwards [hK, toFour_dims.prod_inl _] with p e1 e3
  have h0 : 0 < 4 - p.1 := sub_pos.mpr e3.2.1
  rw [norm_mul, norm_mul, norm_inv, norm_pow, Real.norm_of_nonneg h0.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact e1.trans_eq (mul_comm _ _)

/-- **The limit system**: the combinations converge to a solution
of the limit system whose component `i₀` is the renormalized function without `z insertOne 4`. -/
theorem exists_solution (h1 : TablesLimit M) (h2 : Subtraction M ρ) (h3 : Q.Parts M)
    (h7 : Q.FirstRow ρ z) (h4 : Q.Slopes) (h5 : Q.Closed) (h6 : Q.MasterPoles)
    (h8 : Q.SmallRest) (h9 : Q.MatrixLimit) (h10 : Q.Independent) :
    ∃ F, Q.Solves F ∧ ∀ s, 0 < s → F s Q.i₀ = renormalized s - z * insertOne 4 s := by
  obtain ⟨i1, i2, i3, i4⟩ := h10
  have hB : TendstoLocallyUniformlyOn Q.B Q.A toFour (Ioi 0) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro s hs
    have hA : Tendsto (fun p : ℝ × ℝ => Q.A p.2) (toFour ×ˢ 𝓝[Ioi 0] s) (𝓝 (Q.A s)) :=
      Tendsto.comp (h9.1 s hs) tendsto_snd
    have hB' : Tendsto (fun p : ℝ × ℝ => Q.B p.1 p.2) (toFour ×ˢ 𝓝[Ioi 0] s) (𝓝 (Q.A s)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
        (h9.2 i j s hs).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
    exact (hA.prodMk_nhds hB').mono_right (nhds_le_uniformity _)
  have hr : TendstoLocallyUniformlyOn Q.rest 0 toFour (Ioi 0) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro s hs
    have h : Tendsto (fun p : ℝ × ℝ => Q.rest p.1 p.2) (toFour ×ˢ 𝓝[Ioi 0] s) (𝓝 0) :=
      tendsto_pi_nhds.mpr fun i => (rest_tendsto h6 h8 hs i).mono_left
        (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
    exact (tendsto_const_nhds.prodMk_nhds h).mono_right (nhds_le_uniformity _)
  have hU : TendstoLocallyUniformlyOn (fun d s => Q.comb d s Q.i₀)
      (fun s => renormalized s - z * insertOne 4 s) toFour (Ioi 0) := by
    intro u hu s hs
    have h1' : TendstoLocallyUniformlyOn (renormalizedAt M) renormalized toFour (Ioi 0) :=
      fun u hu s hs => (h1 u hu s hs).imp fun _ h => ⟨h.1, h.2.filter_mono toFour_le⟩
    obtain ⟨t, ht, h⟩ := (h1'.sub (insertOne_limit z)) u hu s hs
    obtain ⟨P, hP, T, hT, e⟩ := Filter.eventually_prod_iff.1 (comb_first h2 h3 h7 s hs)
    refine ⟨t ∩ {y | T y}, inter_mem ht (mem_nhdsWithin_of_mem_nhds hT), ?_⟩
    filter_upwards [h, hP] with d e1 e2 y hy
    rw [e e2 hy.2]
    exact e1 y hy.1
  obtain ⟨F, f1, f2, -⟩ := limitTheorem Q.n ℝ toFour Q.comb Q.rest Q.B Q.A Q.i₀ _ Q.c Q.s₀
    (comb_deriv h4 h5) hB h9.1 hr hU i1 i2 i3 i4
  exact ⟨F, f1, f2⟩

end Reduction

/-- **The decimals of group I(d) from the propositions of this file.** The hypotheses are the
packets of the proof. Only `hN` and `hJ` contain the two parts of the numerical value; they are
statements about the data `Q`, `q` and the number `z`. -/
theorem decimals {M : List (Letter 1) → Data} {ρ : ℝ → ℝ} {z : ℝ} {Q : Reduction} {u : ℕ → ℝ}
    {K : ℕ} {q : Fin K → Fin 4 → ℚ} {v v' ε ε' : ℝ} (h4 : InsertionsAtFour) (hT : TablesLimit M)
    (hS : SeriesLimit M u) (hI : Subtraction M ρ) (hP : Q.Parts M) (hF : Q.FirstRow ρ z)
    (hD : Q.Slopes) (hC : Q.Closed) (hm : Q.MasterPoles) (hR : Q.SmallRest) (hA : Q.MatrixLimit)
    (hc : Q.Independent) (hZ : StartValues z u q) (hN : Numbers Q q v ε) (hJ : SplitPart z v' ε') :
    |coefficientId - (v + v')| ≤ ε + ε' := by
  obtain ⟨F, h1, h2⟩ := Reduction.exists_solution hT hI hP hF hD hC hm hR hA hc
  have hn : Growth (nonePart 1) := noneStatement 1 (Or.inl rfl)
  have hg : Growth fun s => z * insertOne 4 s := (hn.congr fun s hs => (h4 s hs).1).const_mul z
  have hG : Growth fun s => F s Q.i₀ :=
    (renormalized_growth.add (hg.const_mul (-1))).congr fun s hs => by rw [h2 s hs]; ring
  have hu : HasSeries (fun s => F s Q.i₀) fun k => u k - z * insertCoeff k := by
    obtain ⟨r, r0, hr⟩ := hS.1
    obtain ⟨r', r0', hr'⟩ := insertSeries
    refine ⟨min r r', lt_min r0 r0', fun s h0 hs => ?_⟩
    have := (hr s h0 (hs.trans_le (min_le_left _ _))).sub
      ((hr' s h0 (hs.trans_le (min_le_right _ _))).mul_left z)
    simp only [h2 s h0]
    exact this.congr_fun fun k => by ring
  have h3 := hN F _ h1 hG hu hZ
  have e : coefficientId = (∫ y in Ioo (0 : ℝ) 1, (1 - y) * F (photonVar y) Q.i₀) +
      z * ∫ y in Ioo (0 : ℝ) 1, (1 - y) * insertOne 4 (photonVar y) := by
    rw [coefficientId_eq_renormalized, ← integral_const_mul,
      ← integral_add (weighted_integrable hG) ((weighted_integrable hg).congr
        (ae_of_all _ fun y => by ring))]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    simp only [h2 (photonVar y) (photonVar_pos hy)]
    ring
  rw [e, show ∀ a b : ℝ, a + b - (v + v') = (a - v) + (b - v') by intros; ring]
  exact (abs_add_le _ _).trans (add_le_add h3 hJ)

/-- **The decimals of group I(d) from the words, the relations and the certificates.** The
hypotheses are the propositions which the single parts of the proof have to supply. -/
theorem decimals_of_words {M : List (Letter 1) → Data} {ρ : ℝ → ℝ} {a b z : ℝ} {Q : Reduction}
    {E₂ : Fin 8 → Comb} {E₁ : List (Letter 1) → Comb} {F₁ F₂ : Comb} {L : List Comb}
    {T : List (Point × Comb)} {u : ℕ → ℝ} {K : ℕ} {q : Fin K → Fin 4 → ℚ} {v v' ε ε' : ℝ}
    (h4 : InsertionsAtFour) (hT : TablesLimit M) (hS : SeriesLimit M u) (hI : Subtraction M ρ)
    (hz : FactorLimit ρ a b z) (h2 : ∀ i, WordTwo i (E₂ i))
    (h1 : ∀ l ∈ loopWords 1 1, WordOne M l (E₁ l)) (h0 : WordNone F₁ F₂) (hr : Relations L)
    (hs : ∀ t ∈ T, Slope t.1 t.2) (hc : Certificates Q M E₂ E₁ F₁ F₂ L T)
    (hF : Q.FirstRow ρ z) (hC : Q.Closed) (hm : Q.MasterPoles)
    (hR : FactorLimit ρ a b z → Q.SmallRest) (hA : Q.MatrixLimit) (hi : Q.Independent)
    (hZ : StartValues z u q) (hN : Numbers Q q v ε) (hJ : SplitPart z v' ε') :
    |coefficientId - (v + v')| ≤ ε + ε' :=
  decimals h4 hT hS hI (hc h2 h1 h0 hr hs).1 hF (hc h2 h1 h0 hr hs).2 hC hm (hR hz) hA hi hZ hN hJ

end

end QED.FourLoop.QuenchedLoop.Num
end
