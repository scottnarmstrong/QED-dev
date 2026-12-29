/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.IntegrationByPartsRows
public import QED.FourLoop.GroupV.Hosts
public import QED.DimReg.GaussCert.LineOrder

/-!
# Certificate Files

What Lean checks in a certificate file, how files share closing rows, and how the target is
represented.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV Finset Filter Topology QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)
open scoped Asymptotics
namespace QED.FourLoop.GroupV.Relations
/-! ### 1. Labels in range, closing rows -/
/-- The label `L` of a table is in range for hosts with `N` lines: its family is in the list, the
powers of the lines are from -5 to 8
and the powers of the other variables from -5 to 0. -/
def labIn (N : ℕ) (fam : List ℕ) (L : ℕ) : Bool :=
  decide (L < 2 ^ 117) && decide (L / 2 ^ 112 < fam.length) && (List.range 14).all fun a => decide
      (3 ≤ L / 2 ^ (8 * a) % 256) && decide (L / 2 ^ (8 * a) % 256 ≤ if a < N then 16 else 8)
/-- **The test of a chunk of closing rows** with the labels `Ls`: one term with the coefficient 1 in
each row, and all labels are in range. -/
def closeOk (N : ℕ) (fam : List ℕ) (c : ℕ) (a : Dat) (Ls : List ℕ) : Bool :=
  decide (a.s = [.I 1 (ones 384 32) 0 0 0]) && decide (a.st = 2) && decide (a.c6 = 0) && decide (a.D
      = 0) && decide (Ls.length = a.n) && decide (a.n ≤ 32) &&
  decide (a.U = ((List.range a.n).map fun r => (Ls.getD r 0 * 2 ^ 16 + (32 * c + r) * 2 ^ 146) * 2 ^
      (384 * r)).sum) && Ls.all (labIn N fam)
/-- A chunk which does not exist has rows with the value 0. -/
theorem none_row {T : Tr} {c : ℕ} (h : (dat T c).s = []) (V : ℕ → ℂ) (e : ℂ) (r : ℕ) : rowSum T V e
    c r = 0 := by
  refine sum_eq_zero fun p hp => absurd (mem_allPl.1 (mem_filter.1 hp).1).2.1 ?_
  rw [(mem_filter.1 hp).2.1, h]; exact Nat.not_lt_zero _

/-! ### 2. The labels with a coefficient different from 0 are in range -/
/-- What a label of the hosts must satisfy so that the bound of the pole is known. -/
def LabOk (κ : ℕ) : Prop := κ / 16 ^ 14 < 17 ∧ ∀ a < 14, 11 ≤ a → dgt κ a ≤ 6
/-- **The test of the powers of the other variables** (once for each template): a term which raises
the power of a variable that is not a line
has only factors with the power of this variable; so it is zero if the power is zero. -/
def relLab (N : ℕ) (gs : List (List Ln)) : Bool :=
  gs.all fun l => l.all fun u => (List.range 14).all fun a => decide (a < N) || decide (upAt u.up a
      ≤ 0) || (decide (u.c = 0) && u.f.all fun w => decide (w.1 = a))
/-! ### 3. One file -/
/-- What a chunk of a table is: relations of integration by parts, moves, or closing rows with their
labels. -/
inductive Info where
  | rel (k : Fin 17) (i j : ℕ) (A B : ℤ) (s cE f : ℕ) (gs : List (List Ln))
  | move (m : Chg) (w : ℕ) (A B : ℤ) (f1 f0 gb : ℕ) (grp : List (ℕ × ℕ × ℕ)) (gs : List (List LnM))
  | close (Ls : List ℕ)
/-- The labels of the closing rows of a chunk. -/
def Info.labs : Info → List ℕ
  | .close Ls => Ls
  | _ => []
/-- **All tests for the chunk `c` with the numbers `a`.** The problem is `prob` at `z = 1`. -/
def ChunkOk (fam : List ℕ) (c : ℕ) (a : Dat) : Info → Prop
  | .rel k i j A B s cE f gs => (i < 4 ∧ j ≤ 4 ∧ fam.getD f 0 = k) ∧ relOk prob k (scal k) i j A B s
      a.st cE gs a.s = true ∧ relLab 11 gs = true ∧ seedOk s f c a = true
  | .move m w A B f1 f0 gb grp gs => (m.k < 17 ∧ m.k' < 17 ∧ prob.ChgOk m ∧ fam.getD f1 0 = m.k ∧
      fam.getD f0 0 = m.k') ∧ a.im = imF a.st gb grp ∧
      moveOk m w A B f0 gb grp a.st gs a.s = true ∧ seedM m w f1 c a = true
  | .close Ls => closeOk 11 fam c a Ls = true
/-- A table with the hosts of its families and a description of its chunks. -/
structure File where
  T : Tr
  fam : List ℕ
  info : ℕ → Option Info
/-- **What Lean checks for one file.** -/
structure File.Good (F : File) : Prop where
  right : Right F.T
  fam_lt : ∀ k ∈ F.fam, k < 17
  chunk : ∀ c < NC, match F.info c with
    | some x => ChunkOk F.fam c (dat F.T c) x
    | none => (dat F.T c).s = []
/-- The labels of the closing rows of the chunk `c`. -/
def File.labs (F : File) (c : ℕ) : List ℕ := ((F.info c).map Info.labs).getD []
/-- The sum of the closing rows: multiplier times value of the label; `val` are the values of the
labels of the hosts. -/
noncomputable def File.closing (F : File) (val : ℕ → ℂ) (e : ℂ) : ℂ :=
  ∑ c ∈ range NC, ∑ r ∈ range 32, mu F.T c r e * ((F.labs c)[r]?).elim 0 fun L => val (unp F.fam L)
/-- The values of the labels: the integrals of the hosts at `z = 1`. -/
noncomputable def val (d : ℝ) (κ : ℕ) : ℂ := prob.packVal 14 d 1 κ
/-! ### 4. Several files -/
/-- The chunk `c'` of the table `J` repeats the closing rows of the chunk `c` of `F`: the same
labels of the hosts, the same multipliers. -/
def Same (F J : File) (c c' : ℕ) : Prop :=
  c' < NC ∧ (F.labs c).map (unp F.fam) = (J.labs c').map (unp J.fam) ∧ (dat F.T c).v = (dat J.T
      c').v
/-- **What Lean checks for the closing rows of all files together**: the tables `J x` have only
closing rows. `φ i c = (x, c')` is the chunk `c'` of the table `J x`
which repeats the chunk `c` of the file `i`; the other chunks of these tables are the set `R`. Since
each `J x` is an accepted table, the sum of the multipliers is zero for each label. -/
structure Joined {ι κ : Type} [Fintype ι] [Fintype κ] (F : ι → File) (J : κ → File) (φ : ι → ℕ → κ ×
    ℕ) (R : Finset (κ × ℕ)) : Prop where
  good : ∀ x, (J x).Good
  only : ∀ x, ∀ c < NC, ∀ y, (J x).info c = some y → ∃ Ls, y = .close Ls
  same : ∀ i, ∀ c < NC, (F i).labs c ≠ [] → Same (F i) (J (φ i c).1) c (φ i c).2
  inj : ∀ i, ∀ c < NC, ∀ i', ∀ c' < NC, (F i).labs c ≠ [] → (F i').labs c' ≠ [] → φ i c = φ i' c' →
      i = i' ∧ c = c'
  rest : ∀ x, ∀ c' < NC, (x, c') ∈ R ↔ ∀ i, ∀ c < NC, (F i).labs c ≠ [] → φ i c ≠ (x, c')
  small : ∀ x ∈ R, x.2 < NC
/-- The sum of the remaining closing rows, those of the target and of the final integrals. -/
noncomputable def restSum {κ : Type} (J : κ → File) (R : Finset (κ × ℕ)) (val : ℕ → ℂ) (e : ℂ) : ℂ
    :=
  ∑ x ∈ R, ∑ r ∈ range 32, mu (J x.1).T x.2 r e * (((J x.1).labs x.2)[r]?).elim 0 fun L => val (unp
      (J x.1).fam L)
/-! ### 5. Zero sectors, the target -/
/-- **The test of a label of a zero sector** of the host `κ / 16^14`. -/
def zeroLab (κ : ℕ) : Bool :=
  if h : κ / 16 ^ 14 < 17 then ((List.range 14).all fun a => decide (a < 11) || decide (dgt κ a ≤
      6)) &&
    (zeros ⟨κ / 16 ^ 14, h⟩).any fun z => (List.range 11).all fun i => z.1.testBit i || decide (dgt
        κ i ≤ 6) else false
/-- The value of a polynomial in `e` from the list of its coefficients. -/
def ev (P : List ℤ) (e : ℂ) : ℂ := P.foldr (fun x y => x + e * y) 0
/-- The coefficient `i` of the product of two polynomials. -/
def mulC (P Q : List ℤ) (i : ℕ) : ℤ := ((List.range (i + 1)).map fun j => P.getD j 0 * Q.getD (i -
    j) 0).sum
/-- **The test of an expansion**: `Den * num / den`, a rational function of `e = d - 4`, has the
orders `-11` to `4` with the coefficients `g`; `v` is the order of `den`. -/
def expOk (Den : ℤ) (num den : List ℤ) (v : ℕ) (g : List ℤ) : Bool :=
  decide (g.length = 16) && ((List.range v).all fun i => decide (den.getD i 0 = 0)) && decide
      (den.getD v 0 ≠ 0) &&
  (List.range (16 + v)).all fun i => decide ((if 11 ≤ i then Den * num.getD (i - 11) 0 else 0) =
      mulC den g i)
end QED.FourLoop.GroupV.Relations
