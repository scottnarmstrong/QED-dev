/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelTwo
public import QED.FourLoop.LoopB.LabelTemplates

/-!
# Certificates with multipliers that do not contain `d`

A label that diverges at `d = 4` must cancel exactly, and for a label that converges it is enough
that its coefficient vanishes at `d = 4`. If the multipliers do not contain `d`, the coefficient of
each label is `c₀ + c₁ (d - 4)`, and both conditions are tested in a box with two orders in `d - 4`.

* `reducesIn_two`: **the certificate proves a reduction** modulo `d - 4`, and the labels of the
  remainder satisfy `conv`. Its box `P` with `E = 2` does the arithmetic; the multipliers and the
  conclusion belong to the box `P.free` with `E = 1`.

The label of every term of every row is in the lists, except terms whose exact coefficient is zero.
So a term with the coefficient `d - 4` at a divergent label is found by the test.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert
open QED.Algebra.RowCert.ByLabel (Labs R20 Term)
open QED.DimReg.GaussCert (MTab)

/-- **With these tests the certificate proves a reduction modulo `d - 4`, and the labels of the
remainder satisfy `conv`.** The hypotheses are those of `reduces_of_sources`, with these changes:

* `two`: the box has two orders in `d - 4`;
* `rows`, `blocks`: the multipliers are tested with `P.cfgFree`, so they do not contain `d`;
* `deg`: the coefficients of the blocks have at most the degree one in `d`;
* `run`: the sum for a label is zero modulo `(d - 4) ^ 2`, or it is zero modulo `d - 4` and the
  label satisfies `conv`. -/
theorem reducesIn_two {P : Box} {fr : Bool} {p : PTab} {t : MTab} {T₀ : Tab} {zero : ℕ → Bool}
    {l : ℕ → List (ℕ × Side)} {m nT nR nB : ℕ}
    (box : P.ok = true) (two : P.E = 2) (free : fr = true → P.D + 1 ≤ P.S)
    (parts : p.Of T₀) (moves : MovesGood P ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) t)
    {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)} {tr N Wt : ℕ}
    {T : BT Term} {dT : B32 (B8 Term)}
    (noTerm : ∀ i, blockAt i dT = .none) {L : BT Src} {dL : B32 (B8 Src)} {d' nO : ℕ}
    {n i₀ : ℕ} {s : ℕ → Side}
    (count : N = n + ((List.range m).flatMap l).length)
    (rows : ∀ j < N, ByLabel.RowGood P.cfgFree (infs p t n i₀ nO fun o => L.at dL (2 ^ d' / 2) o)
      j (R.at dR tr j))
    (weight : ∑ j ∈ range N, (infs p t n i₀ nO (fun o => L.at dL (2 ^ d' / 2) o)
      (R.at dR tr j).tpl).ws (R.at dR tr j).κ = Wt)
    (blocks : ByLabel.blocksOk (P.cfgFree) (R.at dR tr) ((List.range m).flatMap l) n
      (nR + i₀) = true)
    (terms : ByLabel.termsOk T nT = true)
    (srcs : srcsOk fr p t (fun x => T.at dT 2048 x) nT nR nB L d' nO = true)
    (sides : ∀ i < nB, blockSrcOk P (fun x => T.at dT 2048 x) (fun o => L.at dL (2 ^ d' / 2) o)
      nR i (s i) = true)
    (mine : ∀ (i : ℕ) (hi : i < ((List.range m).flatMap l).length),
      i₀ + i < nB ∧ ((List.range m).flatMap l)[i].2 = s (i₀ + i))
    (deg : ByLabel.degOk ((List.range m).flatMap l) = true)
    {K : ℕ} {b W : ℕ → ℕ} {ls : ℕ → List Labs} {conv : ℕ → Bool}
    (run : ∀ i < K, ByLabel.checkBy (ByLabel.act P.cfg R dR tr T dT)
      (ByLabel.zeroBy P.cfg.isZ P.free.cfg.isZ (ByLabel.zeroR conv))
      (ByLabel.zeroR zero) ((N + 1) * 2 ^ 20) (b i) (b (i + 1)) (W i) (ls i) = true)
    (start : R20 ≤ b 0 + 1) (stop : b K < R20 + 2 ^ 64) (total : Wt ≤ ∑ i ∈ range K, W i) :
    ReducesIn P.free ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14))
      (fun L => conv L = true) l m :=
  (reducesBy_of_sources box (IsMul.norm_free box) (labelTest_two box two deg conv) free parts moves
    noTerm count rows weight blocks terms srcs sides mine run start stop total).mono
      fun _ h => h.2.1

end QED.FourLoop.LoopB.Families

end
