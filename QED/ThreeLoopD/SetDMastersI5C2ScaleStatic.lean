/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2ScaleHPL
public import QED.ThreeLoopD.SetDMastersI5C2ScaleEndpoint
public import QED.ThreeLoopD.SetDMastersI5C2OuterEndpointWords
import QED.Polylog.HPLLowWeight

/-!
# Scalar factors and outer words on the radial alphabet

Four scalar factors are HPLs at the squared scale. Constant periods
and the rational residue remain scalar tags. Shuffle multiplication
combines them with the compiled upper-endpoint words.
-/

public section

open Set Real QED.Polylog
open QED.Polylog.HPL

namespace QED.ThreeLoopD

open I5C2ScaleTerm

/-- Radial words for the varying outer scalar factors, with periods left as parameters. -/
@[expose] def i5C2ScalarExpansion : I5C2OuterScalar → List I5C2ScaleTerm
  | .logP => i5C2HplScale [.zero]
  | .logY => scale (-1) (i5C2HplScale [.one])
  | .logOneAddP => i5C2HplScale [.negOne]
  | .negLi2P => scale (-1) (i5C2HplScale [.zero, .negOne])
  | a => ofScalars [(1, [a])]

theorem eval_i5C2ScalarExpansion {s : ℝ} (hs : s ∈ Ioo 0 1) (a : I5C2OuterScalar) :
    eval (i5C2ScalePeriods (I5C2OuterScalar.value s .residueRatio)) s (i5C2ScalarExpansion a) =
      I5C2OuterScalar.value s a := by
  have hsq : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
  cases a <;>
    simp [i5C2ScalarExpansion, eval_scale, eval_i5C2HplScale hs, eval_ofScalars,
      I5C2Pole.i5HplSq, I5C2OuterScalar.value, i5C2ScalePeriods, i5C2EvalSum,
      hpl_zero, hpl_one hsq, hpl_negOne hsq, hpl_zero_negOne hsq, Li_two]

/-- The product of expanded scalar factors as a radial word sum. -/
@[expose] def i5C2MonomialExpansion : List I5C2OuterScalar → List I5C2ScaleTerm
  | [] => [(1, [], [])]
  | a :: m => mul (i5C2ScalarExpansion a) (i5C2MonomialExpansion m)

theorem eval_i5C2MonomialExpansion {s : ℝ} (hs : s ∈ Ioo 0 1) (m : List I5C2OuterScalar) :
    eval (i5C2ScalePeriods (I5C2OuterScalar.value s .residueRatio)) s (i5C2MonomialExpansion m) =
      (m.map (I5C2OuterScalar.value s)).prod := by
  induction m with
  | nil => simp [i5C2MonomialExpansion, I5C2ScaleTerm.eval, coefficient]
  | cons a m ih =>
    simp only [i5C2MonomialExpansion, eval_mul hs, eval_i5C2ScalarExpansion hs, ih,
      List.map_cons, List.prod_cons]

/-- Compile a rational outer term by expanding its scalar and endpoint factors. -/
@[expose] def i5C2CompileOuterTerm (n : ℕ) (p : I5C2OuterTerm) : List I5C2ScaleTerm :=
  scale p.1 (mul (i5C2MonomialExpansion p.2.1) (I5C2Pole.endpointExpansion n p.2.2))

/-- The compiled endpoint sum on the radial alphabet. -/
@[expose] def i5C2CompileOuter (n : ℕ) (L : List I5C2OuterTerm) : List I5C2ScaleTerm :=
  L.flatMap (i5C2CompileOuterTerm n)

/-- An outer word can be used if it converges and its deletion data exist. -/
@[expose] def i5C2CompileReady (n : ℕ) (p : I5C2OuterTerm) : Bool :=
  decide (p.2.2.head? ≠ some .one) && I5C2Pole.endpointReady n p.2.2

theorem eval_i5C2CompileOuter {s : ℝ} (hs : s ∈ Ioo 0 1) (n : ℕ)
    (L : List I5C2OuterTerm) (hL : L.all (i5C2CompileReady n) = true) :
    eval (i5C2ScalePeriods (I5C2OuterScalar.value s .residueRatio)) s (i5C2CompileOuter n L) =
      i5C2EvalOuterAt s (fun w => I5C2Pole.iterated s w 1) L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.all_cons, Bool.and_eq_true, i5C2CompileReady, decide_eq_true_eq] at hL
    obtain ⟨⟨hc, hr⟩, htail⟩ := hL
    have hw : ∀ u, p.2.2 ≠ .one :: u := fun u he => hc (by rw [he]; rfl)
    simp only [i5C2CompileOuter, List.flatMap_cons, eval_append] at ih ⊢
    rw [ih htail, i5C2CompileOuterTerm, eval_scale, eval_mul hs,
      eval_i5C2MonomialExpansion hs,
      ← I5C2Pole.iterated_one_eq_endpointExpansion n p.2.2 _ hw hr hs]
    rfl

end QED.ThreeLoopD
