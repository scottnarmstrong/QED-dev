/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI15KValFourHxHarmonic
public import QED.ThreeLoopD.SetDMastersI15KValFourHxValues
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Rational replay of signed endpoint expansions

The harmonic transport expansion can be computed without operations on
real numbers. The shuffle-regularized integration constants are substituted
into normalized rational polynomials at each step.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopD

private def i15Hx4SignInt : I15Hx4Letter → ℤ
  | .zero => 1
  | .one => -1
  | .pos | .neg => 0

private theorem i15Hx4_sign_cast (a : I15Hx4Letter) :
    (i15Hx4SignInt a : ℝ) = i15Hx4Sign a := by
  cases a <;> norm_num [i15Hx4SignInt, i15Hx4Sign]

private theorem i15Hx4_sign_prod (w : List I15Hx4Letter) :
    (((w.map i15Hx4SignInt).prod : ℤ) : ℝ) = (w.map i15Hx4Sign).prod := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [List.map_cons, List.prod_cons, Int.cast_mul, i15Hx4_sign_cast, ih]

private def i15Hx4PolyBoundary (w : List I15Hx4Letter) : I15Hx4Polynomial :=
  i15Hx4PolyScale ((w.map i15Hx4SignInt).prod : ℚ)
    (i15Hx4PolySubstitute i15Hx4RegConstants (i15Hx4PolyHpl (w.map i15Hx4Harmonic)))

private def i15Hx4PolyTransport (q : I15Hx4Weights) (P : I15Hx4Polynomial) : I15Hx4Polynomial :=
  i15Hx4PolyAdd (i15Hx4PolyScale q.1 (i15Hx4PolyPrefix .zero P))
    (i15Hx4PolyAdd (i15Hx4PolyScale q.2.1 (i15Hx4PolyPrefix .one P))
      (i15Hx4PolyScale q.2.2 (i15Hx4PolyPrefix .negOne P)))

private def i15Hx4PolyFuel : ℕ → List I15Hx4Letter → I15Hx4Polynomial
  | 0, _ => i15Hx4PolyRat 1
  | n + 1, w =>
    let P := (i15Hx4EndpointTerms w).foldr
      (fun cw P => i15Hx4PolyAdd (i15Hx4PolyTransport cw.1 (i15Hx4PolyFuel n cw.2)) P) []
    i15Hx4PolyAdd (i15Hx4PolyBoundary w)
      (i15Hx4PolyAdd (i15Hx4PolyScale (-1) (i15Hx4PolySubstitute i15Hx4RegConstants P)) P)

/-- Rational coefficient polynomial of the convergent signed endpoint. -/
def i15Hx4EndpointPoly (w : List I15Hx4Letter) : I15Hx4Polynomial :=
  i15Hx4PolyFuel w.length w

private noncomputable def i15Hx4CoeffValue (u : ℝ) (F : List Letter → ℝ)
    (P : I15Hx4Polynomial) : ℝ :=
  i15Hx4PolyLinearValue
    (fun m => (m.constants.map I15Hx4Constant.value).prod * u ^ m.degree * F m.word) P

private theorem i15Hx4PolyBoundary_value (u : ℝ) (F : List Letter → ℝ)
    (w : List I15Hx4Letter) (hw : w.head? ≠ some .one) :
    i15Hx4CoeffValue u F (i15Hx4PolyBoundary w) =
      F [] * ((w.map i15Hx4Sign).prod * hpl (w.map i15Hx4Harmonic) 1) := by
  have hw' : (w.map i15Hx4Harmonic).head? ≠ some .one := by
    cases w with
    | nil => simp
    | cons a w => cases a <;> simp [i15Hx4Harmonic] at hw ⊢
  simp only [i15Hx4CoeffValue, i15Hx4PolyBoundary, i15Hx4PolyLinearValue_scale,
    i15Hx4PolyLinearValue_substitute, Rat.cast_intCast, i15Hx4_sign_prod,
    i15Hx4RegConstants_correct]
  simp only [i15Hx4PolyLinearValue, i15Hx4PolyHpl, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_nil, pow_zero, Rat.cast_one, one_mul, add_zero,
    hplReg_eq_hpl_one hw']
  ring

private theorem i15Hx4PolyTransport_value (u : ℝ) (F : List Letter → ℝ)
    (q : I15Hx4Weights) (P : I15Hx4Polynomial) (L : List (ℝ × List Letter))
    (h : ∀ G, i15Hx4CoeffValue u G P = (L.map fun t => t.1 * G t.2).sum) :
    i15Hx4CoeffValue u F (i15Hx4PolyTransport q P) =
      ((i15Hx4HarmonicPrefix q L).map fun t => t.1 * F t.2).sum := by
  have hp (b : Letter) :
      i15Hx4CoeffValue u F (i15Hx4PolyPrefix b P) =
        (L.map fun t => t.1 * F (b :: t.2)).sum := by
    rw [← h (fun w => F (b :: w))]
    simp only [i15Hx4CoeffValue, i15Hx4PolyPrefix, i15Hx4PolyLinearValue, List.map_map,
      Function.comp_def]
  simp only [i15Hx4PolyTransport, i15Hx4CoeffValue, i15Hx4PolyLinearValue_add,
    i15Hx4PolyLinearValue_scale, Rat.cast_intCast]
  change (q.1 : ℝ) * i15Hx4CoeffValue u F (i15Hx4PolyPrefix .zero P) +
    ((q.2.1 : ℝ) * i15Hx4CoeffValue u F (i15Hx4PolyPrefix .one P) +
    (q.2.2 : ℝ) * i15Hx4CoeffValue u F (i15Hx4PolyPrefix .negOne P)) = _
  simp only [hp, i15Hx4HarmonicPrefix, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, mul_assoc, List.sum_map_mul_left]
  ring

private theorem i15Hx4_poly_fuel_value (u : ℝ) (n : ℕ) (w : List I15Hx4Letter)
    (hw : w.head? ≠ some .one) (F : List Letter → ℝ) :
    i15Hx4CoeffValue u F (i15Hx4PolyFuel n w) =
      ((i15Hx4HarmonicFuel n w).map fun t => t.1 * F t.2).sum := by
  induction n generalizing w F with
  | zero =>
    simp [i15Hx4CoeffValue, i15Hx4PolyFuel, i15Hx4PolyRat, i15Hx4HarmonicFuel,
      i15Hx4PolyLinearValue]
  | succ n ih =>
    let P := (i15Hx4EndpointTerms w).foldr
      (fun cw P => i15Hx4PolyAdd (i15Hx4PolyTransport cw.1 (i15Hx4PolyFuel n cw.2)) P) []
    let L := (i15Hx4EndpointTerms w).flatMap
      (fun cw => i15Hx4HarmonicPrefix cw.1 (i15Hx4HarmonicFuel n cw.2))
    have hD (cw : I15Hx4Weights × List I15Hx4Letter) (hc : cw ∈ i15Hx4EndpointTerms w) :
        cw.2.head? ≠ some .one := by
      cases w with
      | nil => simp [i15Hx4EndpointTerms] at hc
      | cons a w => simpa using (List.mem_filter.1 hc).2
    have hPL (G : List Letter → ℝ) :
        i15Hx4CoeffValue u G P = (L.map fun t => t.1 * G t.2).sum := by
      dsimp only [P, L]
      generalize i15Hx4EndpointTerms w = D at *
      induction D with
      | nil => rfl
      | cons cw D ihD =>
        have hh := i15Hx4PolyTransport_value u G cw.1 (i15Hx4PolyFuel n cw.2)
          (i15Hx4HarmonicFuel n cw.2) (fun T => ih cw.2 (hD cw (List.mem_cons_self ..)) T)
        have ht := ihD (fun dw hd => hD dw (List.mem_cons_of_mem _ hd))
        simp only [List.foldr_cons, List.flatMap_cons, List.map_append, List.sum_append]
        change i15Hx4PolyLinearValue _ (i15Hx4PolyAdd _ _) = _
        rw [i15Hx4PolyLinearValue_add]
        exact congrArg₂ (· + ·) hh ht
    have hc : i15Hx4CoeffValue u F (i15Hx4PolySubstitute i15Hx4RegConstants P) =
        F [] * (L.map fun t => t.1 * hplReg t.2).sum := by
      rw [i15Hx4CoeffValue, i15Hx4PolyLinearValue_substitute]
      simp_rw [i15Hx4RegConstants_correct]
      exact congrArg (F [] * ·) (hPL hplReg)
    change i15Hx4CoeffValue u F (i15Hx4PolyAdd (i15Hx4PolyBoundary w)
      (i15Hx4PolyAdd (i15Hx4PolyScale (-1) (i15Hx4PolySubstitute i15Hx4RegConstants P)) P)) =
        ((w.map i15Hx4Sign).prod * hpl (w.map i15Hx4Harmonic) 1 -
          (L.map fun t => t.1 * hplReg t.2).sum) * F [] + (L.map fun t => t.1 * F t.2).sum
    have hadd (A B : I15Hx4Polynomial) :
        i15Hx4CoeffValue u F (i15Hx4PolyAdd A B) =
          i15Hx4CoeffValue u F A + i15Hx4CoeffValue u F B :=
      i15Hx4PolyLinearValue_add _ A B
    have hscale (A : I15Hx4Polynomial) :
        i15Hx4CoeffValue u F (i15Hx4PolyScale (-1) A) = -i15Hx4CoeffValue u F A := by
      simp [i15Hx4CoeffValue]
    rw [hadd, hadd, hscale, i15Hx4PolyBoundary_value u F w hw, hc, hPL F]
    ring

/-- The rational polynomial evaluates to the signed endpoint. -/
theorem i15Hx4EndpointPoly_correct {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (w : List I15Hx4Letter) (hw : w.head? ≠ some .one) :
    i15Hx4PolyValue u (i15Hx4EndpointPoly w) = i15Hx4Word u w 1 := by
  rw [i15Hx4Word_endpoint_eq_harmonic hu w hw]
  exact i15Hx4_poly_fuel_value u w.length w hw (hpl · u)

end QED.ThreeLoopD
