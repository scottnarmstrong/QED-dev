/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8MellinSliceLine
public import QED.DimReg.ThreeLoopVal8Rel
import Mathlib.Data.List.Infix

/-!
# Mellin shifts on the eight-dimensional slice

The derivative from the frozen ninth index is taken first. The remaining
Mellin integrations by parts then move each exponent to a positive integer,
where the monomial expansion can be continued along a new contour.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe eventually_list)

namespace QED.DimReg.ThreeLoop

theorem mellinZeroExtend_castSucc8 (x : Fin 8 → ℝ) :
    mellinZeroExtend Fin.castSuccEmb x = Fin.snoc x 0 := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, mellinZeroExtend_off]
    rintro ⟨j, hj⟩
    exact Fin.castSucc_ne_last j hj
  | cast i =>
    exact (mellinZeroExtend_apply Fin.castSuccEmb x i).trans
      (Fin.snoc_castSucc (α := fun _ => ℝ) 0 x i).symm

/-- The derivative already taken in the ninth coordinate, for orders zero or one. -/
def mellinLastWord8 (n : Fin 9 → ℤ) : List (Fin 9) := List.replicate (ord8 n) 8

theorem eval_toMv_slice8 (x : Fin 8 → ℝ) :
    MvPolynomial.eval (mellinZeroExtend Fin.castSuccEmb x) (lpPoly.toMv (N := 9)) =
      F8.S.G.eval x := by
  rw [mellinZeroExtend_castSucc8, NPoly.eval_toMv, lpPoly_eval_snoc_zero8]
  rfl

private theorem update_mellinZeroExtend8 (x : Fin 8 → ℝ) (i : Fin 8) (s : ℝ) :
    Function.update (mellinZeroExtend Fin.castSuccEmb x) i.castSucc s =
      mellinZeroExtend Fin.castSuccEmb (Function.update x i s) := by
  simp only [mellinZeroExtend_castSucc8, Fin.snoc_update]

private theorem faceDeriv_eq_powFamily8 (n : Fin 9 → ℤ) (hk : ord8 n ≤ 1) (d : ℂ)
    {y : Fin 9 → ℝ} (hy : 0 < lpPoly.eval y) :
    faceDeriv (aPolys8 (ord8 n)) d y =
      powFamily lpPoly.toMv id (mellinLastWord8 n) (d / 2) y := by
  have hc : ord8 n = 0 ∨ ord8 n = 1 := by omega
  rcases hc with h0 | h1
  · simp only [mellinLastWord8, h0, List.replicate_zero, powFamily_nil, id,
      NPoly.eval_toMv, aPolys8, Function.iterate_zero, faceDeriv_init]
  · have hL := hasDerivAt_faceDeriv [[([], 1)]] d hy (8 : Fin 9)
    have hR := hasDerivAt_powFamily (P := lpPoly.toMv) (a := id)
      [] (d / 2) (8 : Fin 9) (by rwa [NPoly.eval_toMv])
    simp only [faceDeriv_init] at hL
    simp only [powFamily_nil, id, NPoly.eval_toMv, List.nil_append] at hR
    simpa only [mellinLastWord8, h1, List.replicate_succ, List.replicate_zero,
      aPolys8, Function.iterate_one, show ((8 : Fin 9) : ℕ) = 8 by decide] using hL.unique hR

/-- All monomial integrals of a slice derivative converge eventually on the original line. -/
theorem eventually_lpConvergent_mellin_slice8 (m : Fin 8 → ℤ) (d : ℂ)
    (t : PowTerm 9) (α : Fin 9 →₀ ℕ) :
    ∀ᶠ l in atRe, LPConvergent (fun x => F8.S.G.eval x)
      (natShift (lineNu w8 m l) fun i => α i.castSucc) (lineD h8 d l + 2 * t.j) := by
  filter_upwards [F8.eventually_Jline_eq (fun i => m i + (α i.castSucc : ℤ)) (d + 2 * t.j)]
    with l hl
  have he : lineD h8 d l + 2 * t.j = lineD h8 (d + 2 * t.j) l := by
    unfold lineD
    ring
  rw [he]
  convert hl.1 using 2
  · funext i
    simp only [lineNu, natShift, F8_w, Int.cast_add, Int.cast_natCast]
    ring
  · rw [F8_h]

/-- Every weighted derivative on the original contour is integrable for large parameter. -/
theorem eventually_integrableOn_mellin_slice8 (m : Fin 8 → ℤ) (d : ℂ)
    (w : List (Fin 9)) :
    ∀ᶠ l in atRe, IntegrableOn (fun x => mellinWeightIter (lineNu w8 m l) x *
      powFamily lpPoly.toMv id w (lineD h8 d l / 2)
        (mellinZeroExtend Fin.castSuccEmb x)) (posOrthant 8) := by
  classical
  let L := powTerms (lpPoly.toMv (N := 9)) id w
  have hL := eventually_list L.attach fun t =>
    (eventually_all_finite t.val.Q.support.finite_toSet).2 fun α _ =>
      eventually_lpConvergent_mellin_slice8 m d t.val α
  filter_upwards [hL] with l hl
  refine integrableOn_mellinWeight_powFamily_slice _ id w _ Fin.castSuccEmb _ fun t ht α hα => ?_
  have hdim : 2 * (lineD h8 d l / 2) + 2 * t.j = lineD h8 d l + 2 * t.j := by ring
  simpa only [eval_toMv_slice8, id, hdim, Fin.coe_castSuccEmb] using
    hl ⟨t, ht⟩ (List.mem_attach L _) α hα

/-- The prefactor of the continued slice after the Mellin index shifts. -/
noncomputable def mellinSliceFactor8 (n : Fin 9 → ℤ) (d : ℂ) (u : List (Fin 8))
    (v : Fin 8 → ℕ) (h : ℕ) (l : ℂ) : ℂ :=
  Gamma (lineD h d l / 2) *
    (Gamma (2 * lineD h d l - ∑ i, lineNu v (lbl8 n []) l i + ord8 n))⁻¹ *
    ∏ i, (Gamma (mellinShiftIter (lineNu v (lbl8 n []) l) u i))⁻¹

/-- Mellin integrations by parts applied to the original normalized face integral. -/
theorem eventually_Iline8_eq_mellinSlice (n : Fin 9 → ℤ) (hk : ord8 n ≤ 1)
    (d : ℂ) (u : List (Fin 8)) :
    ∀ᶠ l in atRe, Iline8 n d l =
      (-1) ^ (ord8 n + u.length) * mellinSliceFactor8 n d u w8 h8 l *
        ∫ x in posOrthant 8, mellinWeightIter (mellinShiftIter (lineNu w8 (lbl8 n []) l) u) x *
          powFamily lpPoly.toMv id (mellinLastWord8 n ++ u.map Fin.castSucc)
            (lineD h8 d l / 2) (mellinZeroExtend Fin.castSuccEmb x) := by
  let w (a : List (Fin 8)) := mellinLastWord8 n ++ a.map Fin.castSucc
  let m (a : List (Fin 8)) (i : Fin 8) := lbl8 n [] i + (a.count i : ℤ)
  have he (a : List (Fin 8)) (l : ℂ) :
      lineNu w8 (m a) l = mellinShiftIter (lineNu w8 (lbl8 n []) l) a := by
    funext i
    simp only [lineNu, m, mellinShiftIter, Int.cast_add, Int.cast_natCast]
    ring
  have hC := eventually_list u.inits fun a => eventually_integrableOn_mellin_slice8 (m a) d (w a)
  filter_upwards [eventually_Iline8_eq n d, hC] with l hI hC'
  let ν := lineNu w8 (lbl8 n []) l
  let D := lineD h8 d l
  let f (a : List (Fin 8)) (x : Fin 8 → ℝ) :=
    powFamily lpPoly.toMv id (w a) (D / 2) (mellinZeroExtend Fin.castSuccEmb x)
  have hder (a : List (Fin 8)) (i : Fin 8) (_ : a ++ [i] <+: u)
      (x : Fin 8 → ℝ) (hx : x ∈ posOrthant 8) :
      HasDerivAt (fun t => f a (Function.update x i t)) (f (a ++ [i]) x) (x i) := by
    have hp : 0 < MvPolynomial.eval (mellinZeroExtend Fin.castSuccEmb x) lpPoly.toMv := by
      rw [eval_toMv_slice8]
      exact g8_pos hx
    have hz := hasDerivAt_powFamily (P := lpPoly.toMv) (a := id) (w a) (D / 2) i.castSucc hp
    rw [mellinZeroExtend_castSucc8, Fin.snoc_castSucc] at hz
    simp only [← mellinZeroExtend_castSucc8] at hz
    simp only [f, ← update_mellinZeroExtend8, w, List.map_append, List.map_singleton,
      List.append_assoc] at hz ⊢
    exact hz
  have e := integral_mellinWeight_iterated f ν u hder (fun a ha => by
    simpa only [he, f, ν, D] using hC' a ((List.mem_inits _ _).2 ha))
  have hI' : (∫ x in posOrthant 8, wt9 (Fin.snoc ν 1) (Fin.snoc x 0) *
        faceDeriv (aPolys8 (ord8 n)) D (Fin.snoc x 0)) =
      ∫ x in posOrthant 8, mellinWeightIter ν x * f [] x := by
    apply setIntegral_congr_fun (measurableSet_posOrthant _)
    intro x hx
    have hp : 0 < lpPoly.eval (Fin.snoc x 0) := by rw [lpPoly_eval_snoc_zero8]; exact g8_pos hx
    simp only [wt9_snoc_one8, Fin.init_snoc, mellinWeightIter, faceDeriv_eq_powFamily8 n hk D hp,
      f, w, List.map_nil, List.append_nil, mellinZeroExtend_castSucc8]
  rw [hI, hI']
  unfold pfLast8 mellinSliceFactor8
  simp only [sub_neg_eq_add, pow_add]
  linear_combination (-1 : ℂ) ^ ord8 n *
    (Gamma (D / 2) * (Gamma (2 * D - ∑ i, ν i + ord8 n))⁻¹) * e

end QED.DimReg.ThreeLoop
