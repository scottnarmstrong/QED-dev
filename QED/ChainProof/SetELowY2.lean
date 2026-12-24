/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELowTwo
public import QED.ChainProof.SetELetY2
public import QED.ThreeLoopE.SetECtLowY
public import QED.ThreeLoopE.SetECtLowA
public import QED.ThreeLoopE.SetEOneWard
import QED.ChainProof.SetELowInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The lower function `y₂`

* `lowYP`: the electron integrals of the two letters `P`, with the ultraviolet two-loop blocks.
* `lowY₂`: the value of `y₂`: minus the density `ctS₂` of the two-loop mass constant, products of
  one-loop functions, and `lowYP`.
* `lowY₂_eq`: `LowY₂` for `W.y₂ = lowY₂`. The letters `P` converge as differences of the dominated
  densities and the other letters.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ChainProof.SetECrossDom
open QED.ThreeLoopE.OneFix QED.ThreeLoopE.J2aFix QED.ThreeLoopE.OneBlock

namespace QED.ChainProof.SetECrossMaj

open LetY2

/-- The electron integral of the term `j` of the data `D` with two photons and `q` electrons. -/
noncomputable def lowInt (q : ℕ) (D : ThmR.Data) (j : ℕ) (d : ℂ) (a : Fin 2 → ℝ) : ℂ :=
  ∫ y in orth (Fin q), D.letter (D.terms.getD j ⟨0, [], []⟩) d (Fin.append a y)

/-- The letters `P` of `y₂` for f2a and f2b, with the ultraviolet two-loop blocks. -/
noncomputable def lowYP (d : ℂ) (x y : ℝ) : ℂ :=
  1 / 4 * (lowInt 3 ThmR.Y2a.data 3 d ![x, y] + lowInt 2 ThmR.Y2b.data 3 d ![x, y])

/-- The function `y₂`. -/
noncomputable def lowY₂ (d : ℂ) (x y : ℝ) : ℂ :=
  -ctS₂ d x y + 1 / 4 * (cx s1Fix d x * cx m1Fix d y) -
    4 * (d - 1) / (d * (d - 2)) * (cx expSh d x * cx m1Fix d y) -
      16 * (d - 1) / d ^ 2 * (cx expSh d x * cx expSh d y) + lowYP d x y

/-! ### The two photons in one exponent -/

/-- Two terms that differ only in the exponent, with the same value of the exponent. -/
theorem letter_ex {D : ThmR.Data} {X : ThmR.Term} {e : List (ℕ × ℕ)} {n : ℕ} (d : ℂ)
    (α : Fin n → ℝ)
    (h : (X.ex.map fun p => ThmR.ev (D.p p.1) (ThmR.ext α) / ThmR.ev (D.p p.2) (ThmR.ext α)).sum =
      (e.map fun p => ThmR.ev (D.p p.1) (ThmR.ext α) / ThmR.ev (D.p p.2) (ThmR.ext α)).sum) :
    D.letter { X with ex := e } d α = D.letter X d α := by
  simp only [ThmR.Data.letter, ThmR.Data.tval, h]

private theorem y2a4X_eq (d : ℂ) (α : Fin 5 → ℝ) :
    ThmR.Y2a.data.letter y2a4X d α = ThmR.Y2a.data.letter (ThmR.Y2a.data.tm 4) d α :=
  letter_ex d α (by simp [ThmR.Data.tm, ThmR.Data.p, ThmR.Y2a.data, ThmR.Y2a.polys,
    ThmR.Y2a.term4, ThmR.ev, ThmR.evM]; ring)

private theorem y2a5X_eq (d : ℂ) (α : Fin 5 → ℝ) :
    ThmR.Y2a.data.letter y2a5X d α = ThmR.Y2a.data.letter (ThmR.Y2a.data.tm 5) d α :=
  letter_ex d α (by simp [ThmR.Data.tm, ThmR.Data.p, ThmR.Y2a.data, ThmR.Y2a.polys,
    ThmR.Y2a.term5, ThmR.ev, ThmR.evM]; ring)

private theorem y2b5X_eq (d : ℂ) (α : Fin 4 → ℝ) :
    ThmR.Y2b.data.letter y2b5X d α = ThmR.Y2b.data.letter (ThmR.Y2b.data.tm 5) d α :=
  letter_ex d α (by simp [ThmR.Data.tm, ThmR.Data.p, ThmR.Y2b.data, ThmR.ev, ThmR.evM]; ring)

/-! ### The unsubtracted terms -/

private theorem pos_ext {q : ℕ} {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) {y : Fin q → ℝ}
    (hy : y ∈ orth (Fin q)) (i : Fin (2 + q)) : 0 < Fin.append a y i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; exact ha j
  · rw [Fin.append_right]; exact mem_orth.1 hy j

private theorem mem3 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (![x, y, 1] : Fin 3 → ℝ) ∈ orth (Fin 3) :=
  mem_orth.2 fun i => by fin_cases i <;> [exact hx; exact hy; exact one_pos]

/-- **The unsubtracted term of f2a**, integrated over the electrons. -/
theorem y2a0_val {d : ℝ} (h4 : 4 < d) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 3 → ℝ => ThmR.Y2a.data.letter (ThmR.Y2a.data.tm 0) d
      (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin 3), ThmR.Y2a.data.letter (ThmR.Y2a.data.tm 0) d (Fin.append a y) =
        -2 * ctTwoA 1 (SetECert.f2aS0Target ++ ctF2aS0Rem) d (a 0) (a 1) := by
  have e1 (y : Fin 3 → ℝ) : (Fin.append a y : Fin 5 → ℝ) = ![a 0, a 1, y 0, y 1, y 2] := by
    funext i; fin_cases i <;> rfl
  have e2 (y : Fin 3 → ℝ) : ThmR.Y2a.data.letter (ThmR.Y2a.data.tm 0) d (Fin.append a y) =
      ThmR.Y2a.data.tval (ThmR.Y2a.data.tm 0) d (ThmR.ext ![a 0, a 1, y 0, y 1, y 2]) := by
    rw [e1, ThmR.Data.letter]
    simp [Fin.prod_univ_succ, ThmR.Y2a.data]
  simp only [e2]
  refine ⟨?_, CtLow.intY d (ha 0) (ha 1)⟩
  have h : IntegrableOn _ (orth (Fin 3)) := (integrable_term (q := 3) (by decide)
    (L := ctLine2a) (e := ctExt2a) (by decide)
    (fun i => (([1, 1, 0, 1, 1, 1] : List ℤ).getD i 0 - 1).toNat)
    (ctNum ctLine2a ctExt2a [1, 1, 0, 1, 1, 1] (ctPad2 (SetECert.f2aS0Target ++ ctF2aS0Rem)))
    (d := (d : ℂ)) (by simp; linarith) (mem3 (ha 0) (ha 1))).const_mul (-2)
  refine h.congr_fun (fun y hy => ?_) measurableSet_orth
  have h3 := CtLow.ctY (α := Fin.append a y) (pos_ext ha hy) d
  simp only [e1] at h3
  have h2 : (Fin.append ![a 0, a 1, 1] y : Fin (3 + 3) → ℝ) =
      ![a 0, a 1, 1, y 0, y 1, y 2] := by funext i; fin_cases i <;> rfl
  simp only [h2]
  exact h3.symm

/-- **The unsubtracted term of f2b**, integrated over the electrons. -/
theorem y2b0_val {d : ℝ} (h4 : 4 < d) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 2 → ℝ => ThmR.Y2b.data.letter (ThmR.Y2b.data.tm 0) d
      (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin 2), ThmR.Y2b.data.letter (ThmR.Y2b.data.tm 0) d (Fin.append a y) =
        -2 * ctTwoB 2 1 (SetECert.f2bS0Target ++ F2bBare.s0Completion) d (a 0) (a 1) := by
  have e1 (y : Fin 2 → ℝ) : (Fin.append a y : Fin 4 → ℝ) = ![a 0, a 1, y 0, y 1] := by
    funext i; fin_cases i <;> rfl
  have e2 (y : Fin 2 → ℝ) : ThmR.Y2b.data.letter (ThmR.Y2b.data.tm 0) d (Fin.append a y) =
      Y2bFix.trm 0 d ![a 0, a 1, y 0, y 1] := by
    rw [e1, ThmR.Data.letter, Y2bFix.trm]
    simp [Fin.prod_univ_succ, ThmR.Y2b.data, ThmR.Data.tm]
  simp only [e2]
  refine ⟨?_, CtLowY.intYB (by linarith) (ha 0) (ha 1)⟩
  have h : IntegrableOn _ (orth (Fin 2)) := (integrable_term (q := 2) (by decide)
    (L := ctLine2b) (e := ctExt2b) (by decide)
    (fun i => (([1, 1, 0, 2, 2] : List ℤ).getD i 0 - 1).toNat)
    (ctNum ctLine2b ctExt2b [1, 1, 0, 2, 2] (ctPad2 (SetECert.f2bS0Target ++
      F2bBare.s0Completion)))
    (d := (d : ℂ)) (by simp; linarith) (mem3 (ha 0) (ha 1))).const_mul (-2)
  refine h.congr_fun (fun y hy => ?_) measurableSet_orth
  have h3 := CtLowY.ctYB (α := Fin.append a y) (pos_ext ha hy) d
  simp only [e1] at h3
  have h2 : (Fin.append ![a 0, a 1, 1] y : Fin (3 + 2) → ℝ) =
      CtLowB.par ![a 0, a 1, y 0, y 1] := by funext i; fin_cases i <;> rfl
  simp only [h2]
  exact h3.symm

/-! ### The two data -/

/-- **The integral of the data `Y2a`**, where the density converges. -/
theorem valY2a {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i)
    (h : IntegrableOn (fun y : Fin 3 → ℝ => ThmR.Y2a.data.dens d (Fin.append a y)) (orth _)) :
    partInt (q := 3) (ThmR.Y2a.data.dens d) a =
      -2 * ctTwoA 1 (SetECert.f2aS0Target ++ ctF2aS0Rem) d (a 0) (a 1) +
        4 * (d - 2) / d * (cx m1Fix d (a 0) * cx expSh d (a 1)) +
        4 * (d - 2) / d * (cx expSh d (a 0) * cx m1Fix d (a 1)) -
        128 * (d - 1) / d ^ 2 * (cx expSh d (a 0) * cx expSh d (a 1)) +
        lowInt 3 ThmR.Y2a.data 3 d a := by
  obtain ⟨i0, e0⟩ := y2a0_val h4 ha
  obtain ⟨i1, e1⟩ := y2a1_val h4 h5 ha
  obtain ⟨i2, e2⟩ := y2a2_val h4 h5 ha
  obtain ⟨i4, e4⟩ := y2a4_val h4 h5 ha
  obtain ⟨i5, e5⟩ := y2a5_val h4 h5 ha
  simp only [y2a4X_eq] at i4 e4
  simp only [y2a5X_eq] at i5 e5
  have ht : ThmR.Y2a.data.terms = [ThmR.Y2a.data.tm 0, ThmR.Y2a.data.tm 1, ThmR.Y2a.data.tm 2,
    ThmR.Y2a.data.tm 3, ThmR.Y2a.data.tm 4, ThmR.Y2a.data.tm 5] := rfl
  have i3 := integrableOn_letter_of (X := ThmR.Y2a.data.tm 3) (l := [ThmR.Y2a.data.tm 0,
    ThmR.Y2a.data.tm 1, ThmR.Y2a.data.tm 2, ThmR.Y2a.data.tm 4, ThmR.Y2a.data.tm 5])
    (by rw [ht]; exact List.perm_middle (l₁ := [_, _, _])) h (by
      simp only [List.forall_mem_cons]
      exact ⟨i0, i1, i2, i4, i5, by simp⟩)
  have e3 : ∫ y in orth (Fin 3), ThmR.Y2a.data.letter (ThmR.Y2a.data.tm 3) d (Fin.append a y) =
    lowInt 3 ThmR.Y2a.data 3 d a := rfl
  rw [partInt_dens ThmR.Y2a.data (d : ℂ) a (q := 3) (by
    rw [ht]
    simp only [List.forall_mem_cons]
    exact ⟨i0, i1, i2, i3, i4, i5, by simp⟩), ht]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e0, e1, e2, e3, e4, e5]
  simp only [cx, Complex.ofReal_re]
  push_cast
  ring

/-- **The integral of the data `Y2b`**, where the density converges. -/
theorem valY2b {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i)
    (h : IntegrableOn (fun y : Fin 2 → ℝ => ThmR.Y2b.data.dens d (Fin.append a y)) (orth _)) :
    partInt (q := 2) (ThmR.Y2b.data.dens d) a =
      -2 * ctTwoB 2 1 (SetECert.f2bS0Target ++ F2bBare.s0Completion) d (a 0) (a 1) +
        cx s1Fix d (a 0) * cx m1Fix d (a 1) -
        4 * (d - 2) / d * (cx m1Fix d (a 0) * cx expSh d (a 1)) -
        4 * d / (d - 2) * (cx expSh d (a 0) * cx m1Fix d (a 1)) +
        64 * (d - 1) / d ^ 2 * (cx expSh d (a 0) * cx expSh d (a 1)) +
        lowInt 2 ThmR.Y2b.data 3 d a := by
  obtain ⟨i0, e0⟩ := y2b0_val h4 ha
  obtain ⟨i1, e1⟩ := y2b1_val h4 h5 ha
  obtain ⟨i2, e2⟩ := y2b2_val h4 h5 ha
  obtain ⟨i4, e4⟩ := y2b4_val h4 h5 ha
  obtain ⟨i5, e5⟩ := y2b5_val h4 h5 ha
  simp only [y2b5X_eq] at i5 e5
  have hD : d ^ 2 - 11 * d + 12 ≠ 0 := by nlinarith
  have hs : s1Fix d (a 0) = (64 * (d - 1) * eikFix d (a 0) - (d - 1) * (d + 4) * m1Fix d (a 0) -
      2 * (d ^ 2 - 3 * d + 4) * zFix d (a 0) + 2 * (d - 4) * (d - 1) * fFix d (a 0)) /
        (d ^ 2 - 11 * d + 12) := by
    rw [eq_div_iff hD, mul_comm]
    exact s1Fix_eq (by linarith) (ha 0)
  have e1' : ∫ y in orth (Fin 2), ThmR.Y2b.data.letter (ThmR.Y2b.data.tm 1) d (Fin.append a y) =
      ((s1Fix d (a 0) * m1Fix d (a 1) : ℝ) : ℂ) := by
    rw [e1, hs]
    congr 1
    ring
  have ht : ThmR.Y2b.data.terms = [ThmR.Y2b.data.tm 0, ThmR.Y2b.data.tm 1, ThmR.Y2b.data.tm 2,
    ThmR.Y2b.data.tm 3, ThmR.Y2b.data.tm 4, ThmR.Y2b.data.tm 5] := rfl
  have i3 := integrableOn_letter_of (X := ThmR.Y2b.data.tm 3) (l := [ThmR.Y2b.data.tm 0,
    ThmR.Y2b.data.tm 1, ThmR.Y2b.data.tm 2, ThmR.Y2b.data.tm 4, ThmR.Y2b.data.tm 5])
    (by rw [ht]; exact List.perm_middle (l₁ := [_, _, _])) h (by
      simp only [List.forall_mem_cons]
      exact ⟨i0, i1, i2, i4, i5, by simp⟩)
  have e3 : ∫ y in orth (Fin 2), ThmR.Y2b.data.letter (ThmR.Y2b.data.tm 3) d (Fin.append a y) =
    lowInt 2 ThmR.Y2b.data 3 d a := rfl
  rw [partInt_dens ThmR.Y2b.data (d : ℂ) a (q := 2) (by
    rw [ht]
    simp only [List.forall_mem_cons]
    exact ⟨i0, i1, i2, i3, i4, i5, by simp⟩), ht]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e0, e1', e2, e3, e4, e5]
  simp only [cx, Complex.ofReal_re]
  push_cast
  ring

/-! ### The hypothesis -/

/-- **The hypothesis `LowY₂`.** -/
theorem lowY₂_eq {W : LetterVals} (hW : W.y₂ = lowY₂) : LowY₂ W := by
  unfold LowY₂
  refine lowEq₂_of ?_
  have hc : ContinuousAt (fun _ : ℂ => (1 / 4 : ℂ)) 4 := continuousAt_const
  have hr : PhAll fun d (_ : Fin 2 → ℝ) => ∃ r : ℝ, 4 < r ∧ r < 5 ∧ d = (r : ℂ) :=
    phAll_of fun d h4 h5 _ _ => ⟨d, h4, h5, rfl⟩
  refine ((dom_y2a hc).phAll.and (dom_y2b hc).phAll).mono₂ hr ?_
  rintro _ a ha ⟨h1, h2⟩ ⟨d, h4, h5, rfl⟩
  have k0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < d).ne'
  have k1 : (d : ℂ) - 2 ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < d - 2).ne'
  have ea : ![a 0, a 1] = a := by funext i; fin_cases i <;> rfl
  simp only [ETerm.val, valY2a h4 h5 ha h1, valY2b h4 h5 ha h2, hW, lowY₂, lowYP, ctS₂, ea]
  field_simp
  ring

end QED.ChainProof.SetECrossMaj
