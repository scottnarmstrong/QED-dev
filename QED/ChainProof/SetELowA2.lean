/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetA2
public import QED.ChainProof.SetELowOne
public import QED.ThreeLoopE.SetECtLowB
import QED.ThreeLoopE.SetECtLowA
import QED.ChainProof.SetELowInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The lower function `a₂`

* `lowA₂`: the value of `a₂`: the two-loop form factor `ctV0Two` of the counterterm density, in the
  normalization of the data, minus its subtractions, products of one-loop functions.
* `valA2a`, `valA2b`: the electron integrals of the two data, for all positive photon parameters
  and `4 < d < 5`.
* `lowA₂_eq`: the hypothesis `LowA₂` for values `W` with this field.
-/

@[expose] public section

open MeasureTheory QED.DimReg.DilVal
open QED.ThreeLoopE QED.ThreeLoopE.OneFix QED.ThreeLoopE.J2aFix QED.ThreeLoopE.OneBlock
open QED.ThreeLoopE.SetECert QED.ThreeLoopE.CtLift
open QED.ChainProof.SetECrossMaj.LetA2
open QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

/-- **The function `a₂`.** -/
noncomputable def lowA₂ (d : ℂ) (x y : ℝ) : ℂ :=
  ctV0Two d x y / (8 * (d - 1) * (d - 2)) - 2 * (d - 3) * (cx fmFix d x * cx m1Fix d y) +
    4 * (cx eikFix d x * cx fFix d y) - 4 * (cx fFix d x * cx eikFix d y) +
    cx fFix d x * cx zFix d y + 2 * (d - 2) / d * (cx fFix d x * cx expSh d y) -
    2 * (d - 2) / d * (cx expSh d x * cx fFix d y)

/-! ### The unsubtracted terms -/

private theorem pos_ext {q : ℕ} {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) {y : Fin q → ℝ}
    (hy : y ∈ orth (Fin q)) (i : Fin (2 + q)) : 0 < Fin.append a y i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; exact ha j
  · rw [Fin.append_right]; exact mem_orth.1 hy j

private theorem mem3 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (![x, y, 1] : Fin 3 → ℝ) ∈ orth (Fin 3) :=
  mem_orth.2 fun i => by fin_cases i <;> [exact hx; exact hy; exact one_pos]

private theorem norm_ne {d : ℝ} (h4 : 4 < d) : 8 * ((d : ℂ) - 1) * (d - 2) ≠ 0 := by
  have h1 : d - 1 ≠ 0 := by linarith
  have h2 : d - 2 ≠ 0 := by linarith
  exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) h1) h2

/-- **The unsubtracted term of f2a**, integrated over the electrons. -/
theorem a2a0_val {d : ℝ} (h4 : 4 < d) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 3 → ℝ => ThmR.A2a.data.letter (ThmR.A2a.data.tm 0) d
      (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin 3), ThmR.A2a.data.letter (ThmR.A2a.data.tm 0) d (Fin.append a y) =
        4 * ctTwoA 2 (f2aV0pTarget ++ ctF2aV0pRem) d (a 0) (a 1) / (8 * (d - 1) * (d - 2)) := by
  have hne := norm_ne h4
  have e1 (y : Fin 3 → ℝ) : (Fin.append a y : Fin 5 → ℝ) = ![a 0, a 1, y 0, y 1, y 2] := by
    funext i; fin_cases i <;> rfl
  have e2 (y : Fin 3 → ℝ) : ThmR.A2a.data.letter (ThmR.A2a.data.tm 0) d (Fin.append a y) =
      (y 0 * y 1 * y 2 : ℂ) * ThmR.A2a.data.tval (ThmR.A2a.data.tm 0) d
        (ThmR.ext ![a 0, a 1, y 0, y 1, y 2]) := by
    rw [e1, ThmR.Data.letter]
    simp [Fin.prod_univ_succ, ThmR.A2a.data, mul_assoc]
  simp only [e2]
  constructor
  · have h : IntegrableOn _ (orth (Fin 3)) := (integrable_term (q := 3) (by decide)
      (L := ctLine2a) (e := ctExt2a) (by decide)
      (fun i => (([1, 1, 0, 2, 2, 2] : List ℤ).getD i 0 - 1).toNat)
      (ctNum ctLine2a ctExt2a [1, 1, 0, 2, 2, 2] (ctPad2 (f2aV0pTarget ++ ctF2aV0pRem)))
      (d := (d : ℂ)) (by simp; linarith) (mem3 (ha 0) (ha 1))).const_mul
        (4 / (8 * ((d : ℂ) - 1) * (d - 2)))
    refine h.congr_fun (fun y hy => ?_) measurableSet_orth
    have h3 := CtLow.ctA (α := Fin.append a y) (pos_ext ha hy) d
    simp only [e1] at h3
    have h2 : (Fin.append ![a 0, a 1, 1] y : Fin (3 + 3) → ℝ) =
        ![a 0, a 1, 1, y 0, y 1, y 2] := by funext i; fin_cases i <;> rfl
    simp only [h2]
    refine mul_left_cancel₀ hne (Eq.trans ?_ h3.symm)
    rw [← mul_assoc, mul_div_cancel₀ _ hne]
    rfl
  · rw [eq_div_iff hne, mul_comm]
    exact CtLow.intA d (ha 0) (ha 1)

/-- **The unsubtracted term of f2b**, integrated over the electrons. -/
theorem a2b0_val {d : ℝ} (h4 : 4 < d) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 2 → ℝ => ThmR.A2b.data.letter (ThmR.A2b.data.tm 0) d
      (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin 2), ThmR.A2b.data.letter (ThmR.A2b.data.tm 0) d (Fin.append a y) =
        4 * ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem) d (a 0) (a 1) / (8 * (d - 1) * (d - 2)) := by
  have hne := norm_ne h4
  have e1 (y : Fin 2 → ℝ) : (Fin.append a y : Fin 4 → ℝ) = ![a 0, a 1, y 0, y 1] := by
    funext i; fin_cases i <;> rfl
  have e2 (y : Fin 2 → ℝ) : ThmR.A2b.data.letter (ThmR.A2b.data.tm 0) d (Fin.append a y) =
      (y 0 : ℂ) ^ 2 * y 1 * ThmR.A2b.data.tval (ThmR.A2b.data.tm 0) d
        (ThmR.ext ![a 0, a 1, y 0, y 1]) := by
    rw [e1, ThmR.Data.letter]
    simp [Fin.prod_univ_succ, ThmR.A2b.data]
  simp only [e2]
  constructor
  · have h : IntegrableOn _ (orth (Fin 2)) := (integrable_term (q := 2) (by decide)
      (L := ctLine2b) (e := ctExt2b) (by decide)
      (fun i => (([1, 1, 0, 3, 2] : List ℤ).getD i 0 - 1).toNat)
      (ctNum ctLine2b ctExt2b [1, 1, 0, 3, 2] (ctPad2 (f2bV0pTarget ++ ctF2bV0pRem)))
      (d := (d : ℂ)) (by simp; linarith) (mem3 (ha 0) (ha 1))).const_mul
        (2 / (8 * ((d : ℂ) - 1) * (d - 2)))
    refine h.congr_fun (fun y hy => ?_) measurableSet_orth
    have h3 := CtLowB.ctB (α := Fin.append a y) (pos_ext ha hy) d
    simp only [e1] at h3
    have h2 : (Fin.append ![a 0, a 1, 1] y : Fin (3 + 2) → ℝ) =
        CtLowB.par ![a 0, a 1, y 0, y 1] := by funext i; fin_cases i <;> rfl
    simp only [h2]
    refine mul_left_cancel₀ hne (Eq.trans ?_ h3.symm)
    rw [← mul_assoc, mul_div_cancel₀ _ hne]
    rfl
  · rw [eq_div_iff hne, mul_comm]
    exact CtLowB.intB d (ha 0) (ha 1)

/-! ### The terms with a factor `1 / α₂` -/

/-- An atom `1 / α 2` in every monomial lowers the power of the line. -/
private theorem drop_letter {X : ThmR.Term} (hX : ∀ m ∈ X.num,
      m.2.Perm ((6, 1) :: m.2.filter fun p => p.1 != 6)) (d : ℂ) {α : Fin 4 → ℝ}
    (h : 0 < α 2) : ThmR.A2b.data.letter X d α = a2bD.letter { X with
      num := X.num.map fun m => (m.1, m.2.filter fun p => p.1 != 6) } d α := by
  have h2 : (α 2 : ℂ) ≠ 0 := mod_cast h.ne'
  have h6 : ThmR.ev (ThmR.A2b.data.at 6).1 (ThmR.ext α) /
      ThmR.ev (ThmR.A2b.data.p (ThmR.A2b.data.at 6).2) (ThmR.ext α) = (α 2 : ℂ)⁻¹ := by
    simp [ThmR.Data.at, ThmR.Data.p, ThmR.A2b.data, ThmR.A2b.atms, ThmR.A2b.polys, ThmR.ev,
      ThmR.evM, ThmR.ext]
  have e1 := ThmR.tval_ren (S := ThmR.A2b.data) (S' := a2bD) (x := ThmR.ext α) (x' := ThmR.ext α)
    (X := X) (X' := { X with num := X.num.map fun m => (m.1, m.2.filter fun p => p.1 != 6) })
    (d := d) (c := (α 2 : ℂ)) id (fun m => m.filter fun p => p.1 != 6) rfl
    (fun a => (one_mul _).symm)
    (fun m hm => by
      have h7 : ThmR.A2b.data.evA m.2 (ThmR.ext α) = (α 2 : ℂ)⁻¹ ^ 1 *
          ThmR.A2b.data.evA (m.2.filter fun p => p.1 != 6) (ThmR.ext α) := by
        rw [ThmR.Data.evA, ((hX m hm).map _).prod_eq, List.map_cons, List.prod_cons, h6,
          ThmR.Data.evA]
      rw [h7, pow_one, mul_inv_cancel_left₀ h2]
      rfl) rfl rfl
  rw [ThmR.Data.letter, ThmR.Data.letter, e1]
  simp [Fin.prod_univ_succ, ThmR.A2b.data, a2bD]
  ring

/-! ### The two data -/

/-- **The integral of the data `A2a`.** -/
theorem valA2a {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    partInt (q := 3) (ThmR.A2a.data.dens d) a =
      4 * ctTwoA 2 (f2aV0pTarget ++ ctF2aV0pRem) d (a 0) (a 1) / (8 * (d - 1) * (d - 2)) -
        8 * (d - 2) / d * (cx fFix d (a 0) * cx expSh d (a 1)) -
        8 * (d - 2) / d * (cx expSh d (a 0) * cx fFix d (a 1)) := by
  obtain ⟨i0, e0⟩ := a2a0_val h4 ha
  obtain ⟨i1, e1⟩ := a2a1_val h4 h5 ha
  obtain ⟨i2, e2⟩ := a2a2_val h4 h5 ha
  have ht : ThmR.A2a.data.terms = [ThmR.A2a.data.tm 0, ThmR.A2a.data.tm 1, ThmR.A2a.data.tm 2] :=
    rfl
  rw [partInt_dens ThmR.A2a.data (d : ℂ) a (q := 3) (by
    rw [ht]
    simp only [List.forall_mem_cons]
    exact ⟨i0, i1, i2, by simp⟩), ht]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e0, e1, e2]
  simp only [cx, Complex.ofReal_re]
  push_cast
  ring

/-- **The integral of the data `A2b`.** -/
theorem valA2b {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    partInt (q := 2) (ThmR.A2b.data.dens d) a =
      4 * ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem) d (a 0) (a 1) / (8 * (d - 1) * (d - 2)) -
        8 * (d - 3) * (cx fmFix d (a 0) * cx m1Fix d (a 1)) +
        16 * (cx eikFix d (a 0) * cx fFix d (a 1)) -
        16 * (cx fFix d (a 0) * cx eikFix d (a 1)) + 4 * (cx fFix d (a 0) * cx zFix d (a 1)) +
        16 * (d - 2) / d * (cx fFix d (a 0) * cx expSh d (a 1)) := by
  obtain ⟨i0, e0⟩ := a2b0_val h4 ha
  obtain ⟨i1, e1⟩ := a2b1_val h4 h5 ha
  obtain ⟨i2, e2⟩ := a2b2_val h4 h5 ha
  obtain ⟨i3, e3⟩ := a2b3_val h4 h5 ha
  obtain ⟨i4, e4⟩ := a2b4_val h4 h5 ha
  obtain ⟨i5, e5⟩ := a2b5_val h4 h5 ha
  obtain ⟨i6, e6⟩ := a2b6_val h4 h5 ha
  have t5 : ∀ y ∈ orth (Fin 2), a2bD.letter a2b5X d (Fin.append a y) =
      ThmR.A2b.data.letter (ThmR.A2b.data.tm 5) d (Fin.append a y) := fun y hy =>
    (drop_letter (X := ThmR.A2b.data.tm 5) (by decide +kernel) d (pos_ext ha hy 2)).symm
  have t6 : ∀ y ∈ orth (Fin 2), a2bD.letter a2b6X d (Fin.append a y) =
      ThmR.A2b.data.letter (ThmR.A2b.data.tm 6) d (Fin.append a y) := fun y hy =>
    (drop_letter (X := ThmR.A2b.data.tm 6) (by decide +kernel) d (pos_ext ha hy 2)).symm
  replace i5 := i5.congr_fun t5 measurableSet_orth
  replace i6 := i6.congr_fun t6 measurableSet_orth
  rw [setIntegral_congr_fun measurableSet_orth t5] at e5
  rw [setIntegral_congr_fun measurableSet_orth t6] at e6
  have ht : ThmR.A2b.data.terms = [ThmR.A2b.data.tm 0, ThmR.A2b.data.tm 1, ThmR.A2b.data.tm 2,
    ThmR.A2b.data.tm 3, ThmR.A2b.data.tm 4, ThmR.A2b.data.tm 5, ThmR.A2b.data.tm 6] := rfl
  rw [partInt_dens ThmR.A2b.data (d : ℂ) a (q := 2) (by
    rw [ht]
    simp only [List.forall_mem_cons]
    exact ⟨i0, i1, i2, i3, i4, i5, i6, by simp⟩), ht]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e0, e1, e2, e3, e4, e5, e6]
  simp only [cx, Complex.ofReal_re]
  push_cast
  ring

/-! ### The hypothesis -/

/-- **The hypothesis `LowA₂`.** -/
theorem lowA₂_eq {W : LetterVals} (hW : W.a₂ = lowA₂) : LowA₂ W := by
  unfold LowA₂ LowEq₂
  have key (d : ℝ) (h4 : 4 < d) (h5 : d < 5) (a : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) :
      (⟨3, fun _ => 1 / 4, ThmR.A2a.data.dens⟩ : ETerm 2).val d a +
        (⟨2, fun _ => 1 / 4, ThmR.A2b.data.dens⟩ : ETerm 2).val d a = W.a₂ d (a 0) (a 1) := by
    simp only [ETerm.val, valA2a h4 h5 ha, valA2b h4 h5 ha, hW, lowA₂, ctV0Two]
    ring
  refine phAll_of fun d h4 h5 a ha => ?_
  have hs : ∀ i, 0 < (![a 1, a 0] : Fin 2 → ℝ) i := fun i => by
    fin_cases i <;> [exact ha 1; exact ha 0]
  simp only [photonSym₂, key d h4 h5 a ha, key d h4 h5 _ hs]

end QED.ChainProof.SetECrossMaj
