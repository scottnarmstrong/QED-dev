/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterForm
public import QED.ThreeLoopE.SetECtDensOne
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The one-loop lower functions

The values of `j₁`, `F` and `F′` in the products of the crossed remainder.

* `lowJ₁`, `lowF`, `lowF'`: the values in the one-loop functions of `OneBlock`.
* `lowJ₁_eq`, `lowF_eq`, `lowF'_eq`: `LowJ₁`, `LowF`, `LowF'` for values `W` with these fields.
* `lowJ₁_ct`, `lowF_ct`, `lowF'_ct`: the same functions in the factors of `ctDens`.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ChainProof.SetECrossDom
open QED.ThreeLoopE.OneFix QED.ThreeLoopE.J2aFix
open QED.ThreeLoopE.Engine QED.ThreeLoopE.OneBlock QED.ThreeLoopE.OneLetter

namespace QED.ChainProof.SetECrossMaj

/-! ### The values -/

/-- The one-loop form factor `F`. -/
noncomputable def lowF : ℂ → ℝ → ℂ := cx fFix

/-- The derivative `F′` in the internal mass. -/
noncomputable def lowF' (d : ℂ) (b : ℝ) : ℂ := 4 * (d - 3) * cx fmFix d b

/-- The function `j₁`: the vertex at zero transfer, its soft photon and its ultraviolet part. -/
noncomputable def lowJ₁ (d : ℂ) (b : ℝ) : ℂ :=
  -cx zFix d b + 4 * cx eikFix d b - 2 * (d - 2) / d * cx expSh d b

/-! ### The letters -/

/-- The atoms of the data in the symbols: `s / (b + s)` and `1 / (b + s)`. -/
def lowR : List (ℕ × CPoly) := [(0, [([0, 0, 1, 1], 1)]), (1, CPoly.var 3)]

/-- The numerator of the unsubtracted term of `j₁`. -/
def j1P : CPoly := [([0, 0, 0, 1], 32), ([0, 0, 1, 1], -16), ([0, 0, 1, 2], -32),
  ([0, 0, 2, 3], 16), ([1, 0, 1, 1], 32), ([1, 0, 2, 3], -16), ([2, 0, 1, 1], -16)]

/-- The numerator of the ultraviolet letter of `j₁`. -/
def j1A : CPoly := [([0, 0, 0, 1], 16), ([1, 0, 0, 1], -32), ([2, 0, 0, 1], 16)]

/-- The numerator of the soft letter of `j₁`. -/
def j1C : CPoly := [([0, 0, 0, 1], -32)]

/-- The numerator of `F`. -/
def f1P : CPoly := [([0, 0, 1, 2], 4), ([0, 0, 2, 3], 4), ([1, 0, 2, 3], -4)]

/-- The numerator of `F′`. -/
def f1pP : CPoly := [([0, 0, 2, 4], -12), ([1, 0, 2, 4], 8)]

private theorem j1_check0 : OneLetter.check ThmR.J1.data (ThmR.J1.data.terms.getD 0 ⟨0, [], []⟩)
    1 1 [⟨0, [1], true⟩] [[0]] lowR [[j1P]] [] = true := by decide +kernel

private theorem j1_check1 : OneLetter.check ThmR.J1.data (ThmR.J1.data.terms.getD 1 ⟨0, [], []⟩)
    1 1 [⟨0, [1], false⟩] [[]] lowR [[j1A]] [0] = true := by decide +kernel

private theorem j1_check2 : OneLetter.check ThmR.J1.data (ThmR.J1.data.terms.getD 2 ⟨0, [], []⟩)
    1 1 [⟨0, [1], true⟩] [[0]] lowR [[j1C]] [] = true := by decide +kernel

private theorem f1_check : OneLetter.check ThmR.F1.data (ThmR.F1.data.terms.getD 0 ⟨0, [], []⟩)
    1 1 [⟨0, [1], true⟩] [[0]] [(0, [([0, 0, 1, 1], 1)])] [[f1P]] [] = true := by decide +kernel

private theorem f1p_check : OneLetter.check ThmR.F1p.data (ThmR.F1p.data.terms.getD 0 ⟨0, [], []⟩)
    1 1 [⟨0, [1], true⟩] [[0]] [(0, [([0, 0, 1, 1], 1)])] [[f1pP]] [] = true := by decide +kernel

private theorem j1_red0 : combOk (massTab 1) massBasis₁ [[], [], [], [([], 8)]] j1P [([], 1)]
    [(0, [([], -16), ([1], 16)])] [] = true := by decide +kernel

private theorem j1_red1 : combOk (sharpTab 1) [shP₁] [[([], -16), ([1], 16)]] j1A [([1], 1)]
    [(0, [([], -16), ([1], 32), ([2], -16)])] [] = true := by decide +kernel

private theorem j1_red2 : combOk (massTab 1) massBasis₁ [[([], -32)]] j1C [([], 1)] [] [] =
    true := by decide +kernel

private theorem f1_red : combOk (massTab 1) massBasis₁ [[], [], [], [], [([], 1)]] f1P [([], 1)]
    [] [] = true := by decide +kernel

private theorem f1p_red : combOk (massTab 1) massBasis₁ [[], [], [], [], [], [([], -12), ([1], 8)]]
    f1pP [([], 1)] [] [] = true := by decide +kernel

/-! ### Densities as sums of letters -/

/-- **The electron integral of a density is the sum of those of its letters**, if they converge. -/
theorem partInt_dens {p q : ℕ} (D : ThmR.Data) (d : ℂ) (a : Fin p → ℝ)
    (h : ∀ X ∈ D.terms, IntegrableOn (fun y : Fin q → ℝ => D.letter X d (Fin.append a y))
      (orth (Fin q))) : partInt (q := q) (D.dens d) a =
        (D.terms.map fun X => ∫ y in orth (Fin q), D.letter X d (Fin.append a y)).sum := by
  have e (y : Fin q → ℝ) : D.dens d (Fin.append a y) =
      (D.terms.map fun X => D.letter X d (Fin.append a y)).sum := by
    simp only [ThmR.Data.dens, ThmR.Data.letter, List.sum_map_mul_left]
  simp only [partInt, e]
  revert h
  generalize D.terms = l
  intro h
  have key : IntegrableOn (fun y : Fin q → ℝ =>
      (l.map fun X => D.letter X d (Fin.append a y)).sum) (orth (Fin q)) ∧
      ∫ y in orth (Fin q), (l.map fun X => D.letter X d (Fin.append a y)).sum =
        (l.map fun X => ∫ y in orth (Fin q), D.letter X d (Fin.append a y)).sum := by
    induction l with
    | nil => simp
    | cons X l ih =>
      obtain ⟨i, e⟩ := ih fun Y hY => h Y (by simp [hY])
      have i0 := h X (by simp)
      simp only [List.map_cons, List.sum_cons]
      exact ⟨i0.add i, by rw [integral_add i0 i, e]⟩
  exact key.2

/-! ### The three functions -/

/-- **The hypothesis `LowF`.** -/
theorem lowF_eq {W : LetterVals} (hW : W.F = lowF) : LowF W := by
  unfold LowF LowEq₁
  refine phAll_of fun d h4 _ a ha => ?_
  obtain ⟨i, e⟩ := letter_one f1_check h4 ha
  have h1 := mass_one h4 (ha 0) f1_red (by simp [CPoly.eval, Mono.eval])
  have h2 : oneVal true 1 d (a 0) f1P = fFix d (a 0) :=
    h1.trans (by simp [CPoly.eval, Mono.eval, massVals])
  have h3 : ph a 0 = a 0 := rfl
  have hv := partInt_dens ThmR.F1.data (d : ℂ) a (q := 1) (List.forall_mem_singleton.2 i)
  rw [hW, ETerm.val, hv]
  refine (congrArg _ ((List.sum_singleton).trans e)).trans ?_
  simp [h2, h3, lowF, cx]

/-- **The hypothesis `LowF'`.** -/
theorem lowF'_eq {W : LetterVals} (hW : W.F' = lowF') : LowF' W := by
  unfold LowF' LowEq₁
  refine phAll_of fun d h4 _ a ha => ?_
  obtain ⟨i, e⟩ := letter_one f1p_check h4 ha
  have h1 := mass_one h4 (ha 0) f1p_red (by simp [CPoly.eval, Mono.eval])
  have h2 : oneVal true 1 d (a 0) f1pP = 4 * (d - 3) * fmFix d (a 0) :=
    h1.trans (by simp [CPoly.eval, Mono.eval, massVals, cst]; left; ring)
  have h3 : ph a 0 = a 0 := rfl
  have hv := partInt_dens ThmR.F1p.data (d : ℂ) a (q := 1) (List.forall_mem_singleton.2 i)
  rw [hW, ETerm.val, hv]
  refine (congrArg _ ((List.sum_singleton).trans e)).trans ?_
  simp [h2, h3, lowF', cx]

/-- **The hypothesis `LowJ₁`.** -/
theorem lowJ₁_eq {W : LetterVals} (hW : W.j₁ = lowJ₁) : LowJ₁ W := by
  unfold LowJ₁ LowEq₁
  refine phAll_of fun d h4 _ a ha => ?_
  obtain ⟨i0, e0⟩ := letter_one j1_check0 h4 ha
  obtain ⟨i1, e1⟩ := letter_one j1_check1 h4 ha
  obtain ⟨i2, e2⟩ := letter_one j1_check2 h4 ha
  have hd : d ≠ 0 := by linarith
  have h0 : oneVal true 1 d (a 0) j1P = 8 * zFix d (a 0) :=
    (mass_one h4 (ha 0) j1_red0 (by simp [CPoly.eval, Mono.eval])).trans
      (by simp [CPoly.eval, Mono.eval, massVals])
  have h1 : oneVal false 1 d (a 0) j1A = 16 * (d - 2) / d * shFix d (a 0) :=
    (sharp_one h4 (ha 0) j1_red1 (by simp [CPoly.eval, Mono.eval, cst, hd])).trans
      (by simp [CPoly.eval, Mono.eval, cst]; field_simp; ring)
  have h2 : oneVal true 1 d (a 0) j1C = -32 * eikFix d (a 0) :=
    (mass_one h4 (ha 0) j1_red2 (by simp [CPoly.eval, Mono.eval])).trans
      (by simp [CPoly.eval, Mono.eval, massVals])
  have h3 : ph a 0 = a 0 := rfl
  have hv := partInt_dens ThmR.J1.data (d : ℂ) a (q := 1)
    (List.forall_mem_cons.2 ⟨i0, List.forall_mem_cons.2 ⟨i1, List.forall_mem_singleton.2 i2⟩⟩)
  rw [hW, ETerm.val, hv]
  refine (congrArg _ (congrArg₂ _ e0 (congrArg₂ _ e1 ((List.sum_singleton).trans e2)))).trans ?_
  simp [h0, h1, h2, h3, lowJ₁, cx, expSh]
  ring

/-! ### The same functions in the factors of the counterterm density -/

variable {d b : ℝ}

/-- `j₁` is the density of the charge renormalization with its soft and ultraviolet subtractions. -/
theorem lowJ₁_ct (hd : 0 < d) (hb : 0 < b) : lowJ₁ d b =
    ctF₁ d b + 4 * cx eikFix d b - 2 * (d - 2) / d * cx expSh d b := by
  rw [ctF₁_eq hd hb, lowJ₁]
  simp [cx]

/-- `F` is the form factor of `ctDens`, up to its normalization. -/
theorem lowF_ct (hb : 0 < b) : 8 * (d - 1 : ℂ) * (d - 2) * lowF d b = ctV0One d b := by
  rw [ctV0One_eq hb, lowF]
  simp [cx]

/-- `F′` is the form factor of `ctDens` with one mass insertion, up to its normalization. -/
theorem lowF'_ct (hd : 0 < d) (hb : 0 < b) :
    8 * (d - 1 : ℂ) * (d - 2) * lowF' d b = ctV1One d b := by
  rw [ctV1One_eq hd hb, lowF']
  simp [cx]
  ring

end QED.ChainProof.SetECrossMaj
