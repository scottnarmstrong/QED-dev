/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELowY2
public import QED.ChainProof.SetELetJ2
public import QED.ChainProof.SetELetJ2Two
import QED.ChainProof.SetELowInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The lower function `j₂`

* `lowJ₂`: the value of `j₂`: the density `ctF₂` of the charge renormalization, products of one-loop
  functions, the sharp two-loop letters `P` and the two-soft letters `D`.
* `valJ2a`, `valJ2b`: the electron integrals of the two data, for all positive photon parameters
  and `4 < d < 5`.
* `lowJ₂_eq`: the hypothesis `LowJ₂` for values `W` with this field.
-/

@[expose] public section

open MeasureTheory QED.DimReg.DilVal
open QED.ThreeLoopE QED.ThreeLoopE.OneFix QED.ThreeLoopE.J2aFix QED.ThreeLoopE.OneBlock
open QED.ThreeLoopE.SetECert QED.ThreeLoopE.CtLift QED.ThreeLoopE.Engine
open QED.ChainProof.SetECrossDom
open QED.ChainProof.SetECrossMaj.LetJ2

namespace QED.ChainProof.SetECrossMaj

/-- The term `1` of the data of f2b: the letters in which each electron line is massive and has its
own photon. -/
noncomputable def lowJC (d : ℂ) (x y : ℝ) : ℂ :=
  1 / 16 * (-1024 * (d - 3) / (d ^ 2 - 11 * d + 12) * (cx eik2Fix d x * cx eikFix d y) + 192 *
  (d - 2) / (d ^ 2 - 11 * d + 12) * (cx eik2Fix d x * cx m1Fix d y) + 256 * (d - 3) / (d ^ 2 -
  11 * d + 12) * (cx eik2Fix d x * cx zFix d y) - 128 * d / (d ^ 2 - 11 * d + 12) * (cx eik2Fix
  d x * cx fFix d y) - 256 * (d ^ 2 - 3 * d + 4) / (d ^ 2 - 11 * d + 12) * (cx eikFix d x * cx
  eikFix d y) - 32 * (d ^ 3 - 14 * d ^ 2 + 53 * d - 48) / (d ^ 2 - 11 * d + 12) * (cx eikFix d x
  * cx m1Fix d y) + 64 * (d ^ 2 - 3 * d + 4) / (d ^ 2 - 11 * d + 12) * (cx eikFix d x * cx zFix
  d y) - 128 * (3 * d - 4) / (d ^ 2 - 11 * d + 12) * (cx eikFix d x * cx fFix d y) + (d - 2) ^ 2
  * (d ^ 2 - 8 * d + 4) / (d ^ 2 - 11 * d + 12) * (cx m1Fix d x * cx m1Fix d y) + 8 * (d - 1) *
  (d ^ 2 - 8 * d + 4) / (d ^ 2 - 11 * d + 12) * (cx zFix d x * cx m1Fix d y) - 2 * (3 * d - 4) *
  (d ^ 2 - 8 * d + 4) / (d ^ 2 - 11 * d + 12) * (cx fFix d x * cx m1Fix d y) + 16 * d * (cx
  fmFix d x * cx m1Fix d y))

/-- The sharp two-loop letters `P` of `j₂`. -/
noncomputable def lowJP (d : ℂ) (x y : ℝ) : ℂ :=
  -1 / (4 * d) * vtxDamp j2aPq j2aPCert.value d x y -
    1 / (8 * d) * vtxDamp j2bPq j2bPCert.value d x y

/-- The two-soft letters `D` of `j₂`: the scalar graphs with one more power of an electron line. -/
noncomputable def lowJD (d : ℂ) (x y : ℝ) : ℂ :=
  -16 * (massC j2aPq j2aDV d x y + massC j2bPq j2bDV d x y)

/-- **The function `j₂`.** -/
noncomputable def lowJ₂ (d : ℂ) (x y : ℝ) : ℂ :=
  ctF₂ d x y + lowJP d x y + lowJD d x y + lowJC d x y -
    4 * (cx eikFix d x * cx zFix d y + cx zFix d x * cx eikFix d y) +
    32 * (cx eikFix d x * cx eikFix d y) +
    2 * (d - 2) / d * (cx expSh d x * cx zFix d y) -
    8 * (d - 2) / d * (cx expSh d x * cx eikFix d y) +
    4 * (d - 2) ^ 2 / d ^ 2 * (cx expSh d x * cx expSh d y)

/-! ### Terms in other forms -/

private theorem j2aX_eq (j : ℕ) (hj : (ThmR.J2a.data.tm j).ex = [(13, 4)]) (d : ℂ)
    (α : Fin 5 → ℝ) : ThmR.J2a.data.letter { ThmR.J2a.data.tm j with ex := [(9, 4), (3, 4)] } d α =
      ThmR.J2a.data.letter (ThmR.J2a.data.tm j) d α :=
  letter_ex d α (by
    rw [hj]
    simp [ThmR.Data.p, ThmR.J2a.data, ThmR.J2a.polys, ThmR.ev, ThmR.evM]
    ring)

/-- Two terms of data with the same parts. -/
private theorem letter_congr {D D' : ThmR.Data} {X X' : ThmR.Term} {n : ℕ} {d : ℂ} {α : Fin n → ℝ}
    (hn : D'.nu = D.nu) (hU : D'.p X'.u = D.p X.u)
    (hN : (X'.num.map fun m => ThmR.evC m.1 d * D'.evA m.2 (ThmR.ext α)).sum =
      (X.num.map fun m => ThmR.evC m.1 d * D.evA m.2 (ThmR.ext α)).sum)
    (hE : (X'.ex.map fun e => ThmR.ev (D'.p e.1) (ThmR.ext α) /
        ThmR.ev (D'.p e.2) (ThmR.ext α)).sum =
      (X.ex.map fun e => ThmR.ev (D.p e.1) (ThmR.ext α) / ThmR.ev (D.p e.2) (ThmR.ext α)).sum) :
    D'.letter X' d α = D.letter X d α := by
  simp only [ThmR.Data.letter, ThmR.Data.tval, hn, hU, hN, hE]

/-- The value of an atom. -/
private noncomputable def atm (D : ThmR.Data) (α : Fin 4 → ℝ) (j : ℕ) : ℂ :=
  ThmR.ev (D.at j).1 (ThmR.ext α) / ThmR.ev (D.p (D.at j).2) (ThmR.ext α)

private theorem evA_atm (D : ThmR.Data) (α : Fin 4 → ℝ) (m : List (ℕ × ℕ)) :
    D.evA m (ThmR.ext α) = (m.map fun p => atm D α p.1 ^ p.2).prod := rfl

section Atoms

variable {α : Fin 4 → ℝ}

private theorem u4_ne (h : ∀ i, 0 < α i) : (α 2 * α 3 + α 1 * α 3 + α 1 * α 2 + α 0 * α 3 +
    α 0 * α 1 : ℂ) ≠ 0 := by
  have := h 0; have := h 1; have := h 2; have := h 3
  exact_mod_cast (by positivity : 0 < α 2 * α 3 + α 1 * α 3 + α 1 * α 2 + α 0 * α 3 + α 0 * α 1).ne'

/-- Evaluation of one atom of the data. -/
local macro "atms" : tactic => `(tactic| simp [atm, ThmR.Data.at, ThmR.Data.p, j2bD,
  ThmR.J2b.data, ThmR.ev, ThmR.evM, ThmR.ext])

private theorem at0 : atm ThmR.J2b.data α 0 = (α 2 * α 3 + α 1 * α 3 + α 1 * α 2 : ℂ) /
    (α 2 * α 3 + α 1 * α 3 + α 1 * α 2 + α 0 * α 3 + α 0 * α 1) := by
  atms; ring

private theorem at1 : atm ThmR.J2b.data α 1 = (α 3 : ℂ) / (α 1 + α 3) := by
  atms; ring

private theorem at2 : atm ThmR.J2b.data α 2 = (α 1 + α 3 : ℂ) /
    (α 2 * α 3 + α 1 * α 3 + α 1 * α 2 + α 0 * α 3 + α 0 * α 1) := by
  atms; ring

private theorem at3 : atm ThmR.J2b.data α 3 = (1 : ℂ) / (α 1 + α 3) := by
  atms; ring

private theorem at7 (h : ∀ i, 0 < α i) : atm j2bD α 7 =
    atm ThmR.J2b.data α 1 * (1 - atm ThmR.J2b.data α 0) := by
  have h1 : (α 1 + α 3 : ℂ) ≠ 0 := mod_cast (add_pos (h 1) (h 3)).ne'
  have h2 := u4_ne h
  have e : atm j2bD α 7 = (α 0 * α 3 : ℂ) /
      (α 2 * α 3 + α 1 * α 3 + α 1 * α 2 + α 0 * α 3 + α 0 * α 1) := by atms; ring
  rw [e, at0, at1]
  obtain ⟨U, hU⟩ : ∃ U : ℂ, U = α 2 * α 3 + α 1 * α 3 + α 1 * α 2 + α 0 * α 3 + α 0 * α 1 :=
    ⟨_, rfl⟩
  rw [← hU] at h2 ⊢
  field_simp
  rw [hU]
  ring

private theorem at8 (h : ∀ i, 0 < α i) : atm j2bD α 8 =
    atm ThmR.J2b.data α 1 * atm ThmR.J2b.data α 2 := by
  have h1 : (α 1 + α 3 : ℂ) ≠ 0 := mod_cast (add_pos (h 1) (h 3)).ne'
  have h2 := u4_ne h
  have e : atm j2bD α 8 = (α 3 : ℂ) /
      (α 2 * α 3 + α 1 * α 3 + α 1 * α 2 + α 0 * α 3 + α 0 * α 1) := by atms; ring
  rw [e, at1, at2]
  field_simp

private theorem at9 (h : ∀ i, 0 < α i) : atm j2bD α 9 = atm ThmR.J2b.data α 3 +
    atm ThmR.J2b.data α 1 ^ 2 * atm ThmR.J2b.data α 2 := by
  have h1 : (α 1 + α 3 : ℂ) ≠ 0 := mod_cast (add_pos (h 1) (h 3)).ne'
  have h2 := u4_ne h
  have e : atm j2bD α 9 = (α 0 + α 2 + α 3 : ℂ) /
      (α 2 * α 3 + α 1 * α 3 + α 1 * α 2 + α 0 * α 3 + α 0 * α 1) := by atms; ring
  rw [e, at1, at2, at3]
  obtain ⟨U, hU⟩ : ∃ U : ℂ, U = α 2 * α 3 + α 1 * α 3 + α 1 * α 2 + α 0 * α 3 + α 0 * α 1 :=
    ⟨_, rfl⟩
  rw [← hU] at h2 ⊢
  field_simp
  rw [hU]
  ring

private theorem exX : ([(10, 8), (7, 8)].map fun e : ℕ × ℕ => ThmR.ev (j2bD.p e.1) (ThmR.ext α) /
    ThmR.ev (j2bD.p e.2) (ThmR.ext α)).sum = ([(9, 8)].map fun e : ℕ × ℕ =>
      ThmR.ev (ThmR.J2b.data.p e.1) (ThmR.ext α) /
        ThmR.ev (ThmR.J2b.data.p e.2) (ThmR.ext α)).sum := by
  simp [ThmR.Data.p, j2bD, ThmR.J2b.data, ThmR.ev, ThmR.evM]
  ring

private theorem j2bX4_eq (d : ℂ) : j2bD.letter j2bX4 d α =
    ThmR.J2b.data.letter (ThmR.J2b.data.tm 4) d α :=
  letter_congr rfl rfl rfl exX

private theorem tm3_num : (ThmR.J2b.data.tm 3).num =
    [([128, -96, -32, 32, 0, -2], [(2, 3), (1, 3)]), ([-384, 256, 104, -84, -2, 5], [(2, 3),
    (1, 2)]), ([384, -224, -112, 72, 4, -4], [(2, 3), (1, 1)]), ([64, -32, -32, 16, 4, -2],
    [(2, 2), (3, 1), (1, 1)]), ([-128, 64, 40, -20, -2, 1], [(2, 3)]), ([-96, 80, 16, -24, 2,
    1], [(2, 2), (3, 1)])] := rfl

private theorem j2bX3_eq (h : ∀ i, 0 < α i) (d : ℂ) : j2bD.letter j2bX3 d α =
    ThmR.J2b.data.letter (ThmR.J2b.data.tm 3) d α :=
  letter_congr rfl rfl (by
    have e : atm j2bD α 2 = atm ThmR.J2b.data α 2 := rfl
    simp only [tm3_num, j2bX3, evA_atm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.prod_cons, List.prod_nil, e, at8 h, at9 h, ThmR.evC]
    push_cast
    ring) exX

private theorem j2bX0_eq (h : ∀ i, 0 < α i) (d : ℂ) : j2bD.letter j2bX0 d α =
    ThmR.J2b.data.letter j2bY0 d α :=
  letter_congr rfl rfl (by
    have e : atm j2bD α 2 = atm ThmR.J2b.data α 2 := rfl
    have e0 : atm j2bD α 0 = atm ThmR.J2b.data α 0 := rfl
    simp only [j2bY0, j2bX0, evA_atm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.prod_cons, List.prod_nil, e, e0, at7 h, at8 h, at9 h, ThmR.evC]
    push_cast
    ring) rfl

private theorem chkSoft : LabelNum.nChk ctLine2b ctExt2b SetEThree.sgT
    [1, 1, 0, 3, 2, 0, 0, 0, 0] (ctPad2 F2bBare.softD) F2bBare.blk F2bBare.atm 1 j2bY0.num =
      true := by decide +kernel

/-- **The first term of f2b** is the integrand of `ctF₂` and the two-soft letter. -/
private theorem j2b0_eq (h : ∀ i, 0 < α i) (d : ℂ) :
    ThmR.J2b.data.letter (ThmR.J2b.data.tm 0) d α = ctInt ctLine2b ctExt2b [1, 1, 0, 3, 2]
      (ctPad2 (f2bV0tTarget ++ F2bBare.v0tCompletion)) d (CtLowB.par α) +
        j2bD.letter j2bX0 d α := by
  have h1 := CtLowB.ctJB h d
  have h2 := CtLowB.ct_eq h d (S := ThmR.J2b.data) (X := j2bY0) (T := F2bBare.softD) chkSoft
    rfl rfl (by decide) (by decide)
  rw [Int.cast_one, one_mul] at h2
  have e (X : ThmR.Term) : ThmR.J2b.data.letter X d α =
      (α 2 : ℂ) ^ 2 * α 3 * ThmR.J2b.data.tval X d (ThmR.ext α) := by
    rw [ThmR.Data.letter]
    simp [Fin.prod_univ_succ, ThmR.J2b.data]
  rw [j2bX0_eq h, e, e, h2]
  exact h1

end Atoms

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
theorem j2a0_val {d : ℝ} (h4 : 4 < d) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 3 → ℝ => ThmR.J2a.data.letter (ThmR.J2a.data.tm 0) d
      (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin 3), ThmR.J2a.data.letter (ThmR.J2a.data.tm 0) d (Fin.append a y) =
        2 * ctTwoA 2 (f2aV0tTarget ++ ctF2aV0tRem) d (a 0) (a 1) := by
  have e1 (y : Fin 3 → ℝ) : (Fin.append a y : Fin 5 → ℝ) = ![a 0, a 1, y 0, y 1, y 2] := by
    funext i; fin_cases i <;> rfl
  have e2 (y : Fin 3 → ℝ) : ThmR.J2a.data.letter (ThmR.J2a.data.tm 0) d (Fin.append a y) =
      (y 0 * y 1 * y 2 : ℂ) * ThmR.J2a.data.tval (ThmR.J2a.data.tm 0) d
        (ThmR.ext ![a 0, a 1, y 0, y 1, y 2]) := by
    rw [e1, ThmR.Data.letter]
    simp [Fin.prod_univ_succ, ThmR.J2a.data, mul_assoc]
  simp only [e2]
  refine ⟨?_, CtLow.intJ d (ha 0) (ha 1)⟩
  have h : IntegrableOn _ (orth (Fin 3)) := (integrable_term (q := 3) (by decide)
    (L := ctLine2a) (e := ctExt2a) (by decide)
    (fun i => (([1, 1, 0, 2, 2, 2] : List ℤ).getD i 0 - 1).toNat)
    (ctNum ctLine2a ctExt2a [1, 1, 0, 2, 2, 2] (ctPad2 (f2aV0tTarget ++ ctF2aV0tRem)))
    (d := (d : ℂ)) (by simp; linarith) (mem3 (ha 0) (ha 1))).const_mul 2
  refine h.congr_fun (fun y hy => ?_) measurableSet_orth
  have h3 := CtLow.ctJ (α := Fin.append a y) (pos_ext ha hy) d
  simp only [e1] at h3
  have h2 : (Fin.append ![a 0, a 1, 1] y : Fin (3 + 3) → ℝ) =
      ![a 0, a 1, 1, y 0, y 1, y 2] := by funext i; fin_cases i <;> rfl
  simp only [h2]
  exact h3.symm

/-- **The first term of f2b**, integrated over the electrons: the unsubtracted term and the two-soft
letter. -/
theorem j2b0U_val {d : ℝ} (h4 : 4 < d) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 2 → ℝ => ThmR.J2b.data.letter (ThmR.J2b.data.tm 0) d
      (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin 2), ThmR.J2b.data.letter (ThmR.J2b.data.tm 0) d (Fin.append a y) =
        2 * ctTwoB 3 2 (f2bV0tTarget ++ F2bBare.v0tCompletion) d (a 0) (a 1) -
          256 * massC j2bPq j2bDV d (a 0) (a 1) := by
  obtain ⟨i, e⟩ := j2b0_val h4 ha
  have h : IntegrableOn _ (orth (Fin 2)) := integrable_term (q := 2) (by decide)
    (L := ctLine2b) (e := ctExt2b) (by decide)
    (fun i => (([1, 1, 0, 3, 2] : List ℤ).getD i 0 - 1).toNat)
    (ctNum ctLine2b ctExt2b [1, 1, 0, 3, 2] (ctPad2 (f2bV0tTarget ++ F2bBare.v0tCompletion)))
    (d := (d : ℂ)) (by simp; linarith) (mem3 (ha 0) (ha 1))
  have h2 (y : Fin 2 → ℝ) : (Fin.append ![a 0, a 1, 1] y : Fin (3 + 2) → ℝ) =
      CtLowB.par (Fin.append a y) := by funext i; fin_cases i <;> rfl
  have e0 : ∀ y ∈ orth (Fin 2), ctInt ctLine2b ctExt2b [1, 1, 0, 3, 2] (ctPad2 (f2bV0tTarget ++
      F2bBare.v0tCompletion)) d (Fin.append ![a 0, a 1, 1] y) +
        j2bD.letter j2bX0 d (Fin.append a y) =
          ThmR.J2b.data.letter (ThmR.J2b.data.tm 0) d (Fin.append a y) := fun y hy => by
    rw [h2]
    exact (j2b0_eq (pos_ext ha hy) d).symm
  refine ⟨(h.add i).congr_fun e0 measurableSet_orth, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_orth e0]
  refine (integral_add h i).trans ?_
  have h1 : ctFac [3, 2] = 1 / 2 := by simp [ctFac]
  rw [e, ctTwoB, h1, eInt]
  simp only [ctInt, term]
  ring

/-! ### The two data -/

/-- **The integral of the data `J2a`.** -/
theorem valJ2a {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    partInt (q := 3) (ThmR.J2a.data.dens d) a =
      2 * ctTwoA 2 (f2aV0tTarget ++ ctF2aV0tRem) d (a 0) (a 1) -
        4 / d * vtxDamp j2aPq j2aPCert.value d (a 0) (a 1) -
        256 * massC j2aPq j2aDV d (a 0) (a 1) +
        32 * (d - 2) / d * (cx zFix d (a 0) * cx expSh d (a 1) +
          cx expSh d (a 0) * cx zFix d (a 1)) +
        128 * (d - 2) ^ 2 / d ^ 2 * (cx expSh d (a 0) * cx expSh d (a 1)) -
        64 * (cx eikFix d (a 0) * cx zFix d (a 1) + cx zFix d (a 0) * cx eikFix d (a 1)) -
        128 * (d - 2) / d * (cx eikFix d (a 0) * cx expSh d (a 1) +
          cx expSh d (a 0) * cx eikFix d (a 1)) +
        512 * (cx eikFix d (a 0) * cx eikFix d (a 1)) := by
  obtain ⟨i0, e0⟩ := j2a0_val h4 ha
  obtain ⟨i1, e1⟩ := j2a1_val h4 h5 ha
  obtain ⟨i2, e2⟩ := j2a2_val h4 h5 ha
  obtain ⟨i3, e3⟩ := j2a3_val h4 ha
  obtain ⟨i4, e4⟩ := j2a4_val h4 h5 ha
  obtain ⟨i5, e5⟩ := j2a5_val h4 h5 ha
  obtain ⟨i6, e6⟩ := j2a6_val h4 ha
  obtain ⟨i7, e7⟩ := j2a7_val h4 h5 ha
  obtain ⟨i8, e8⟩ := j2a8_val h4 h5 ha
  obtain ⟨i9, e9⟩ := j2a9_val h4 h5 ha
  obtain ⟨i10, e10⟩ := j2a10_val h4 h5 ha
  obtain ⟨i11, e11⟩ := j2a11_val h4 h5 ha
  obtain ⟨i12, e12⟩ := j2a12_val h4 h5 ha
  simp only [j2aX3, j2aX_eq 3 rfl] at i3 e3
  simp only [j2aX4, j2aX_eq 4 rfl] at i4 e4
  simp only [j2aX5, j2aX_eq 5 rfl] at i5 e5
  have ht : ThmR.J2a.data.terms = [ThmR.J2a.data.tm 0, ThmR.J2a.data.tm 1, ThmR.J2a.data.tm 2,
    ThmR.J2a.data.tm 3, ThmR.J2a.data.tm 4, ThmR.J2a.data.tm 5, ThmR.J2a.data.tm 6,
    ThmR.J2a.data.tm 7, ThmR.J2a.data.tm 8, ThmR.J2a.data.tm 9, ThmR.J2a.data.tm 10,
    ThmR.J2a.data.tm 11, ThmR.J2a.data.tm 12] := rfl
  rw [partInt_dens ThmR.J2a.data (d : ℂ) a (q := 3) (by
    rw [ht]
    simp only [List.forall_mem_cons]
    exact ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, by simp⟩), ht]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e0, e1, e2, e3, e4, e5, e6,
    e7, e8, e9, e10, e11, e12]
  simp only [cx, Complex.ofReal_re]
  push_cast
  ring

/-- **The integral of the data `J2b`.** -/
theorem valJ2b {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    partInt (q := 2) (ThmR.J2b.data.dens d) a =
      2 * ctTwoB 3 2 (f2bV0tTarget ++ F2bBare.v0tCompletion) d (a 0) (a 1) -
        2 / d * vtxDamp j2bPq j2bPCert.value d (a 0) (a 1) -
        256 * massC j2bPq j2bDV d (a 0) (a 1) + 16 * lowJC d (a 0) (a 1) +
        128 * (d - 2) / d * (cx eikFix d (a 0) * cx expSh d (a 1)) -
        32 * (d - 2) / d * (cx zFix d (a 0) * cx expSh d (a 1)) -
        64 * (d - 2) ^ 2 / d ^ 2 * (cx expSh d (a 0) * cx expSh d (a 1)) := by
  obtain ⟨i0, e0⟩ := j2b0U_val h4 ha
  obtain ⟨i1, e1⟩ := j2b1_val h4 h5 ha
  obtain ⟨i2, e2⟩ := j2b2_val h4 h5 ha
  obtain ⟨i3, e3⟩ := j2b3_val h4 ha
  obtain ⟨i4, e4⟩ := j2bx4_val h4 h5 ha
  have t3 : ∀ y ∈ orth (Fin 2), j2bD.letter j2bX3 d (Fin.append a y) =
      ThmR.J2b.data.letter (ThmR.J2b.data.tm 3) d (Fin.append a y) := fun y hy =>
    j2bX3_eq (pos_ext ha hy) d
  replace i3 := i3.congr_fun t3 measurableSet_orth
  rw [setIntegral_congr_fun measurableSet_orth t3] at e3
  simp only [j2bX4_eq] at i4 e4
  have ht : ThmR.J2b.data.terms = [ThmR.J2b.data.tm 0, ThmR.J2b.data.tm 1, ThmR.J2b.data.tm 2,
    ThmR.J2b.data.tm 3, ThmR.J2b.data.tm 4] := rfl
  rw [partInt_dens ThmR.J2b.data (d : ℂ) a (q := 2) (by
    rw [ht]
    simp only [List.forall_mem_cons]
    exact ⟨i0, i1, i2, i3, i4, by simp⟩), ht]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e0, e1, e2, e3, e4]
  simp only [lowJC, cx, Complex.ofReal_re]
  push_cast
  ring

/-! ### The hypothesis -/

/-- **The hypothesis `LowJ₂`.** -/
theorem lowJ₂_eq {W : LetterVals} (hW : W.j₂ = lowJ₂) : LowJ₂ W := by
  unfold LowJ₂
  refine lowEq₂_of (phAll_of fun d h4 h5 a ha => ?_)
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < d).ne'
  simp only [ETerm.val, valJ2a h4 h5 ha, valJ2b h4 h5 ha, hW, lowJ₂, lowJP, lowJD, ctF₂]
  field_simp
  ring

end QED.ChainProof.SetECrossMaj
