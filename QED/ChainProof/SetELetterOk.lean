/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterAlg
public import QED.ChainProof.SetELetterRelVtx
public import QED.ChainProof.SetELetF3jA
public import QED.ChainProof.SetELetF3jP
public import QED.ChainProof.SetERelWard
public import QED.ChainProof.SetERelYP

/-!
# The algebraic statement with the values of all letters

Every letter of set (e) has a proved value; `closedVals` collects the four that are arguments of
`letterAlg_of_rel`, and `closedRows` are the rows `R` read off from the values. Then

| part of the hypotheses | from |
|---|---|
| `Ok.rowB`, `Ok.rowG` | `RelSharpB`, `RelSharpG` |
| `Ok.rowH`, `Ok.rowJ`, `Ok.jP` | proved here |
| `RowRel.form` | proved here, by the choice of `V₀a`, `V₀b` |
| `RowRel.mass` | `RelMassA`, `RelMassB`: the parts f2a and f2b |
| `RowRel.soft` | `RelSoftA`, `RelSoftB`: the parts f2a and f2b |

`letterAlg_closed` is `LetterAlg` for these values. Its hypotheses are the relations of the table
and `RelHardB`, `RelHardIA`, `RelHardIB`; they are not proved here.
-/

@[expose] public section

open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.SetECert
open QED.ThreeLoopE.GaussLetter J2aFix OneFix OneBlock
open QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

/-! ### The values -/

/-- The value of the letter `A` of f3j. -/
noncomputable def F3j.jValA : List LVal :=
  [.two (fun _ => 1) (cx m1Fix) (massC [(1, 0), (1, 1)] SetEF3j.LetA.jMN),
    .two (fun d => 16 * (d - 1) * (d - 2) ^ 2 / d) (cx expSh) F3j.a2bBare]

/-- The values of the terms `2`, `4` of f3h and of the letters `P`, `A` of f3j. -/
noncomputable def closedVals : OpenVals := ⟨F3h.val2, F3h.val2, F3j.jValP, F3j.jValA⟩

/-- **The rows of the letters `A` and `D`**, read off from the values. -/
noncomputable def closedRows : RowVals where
  V₀a := ctTwoA 2 (f2aV0pTarget ++ ctF2aV0pRem)
  V₀b := ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem)
  mb d x y := -32 * (d - 1) * (d - 2) * massC [(1, 0), (1, 1), (0, 1)] F3b.AosG0 d x y
  mg d x y := -32 * (d - 1) * (d - 2) * massC [(1, 0), (1, 1), (0, 1)] F3g.AosG0 d x y
  mj d x y := -2 * massC [(1, 0), (1, 1)] SetEF3j.LetA.jMN d x y
  mh d x y := -4 * F3h.cx₂ F3h.hM d x y
  eb d x y := -128 * (d - 1) * (d - 2) * massC [(1, 0), (1, 1), (0, 1)] F3b.DG0 d x y
  eg d x y := -128 * (d - 1) * (d - 2) * massC [(1, 0), (1, 1), (0, 1)] F3g.DG0 d x y
  ej d x y := -512 * (d - 1) * (d - 2) * F3j.scalC d x y
  eh d x y := 2 * F3h.cx₂ F3h.hD d x y

/-! ### The relations -/

/-- The sharp row of f3b: the letters `A` and `A:fw` are the part f2a of the form factor. -/
def RelSharpB : Prop := ∀ d a b : ℝ, 4 < d → 0 < a → 0 < b →
  massVal [(1, 0), (1, 1), (0, 1)] F3b.AN d a b -
    (d - 1) * massVal [(1, 0), (1, 1), (0, 1)] F3b.AfwG0 d a b = (d - 2) ^ 2 / 4 * crossFix d a b

/-- The sharp row of f3g. -/
def RelSharpG : Prop := ∀ d a b : ℝ, 4 < d → 0 < a → 0 < b →
  massVal [(1, 0), (1, 1), (0, 1)] F3g.AN d a b -
    (d - 1) * massVal [(1, 0), (1, 1), (0, 1)] F3g.AfwG0 d a b = (d - 2) ^ 2 / 4 * crossFix d a b

/-- The mass insertions of f3b and f3g are the part f2a of the form factor with one mass insertion,
in the mean. -/
def RelMassA : Prop := ForPh₂ fun d x y =>
  (closedRows.mb d x y + 1 / 2 * closedRows.mg d x y) +
      (closedRows.mb d y x + 1 / 2 * closedRows.mg d y x) =
    ctTwoA 3 (f2aV1pTarget ++ ctF2aV1pRem) d x y + ctTwoA 3 (f2aV1pTarget ++ ctF2aV1pRem) d y x

/-- The mass insertions of f3j and f3h are the part f2b, in the mean. -/
def RelMassB : Prop := ForPh₂ fun d x y =>
  (1 / 4 * closedRows.mj d x y + 1 / 6 * closedRows.mh d x y) +
      (1 / 4 * closedRows.mj d y x + 1 / 6 * closedRows.mh d y x) =
    ctTwoB 4 3 (f2bV1pTarget ++ ctF2bV1pRem) d x y + ctTwoB 4 3 (f2bV1pTarget ++ ctF2bV1pRem) d y x

/-- The soft rows of f3b and f3g are the part f2a of the soft term of `j₂`, in the mean. -/
def RelSoftA : Prop := ForPh₂ fun d x y =>
  (closedRows.eb d x y + 1 / 2 * closedRows.eg d x y) +
      (closedRows.eb d y x + 1 / 2 * closedRows.eg d y x) =
    -16 * projP d * (massC j2aPq LetJ2.j2aDV d x y + massC j2aPq LetJ2.j2aDV d y x)

/-- The soft rows of f3j and f3h are the part f2b of the soft term of `j₂`, in the mean. -/
def RelSoftB : Prop := ForPh₂ fun d x y =>
  (1 / 4 * closedRows.ej d x y + 1 / 6 * closedRows.eh d x y) +
      (1 / 4 * closedRows.ej d y x + 1 / 6 * closedRows.eh d y x) =
    -16 * projP d * (massC j2bPq LetJ2.j2bDV d x y + massC j2bPq LetJ2.j2bDV d y x)

/-- **The relations of the rows** from their parts. -/
theorem closedRows_rel (mA : RelMassA) (mB : RelMassB) (sA : RelSoftA) (sB : RelSoftB) :
    RelRows closedRows := fun d h4 h5 =>
  { form := fun x y _ _ => by
      simp only [closedRows, ctV0Two]
    mass := fun x y hx hy => by
      have h1 := mA d h4 h5 x y hx hy
      have h2 := mB d h4 h5 x y hx hy
      simp only [ctV1Two]
      linear_combination h1 + h2
    soft := fun x y hx hy => by
      have h1 := sA d h4 h5 x y hx hy
      have h2 := sB d h4 h5 x y hx hy
      simp only [lowJD]
      linear_combination h1 + h2 }

/-! ### The rows of the values -/

section
variable {d : ℝ} {a : Fin 3 → ℝ}

/-- `shK` in `expSh`. -/
theorem shK_eq {x : ℝ} (hx : 0 < x) : shK d x = 16 * (d - 2) / d * cx expSh d x := by
  have hc : (x : ℂ) ^ (1 - (d : ℂ) / 2) = ((x ^ (1 - d / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx.le]
    push_cast
    rfl
  simp only [shK, hc, cx, expSh, shFix, Complex.ofReal_re]
  push_cast
  ring

/-- A row of f3b or f3g: the three letters `A` and the letter `D`. -/
theorem row_aux {A F M D : CPoly} (h4 : 4 < d) (h5 : d < 5) (ha : a ∈ orth (Fin 3))
    (h : ∀ d a b : ℝ, 4 < d → 0 < a → 0 < b → massVal [(1, 0), (1, 1), (0, 1)] A d a b -
      (d - 1) * massVal [(1, 0), (1, 1), (0, 1)] F d a b = (d - 2) ^ 2 / 4 * crossFix d a b) :
    mean [.two (fun d => 256 * (d - 1) / d) (cx expSh) (massC [(1, 0), (1, 1), (0, 1)] A),
      .two (fun d => 16 * (d - 2) * (d - 1)) (cx m1Fix) (massC [(1, 0), (1, 1), (0, 1)] M),
      .two (fun d => -256 * (d - 1) ^ 2 / d) (cx expSh) (massC [(1, 0), (1, 1), (0, 1)] F),
      .two (fun d => -128 * (d - 2) * (d - 1)) (cx fFix) (massC [(1, 0), (1, 1), (0, 1)] D)] d a =
    mean [.two (fun _ => 1 / 4) shK closedRows.V₀a,
      .two (fun _ => -1) ctS₁ fun d x y => -32 * (d - 1) * (d - 2) *
        massC [(1, 0), (1, 1), (0, 1)] M d x y,
      .two (fun _ => 1) (cx fFix) fun d x y => -128 * (d - 1) * (d - 2) *
        massC [(1, 0), (1, 1), (0, 1)] D d x y] d a := by
  have n := (den_ne h4 h5).1
  refine photonSym_eq_mean ha fun x hx => ?_
  have p := mem_orth.1 hx
  have h1 := congrArg (fun x : ℝ => (x : ℂ)) (h d (x 1) (x 2) h4 (p 1) (p 2))
  have h2 := relBareA d h4 h5 _ _ (p 1) (p 2)
  push_cast at h1
  simp only [lsum, LVal.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, closedRows,
    h2, shK_eq (p 0), ctS₁_eq (by linarith : 0 < d) (p 0), massC, cx, cx₂, projP,
    Complex.ofReal_re]
  push_cast
  field_simp
  linear_combination 2048 * ((d : ℂ) - 1) * (expSh d (x 0) : ℂ) * h1

/-- **The values satisfy the conditions of `letterAlg_of_rel`.** -/
theorem closedVals_ok (hB : RelSharpB) (hG : RelSharpG) :
    closedVals.Ok closedRows where
  rowB d h4 h5 a ha := row_aux h4 h5 ha hB
  rowG d h4 h5 a ha := row_aux h4 h5 ha hG
  rowH d h4 h5 a ha := by
    have n := (den_ne h4 h5).1
    refine photonSym_eq_mean ha fun x hx => ?_
    have p := mem_orth.1 hx
    simp only [closedVals, F3h.val1, F3h.val2, RowVals.rowH, List.cons_append, List.nil_append,
      lsum, LVal.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, closedRows,
      shK_eq (p 0), ctS₁_eq (by linarith : 0 < d) (p 0), cx, Complex.ofReal_re]
    push_cast
    ring
  rowJ d h4 h5 a ha := by
    have n := (den_ne h4 h5).1
    refine photonSym_eq_mean ha fun x hx => ?_
    have p := mem_orth.1 hx
    have h2 := relBareB d h4 h5 _ _ (p 1) (p 2)
    simp only [closedVals, F3j.jValA, F3j.jValD, RowVals.rowJ, List.cons_append, List.nil_append,
      lsum, LVal.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, closedRows, h2,
      shK_eq (p 0), ctS₁_eq (by linarith : 0 < d) (p 0), cx, projP, Complex.ofReal_re]
    push_cast
    ring
  jP d h4 h5 a ha := by
    obtain ⟨n, -, n3, n4⟩ := den_ne h4 h5
    simp only [closedVals, F3j.jValP, pRedJ, mean_two, mean_nil, Q2_wardB _ h4 h5 ha relWardB]
    field_simp
    ring

end

/-- **`LetterAlg` with the proved values of all letters**, from the relations of the rows and of
the hard blocks. -/
theorem letterAlg_closed (hB : RelSharpB) (hG : RelSharpG) (mA : RelMassA) (mB : RelMassB)
    (sA : RelSoftA) (sB : RelSoftB) (kB : RelHardB) (kIA : RelHardIA) (kIB : RelHardIB) :
    LetterAlg ctDens closedVals.W :=
  letterAlg_of_rel (closedVals_ok hB hG) (closedRows_rel mA mB sA sB) relVtxA relVtxB relVtxQ
    relVtxG relWardA relWardB kB kIA kIB relYP

end QED.ChainProof.SetECrossMaj
