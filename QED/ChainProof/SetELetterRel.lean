/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterRowA
public import QED.ChainProof.SetELetFamAD
public import QED.ChainProof.SetELetFamC
public import QED.ChainProof.SetELetF3bB
public import QED.ChainProof.SetELetF3bP
public import QED.ChainProof.SetELetF3gPQ
public import QED.ChainProof.SetELetF3iAB
public import QED.ChainProof.SetELetF3jC
public import QED.ChainProof.SetELowA2
public import QED.ChainProof.SetELowJ2
public import QED.ThreeLoopE.SetECrossLink
public import QED.ThreeLoopE.SetESelfE

/-!
# The relations between the two-loop functions of the letters

`LetterAlg` needs relations between the functions of two photons that occur in the values of the
letters. Each is a definition here, for every real `d` in `(4, 5)` and all positive photon
parameters; a relation "in the mean" is for the sum of the two orders of the photons.

| relation | content | status |
|---|---|---|
| `RelRows` | rows of the self-energy block (`RowRel`) | hypothesis; offline, exact modulo a prime |
| `RelVtxA`, `RelVtxB`, `RelVtxQ`, `RelVtxG` | the vertex blocks | hypothesis; exact offline |
| `RelWardA`, `RelWardB` | `V` against `W`, crossed and rainbow | hypothesis; **numerical only** |
| `RelHardB`, `RelHardIA`, `RelHardIB` | hard blocks of f3b `B`, f3i `A`, `B` | **numerical only** |
| `RelYP` | the letters `P` of `y₂` in `W` and `M` | hypothesis; **numerical only** in this form |
| `relBareA`, `relBareB` | the two parts of `ctV0Two` | proved here |
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.SetECert
open QED.ThreeLoopE.GaussLetter
open QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

/-- A statement for every `d` in `(4, 5)` and all positive parameters of two photons. -/
def ForPh₂ (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ d : ℝ, 4 < d → d < 5 → ∀ x y : ℝ, 0 < x → 0 < y → P d x y

/-! ### Relation 1: the rows of the self-energy block -/

/-- **The rows of `A` and `D`** in f3b, f3g, f3h, f3j, with the letter `D` of `j₂`. -/
def RelRows (R : RowVals) : Prop := ∀ d : ℝ, 4 < d → d < 5 → RowRel R lowJD d

/-! ### Relation 2: the vertex blocks -/

/-- **The crossed vertex block of `j₂`** is the sum of the blocks `P` of f3a, `P` of f3c and `Q` of
f3a, in each order of the photons. -/
def RelVtxA : Prop := ForPh₂ fun d x y =>
  vtxDamp aPq aPV d x y + vtxDamp cPq cPV d x y + vtxDamp aQq aQV d x y =
    vtxDamp j2aPq j2aPCert.value d x y

/-- **The rainbow vertex block of `j₂`** in the blocks `P` of f3d and f3b, in each order of the
photons. -/
def RelVtxB : Prop := ForPh₂ fun d x y =>
  2 * vtxDamp dPq dPV d x y + 4 * vtxDamp bPq bPV d x y = vtxDamp j2bPq j2bPCert.value d x y

/-- The block `Q` of f3a is the block `P` with the two photons exchanged. -/
def RelVtxQ : Prop := ForPh₂ fun d x y => vtxDamp aQq aQV d x y = vtxDamp aPq aPV d y x

/-- The block `P` of f3g is that of f3b, with two lines renamed. -/
def RelVtxG : Prop := ForPh₂ fun d x y => vtxDamp gPq gPV d x y = vtxDamp bPq bPV d x y

/-- The block `Q` of f3d is the block `P` of f3a. -/
theorem vtxDamp_dQ : vtxDamp dQq dQV = vtxDamp aPq aPV := rfl

/-- The block `Q` of f3g is the block `P` of f3b. -/
theorem vtxDamp_gQ : vtxDamp gQq gQV = vtxDamp bPq bPV := rfl

/-- The vertex blocks of the letters `P`, `Q` of f3a, f3c, f3d, f3b, f3g, with their weights. -/
noncomputable def vtxSum (d : ℂ) (x y : ℝ) : ℂ :=
  vtxDamp aPq aPV d x y + vtxDamp aQq aQV d x y + 2 * vtxDamp cPq cPV d x y +
    2 * vtxDamp dPq dPV d x y + 2 * vtxDamp dQq dQV d x y + 2 * vtxDamp bPq bPV d x y +
    vtxDamp gPq gPV d x y + vtxDamp gQq gQV d x y

/-- **The vertex blocks of the three-loop families add up to those of `j₂`**, in the mean. -/
theorem vtxSum_eq (hA : RelVtxA) (hB : RelVtxB) (hQ : RelVtxQ) (hG : RelVtxG) :
    ForPh₂ fun d x y => vtxSum d x y + vtxSum d y x =
      2 * vtxDamp j2aPq j2aPCert.value d x y + vtxDamp j2bPq j2bPCert.value d x y +
        (2 * vtxDamp j2aPq j2aPCert.value d y x + vtxDamp j2bPq j2bPCert.value d y x) := by
  intro d h4 h5 x y hx hy
  simp only [vtxSum, vtxDamp_dQ, vtxDamp_gQ]
  linear_combination 2 * hA d h4 h5 x y hx hy + 2 * hA d h4 h5 y x hy hx + hB d h4 h5 x y hx hy +
    hB d h4 h5 y x hy hx + hG d h4 h5 x y hx hy + hG d h4 h5 y x hy hx -
    hQ d h4 h5 x y hx hy - hQ d h4 h5 y x hy hx

/-! ### Relation 3: the vertex and the coefficient of `p̸` in the self-energy -/

/-- **The crossed block**: `V = -2 W`, in each order of the photons. Numerical only. -/
def RelWardA : Prop := ForPh₂ fun d x y =>
  vtxDamp j2aPq j2aPCert.value d x y = -2 * vtxDamp j2aPq crW d x y

/-- **The rainbow block**: `V = -4 W` in the normalization of `rbW`, in each order of the photons.
Numerical only. -/
def RelWardB : Prop := ForPh₂ fun d x y =>
  vtxDamp j2bPq j2bPCert.value d x y = -4 * vtxDamp j2bPq rbW d x y

/-! ### Relation 4: the hard blocks -/

/-- **The hard block of the letter `B` of f3b** is the bare rainbow function, in the mean.
Numerical only. -/
def RelHardB : Prop := ForPh₂ fun d x y =>
  16 * (massC [(1, 0), (1, 1)] F3b.BG0 d x y + massC [(1, 0), (1, 1)] F3b.BG0 d y x) =
    -(F3j.a2bBare d x y + F3j.a2bBare d y x)

/-- **The hard block of the letter `A` of f3i**, in the mean. Numerical only. -/
def RelHardIA : Prop := ForPh₂ fun d x y =>
  16 * (massC [(1, 0), (1, 1)] F3i.AG0 d x y + massC [(1, 0), (1, 1)] F3i.AG0 d y x) =
    -(F3j.a2bBare d x y + F3j.a2bBare d y x)

/-- **The hard block of the letter `B` of f3i**, in the mean. Numerical only. -/
def RelHardIB : Prop := ForPh₂ fun d x y =>
  16 * (massC [(1, 0), (1, 1)] F3i.BG0 d x y + massC [(1, 0), (1, 1)] F3i.BG0 d y x) =
    -(F3j.a2bBare d x y + F3j.a2bBare d y x)

/-! ### The letters `P` of `y₂` -/

/-- **The letters `P` of `y₂`** in the functions `W` and `M` of the two self-energy blocks, in the
mean. Numerical only in this form. -/
def RelYP : Prop := ForPh₂ fun d x y =>
  2 * d * (lowYP d x y + lowYP d y x) =
    (vtxDamp j2aPq crW d x y + vtxDamp j2bPq rbW d x y +
      d * (vtxDamp j2aPq crM d x y + vtxDamp j2bPq rbM d x y)) +
    (vtxDamp j2aPq crW d y x + vtxDamp j2bPq rbW d y x +
      d * (vtxDamp j2aPq crM d y x + vtxDamp j2bPq rbM d y x))

/-! ### Relation 5: the parts of the two-loop form factor -/

private theorem pos₂ {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (i : Fin 2) : 0 < (![x, y] : _) i := by
  fin_cases i <;> assumption

private theorem norm_ne' {d : ℝ} (h4 : 4 < d) : 8 * ((d : ℂ) - 1) * (d - 2) ≠ 0 := by
  have h1 : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < d - 1).ne'
  have h2 : (d : ℂ) - 2 ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < d - 2).ne'
  exact mul_ne_zero (mul_ne_zero (by norm_num) h1) h2

/-- **The part of `ctV0Two` of f2a** is the crossed two-loop function. -/
theorem relBareA : ForPh₂ fun d x y =>
    ctTwoA 2 (f2aV0pTarget ++ ctF2aV0pRem) d x y = 2 * projP d * cx₂ crossFix d x y := by
  intro d h4 _ x y hx hy
  have h1 := (crossFix_eq (d := d) (by linarith) (pos₂ hx hy)).2
  have h2 := (a2a0_val h4 (pos₂ hx hy)).2
  have h3 := h2.symm.trans h1
  have hn := norm_ne' h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3
  rw [div_eq_iff hn] at h3
  push_cast at h3
  simp only [projP, cx₂, Complex.ofReal_re]
  linear_combination 1 / 4 * h3

/-- **The part of `ctV0Two` of f2b** is the bare rainbow function. -/
theorem relBareB : ForPh₂ fun d x y =>
    ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem) d x y = projP d / 4 * F3j.a2bBare d x y := by
  intro d h4 _ x y hx hy
  have h2 := (a2b0_val h4 (pos₂ hx hy)).2
  have hn := norm_ne' h4
  have h1 : F3j.a2bBare d x y = ∫ z in orth (Fin 2), ThmR.A2b.data.letter (ThmR.A2b.data.tm 0) d
      (Fin.append ![x, y] z) := by
    refine setIntegral_congr_fun measurableSet_orth fun z _ => ?_
    have e : (Fin.append ![x, y] z : Fin 4 → ℝ) = ![x, y, z 0, z 1] := by
      funext i; fin_cases i <;> rfl
    simp only [e, Complex.ofReal_re, SetEF3j.LetC.bareA2, ThmR.Data.letter]
    congr 1
    rw [Fin.prod_univ_four]
    simp [ThmR.A2b.data]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [eq_div_iff hn] at h2
  rw [h1, projP]
  linear_combination -(1 / 4) * h2

/-- The two-loop form factor in the crossed and the bare rainbow function. -/
theorem ctV0Two_bare : ForPh₂ fun d x y =>
    ctV0Two d x y = 2 * projP d * cx₂ crossFix d x y + projP d / 4 * F3j.a2bBare d x y :=
  fun d h4 h5 x y hx hy => by
    change ctV0Two d x y = _
    rw [← relBareA d h4 h5 x y hx hy, ← relBareB d h4 h5 x y hx hy]; rfl

end QED.ChainProof.SetECrossMaj
