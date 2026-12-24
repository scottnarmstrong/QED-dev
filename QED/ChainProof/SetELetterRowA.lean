/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossLetters

/-!
# The rows of the self-energy block in the sum of the letters

In f3b, f3g, f3j and f3h the block `A` is a self-energy on a line of a two-loop graph. Its letters
and the soft letters `D` of the same graphs are a function of one photon times a function of two:

* the sharp row: `K` times the two-loop form factor (`V₀a` from f2a, `V₀b` from f2b);
* the on-shell row: `-s` times the graph with one mass insertion (`mb`, `mg`, `mj`, `mh`);
* the soft row: `F` times the soft term of the same graph (`eb`, `eg`, `ej`, `eh`).

`RowRel` states the two relations between these functions for different families. `rowA_sum` proves
from them that the weighted sum of the rows contains only named functions: `K V₀`, `s V₁` and
`F J₂ᴰ`. So `-s V₁` of `ctDens` cancels, and the soft row cancels against `-P F j₂`.

`RowRel` is a hypothesis; it is not proved here.
-/

@[expose] public section

open QED.DimReg.DilVal QED.ThreeLoopE
open QED.DimReg.TwoLoopSESector (Irr)
open QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

/-- The two-photon functions of the rows, one of each kind for each family. -/
structure RowVals where
  /-- The form factor, part of f2a. -/
  V₀a : ℂ → ℝ → ℝ → ℂ
  /-- The form factor, part of f2b. -/
  V₀b : ℂ → ℝ → ℝ → ℂ
  /-- The mass insertion of f3b. -/
  mb : ℂ → ℝ → ℝ → ℂ
  /-- The mass insertion of f3g. -/
  mg : ℂ → ℝ → ℝ → ℂ
  /-- The mass insertion of f3j. -/
  mj : ℂ → ℝ → ℝ → ℂ
  /-- The mass insertion of f3h, both photons of the two blocks together. -/
  mh : ℂ → ℝ → ℝ → ℂ
  /-- The soft row of f3b. -/
  eb : ℂ → ℝ → ℝ → ℂ
  /-- The soft row of f3g. -/
  eg : ℂ → ℝ → ℝ → ℂ
  /-- The soft row of f3j. -/
  ej : ℂ → ℝ → ℝ → ℂ
  /-- The soft row of f3h, both photons of the two blocks together. -/
  eh : ℂ → ℝ → ℝ → ℂ

/-- The sharp one-loop function `16 (d - 2) / d · x ^ (1 - d / 2) · exp (-x)`: the term `A` of the
data of `j₁`. -/
noncomputable def shK (d : ℂ) (x : ℝ) : ℂ :=
  16 * (d - 2) / d * (x : ℂ) ^ (1 - d / 2) * (Real.exp (-x) : ℂ)

/-- The rows of f3b. -/
noncomputable def RowVals.rowB (R : RowVals) (F : ℂ → ℝ → ℂ) : List LVal :=
  [.two (fun _ => 1 / 4) shK R.V₀a, .two (fun _ => -1) ctS₁ R.mb, .two (fun _ => 1) F R.eb]

/-- The rows of f3g. -/
noncomputable def RowVals.rowG (R : RowVals) (F : ℂ → ℝ → ℂ) : List LVal :=
  [.two (fun _ => 1 / 4) shK R.V₀a, .two (fun _ => -1) ctS₁ R.mg, .two (fun _ => 1) F R.eg]

/-- The rows of f3j. -/
noncomputable def RowVals.rowJ (R : RowVals) (F : ℂ → ℝ → ℂ) : List LVal :=
  [.two (fun _ => 1 / 2) shK R.V₀b, .two (fun _ => -1) ctS₁ R.mj, .two (fun _ => 1) F R.ej]

/-- The rows of f3h, both blocks. -/
noncomputable def RowVals.rowH (R : RowVals) (F : ℂ → ℝ → ℂ) : List LVal :=
  [.two (fun _ => 3 / 2) shK R.V₀b, .two (fun _ => -1) ctS₁ R.mh, .two (fun _ => 1) F R.eh]

/-- **The relations between the families**, at one `d` and all positive photon parameters, after
the mean over the names of the two photons. The weights are those of `LetterVals.fam`. `jD` is the
soft term `D` in `j₂` (data `16 j₂`), f2a and f2b together. -/
structure RowRel (R : RowVals) (jD : ℂ → ℝ → ℝ → ℂ) (d : ℂ) : Prop where
  /-- The two parts are the form factor. -/
  form : ∀ x y : ℝ, 0 < x → 0 < y → R.V₀a d x y + R.V₀b d x y + (R.V₀a d y x + R.V₀b d y x) =
    ctV0Two d x y + ctV0Two d y x
  /-- The mass insertions on all lines are the form factor with one mass insertion. -/
  mass : ∀ x y : ℝ, 0 < x → 0 < y →
    (R.mb d x y + 1 / 2 * R.mg d x y + 1 / 4 * R.mj d x y + 1 / 6 * R.mh d x y) +
      (R.mb d y x + 1 / 2 * R.mg d y x + 1 / 4 * R.mj d y x + 1 / 6 * R.mh d y x) =
    ctV1Two d x y + ctV1Two d y x
  /-- The soft rows are the soft term of `j₂`. -/
  soft : ∀ x y : ℝ, 0 < x → 0 < y →
    (R.eb d x y + 1 / 2 * R.eg d x y + 1 / 4 * R.ej d x y + 1 / 6 * R.eh d x y) +
      (R.eb d y x + 1 / 2 * R.eg d y x + 1 / 4 * R.ej d y x + 1 / 6 * R.eh d y x) =
    projP d * (jD d x y + jD d y x)

/-- The mean over the names sees only the symmetric part in the photons `1`, `2`. -/
theorem photonSym_swap (g : (Fin 3 → ℝ) → ℂ) (a : Fin 3 → ℝ) :
    photonSym (fun x => g (x ∘ Equiv.swap 1 2)) a = photonSym g a := by
  unfold photonSym
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap (1 : Fin 3) 2)) fun s : Equiv.Perm (Fin 3) =>
    g (a ∘ s)

/-- Two functions with the same symmetric part in the photons `1`, `2` have the same mean. -/
theorem photonSym_congr₂ {g h : (Fin 3 → ℝ) → ℂ} {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3))
    (e : ∀ x ∈ orth (Fin 3), g x + g (x ∘ Equiv.swap 1 2) = h x + h (x ∘ Equiv.swap 1 2)) :
    photonSym g a = photonSym h a := by
  have k : photonSym (fun x => g x + g (x ∘ Equiv.swap 1 2)) a =
      photonSym (fun x => h x + h (x ∘ Equiv.swap 1 2)) a := by
    unfold photonSym
    congr 1
    exact Finset.sum_congr rfl fun s _ => e _ (mem_orth.2 fun i => mem_orth.1 ha (s i))
  have t (f : (Fin 3 → ℝ) → ℂ) : photonSym (fun x => f x + f (x ∘ Equiv.swap 1 2)) a =
      2 * photonSym f a := by
    have := photonSym_swap f a
    unfold photonSym at this ⊢
    rw [Finset.sum_add_distrib, mul_add, this]
    ring
  rw [t, t] at k
  exact mul_left_cancel₀ two_ne_zero k

/-- **The rows of `A` and `D` in the weighted sum of the letters.** -/
theorem rowA_sum {R : RowVals} {jD : ℂ → ℝ → ℝ → ℂ} {d : ℂ} (H : RowRel R jD d) (F : ℂ → ℝ → ℂ)
    {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) :
    photonSym (fun x => lsum (R.rowB F) d x + 1 / 2 * lsum (R.rowG F) d x +
      1 / 6 * lsum (R.rowH F) d x + 1 / 4 * lsum (R.rowJ F) d x) a =
    photonSym (fun x => 3 / 8 * (shK d (x 0) * ctV0Two d (x 1) (x 2)) -
      ctS₁ d (x 0) * ctV1Two d (x 1) (x 2) + projP d * (F d (x 0) * jD d (x 1) (x 2))) a := by
  refine photonSym_congr₂ ha fun x hx => ?_
  have h1 := mem_orth.1 hx 1
  have h2 := mem_orth.1 hx 2
  have e0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have e1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have e2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  simp only [RowVals.rowB, RowVals.rowG, RowVals.rowH, RowVals.rowJ, lsum, LVal.val, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply, e0, e1, e2]
  linear_combination 3 / 8 * shK d (x 0) * H.form _ _ h1 h2 -
    ctS₁ d (x 0) * H.mass _ _ h1 h2 + F d (x 0) * H.soft _ _ h1 h2

end QED.ChainProof.SetECrossMaj
