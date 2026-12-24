/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3iC
public import QED.ChainProof.SetELetterRel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sharp row of the self-energy block, f2a

In f3b and f3g the letter `A` has two parts with the sharp one-loop function `expSh`: the row with
the damped photon (numerator `A` of the two-loop block) and the damped part of the mass row
(numerator `F`). Together they are `1 / 4` of `shK` times the part `V₀a` of the two-loop form
factor.

* `massVal_row`: a certificate which lifts one line of the first term of `a₂` gives the value of
  `A - (d - 1) F`.
* `row_sharp`: the sum of the two letters.
-/

@[expose] public section

open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.SetECert
open QED.ThreeLoopE.SetEF3i.LetC
open QED.ThreeLoopE.GaussLetter (crossFix)
open QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

/-- The part of the two-loop form factor from f2a. -/
noncomputable def rowV₀a : ℂ → ℝ → ℝ → ℂ := ctTwoA 2 (f2aV0pTarget ++ ctF2aV0pRem)

/-- `2 (d / 2 - 1) ^ 2` in the atoms of the block. -/
def rowNum : CPoly := [([], 2), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], -4),
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], 2)]

/-- `1 - d` in the atoms of the block. -/
def rowFw : CPoly := [([], 1), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], -2)]

/-- **The two-loop factor of the sharp row**, from a certificate. -/
theorem massVal_row {A F N : CPoly} {pr : List (ℕ × CPoly)} {mu : List CPoly} {p : Pack.Par}
    (hN : ∀ v, N.eval v = CPoly.eval [([], 1)] v * A.eval v + rowFw.eval v * F.eval v)
    (hC : LetterCert.packedCheck p (massTwoTab mom) ⟨N, rowNum, [([], 16)], valueP, pr, mu⟩ =
      true) {d a b : ℝ} (hd : 4 < d) (ha : 0 < a) (hb : 0 < b) :
    massVal mom A d a b - (d - 1) * massVal mom F d a b = (d - 2) ^ 2 / 4 * crossFix d a b := by
  have h1 := massVal_comb (q := mom) (P₁ := A) (P₂ := F) (by decide) hN (by decide) (by decide)
    (by linarith : 0 < d) ha hb
  have h2 := massVal_cert (d := d) hC F3i.mom_pos (by linarith) ha hb (fun _ => 1)
    (mem_orth.2 fun _ => one_pos) (by simp [CPoly.eval, Mono.eval])
  have e : mtAtom mom a b (d / 2) 10 (fun _ => 1) = d / 2 := rfl
  have h3 := F3i.massVal_valueP (d := d) (by linarith) ha hb
  simp only [h3, rowNum, CPoly.eval_cons, CPoly.eval_nil, Mono.eval_cons, Mono.eval_nil, zero_add,
    Nat.reduceAdd, e] at h2
  simp only [rowFw, CPoly.eval_cons, CPoly.eval_nil, Mono.eval_cons, Mono.eval_nil] at h1
  push_cast at h1 h2
  linear_combination h2 - h1

/-- `expSh` as a complex power. -/
theorem cx_expSh (d x : ℝ) (hx : 0 < x) :
    cx expSh d x = (x : ℂ) ^ (1 - (d : ℂ) / 2) * (Real.exp (-x) : ℂ) := by
  have e : (1 - (d : ℂ) / 2) = ((1 - d / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, ← Complex.ofReal_cpow hx.le]
  simp [cx, expSh, OneBlock.shFix]

/-- **The sharp row of f3b and f3g**: the two letters with `expSh` are `1 / 4` of `shK` times the
part `V₀a` of the form factor, at all positive photon parameters. -/
theorem row_sharp {A F : CPoly} (h : ∀ d a b : ℝ, 4 < d → 0 < a → 0 < b →
      massVal mom A d a b - (d - 1) * massVal mom F d a b = (d - 2) ^ 2 / 4 * crossFix d a b)
    {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    lsum [.two (fun d => 256 * (d - 1) / d) (cx expSh) (massC mom A),
      .two (fun d => -256 * (d - 1) ^ 2 / d) (cx expSh) (massC mom F)] d a =
      lsum [.two (fun _ => 1 / 4) shK rowV₀a] d a := by
  have h1 := congrArg (fun x : ℝ => (x : ℂ)) (h d (a 1) (a 2) h4 (ha 1) (ha 2))
  have h2 := relBareA d h4 h5 (a 1) (a 2) (ha 1) (ha 2)
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < d).ne'
  push_cast at h1
  simp only [lsum, LVal.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rowV₀a, h2,
    shK, cx_expSh d (a 0) (ha 0), massC, Complex.ofReal_re, projP, cx₂]
  have e : (massVal mom A d (a 1) (a 2) : ℂ) = (d - 1) * massVal mom F d (a 1) (a 2) +
      (d - 2) ^ 2 / 4 * crossFix d (a 1) (a 2) := by linear_combination h1
  rw [e]
  field_simp
  ring

end QED.ChainProof.SetECrossMaj
