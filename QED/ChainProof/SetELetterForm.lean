/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossLetters
public import QED.ThreeLoopE.SetEOneLetter
public meta import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.Ring

/-!
# From values at positive photon parameters to `LetterEq`

* `cx f`: a real function of `d` and one photon parameter as a factor of `LVal`.
* `expSh`: the value `b ^ (1 - d / 2) * exp (-b)` of a sharp block with its damping.
* `letterEq_of`: the value of a letter for all `d` in `(4, 5)` and all positive photon parameters
  gives `LetterEq`.
* `dataLetter w D j`: the term `j` of the data `D` with the weight `w d`.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ChainProof.SetECrossDom
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ChainProof.SetECrossMaj

/-- A real function of `d` and of one photon parameter, as a factor of `LVal`. -/
noncomputable def cx (f : ℝ → ℝ → ℝ) (d : ℂ) (b : ℝ) : ℂ := (f d.re b : ℂ)

/-- The value of a sharp block with its damping, up to a function of `d`. -/
noncomputable def expSh (d b : ℝ) : ℝ := OneBlock.shFix d b * Real.exp (-b)

/-- The term `j` of the data `D`, with the weight `w d`. -/
noncomputable def dataLetter (w : ℂ → ℂ) (D : ThmR.Data) (j : ℕ) {n : ℕ} (d : ℂ)
    (α : Fin n → ℝ) : ℂ :=
  w d * D.letter (D.terms.getD j ⟨0, [], []⟩) d α

theorem phAll_of {p : ℕ} {P : ℂ → (Fin p → ℝ) → Prop}
    (h : ∀ d : ℝ, 4 < d → d < 5 → ∀ a, (∀ i, 0 < a i) → P d a) : PhAll P :=
  ⟨1, one_pos, (ae_restrict_mem measurableSet_orth).mono fun a ha d _ h4 h5 =>
    h d h4 (by linarith) a (mem_orth.1 ha)⟩

/-- **`LetterEq` from the value at positive photon parameters.** -/
theorem letterEq_of {q : ℕ} {T : ℂ → (Fin (3 + q) → ℝ) → ℂ} {L : List LVal}
    (h : ∀ d : ℝ, 4 < d → d < 5 → ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      IntegrableOn (fun y => T d (Fin.append a y)) (orth (Fin q)) ∧ eInt (T d) a = lsum L d a) :
    LetterEq T L := by
  refine ⟨phAll_of fun d h4 h5 a ha => (h d h4 h5 a ha).1, phAll_of fun d h4 h5 a ha => ?_⟩
  simp only [photonSym]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => (h d h4 h5 _ fun i => ?_).2)
  exact ha _

/-- **A letter of the data with one-loop blocks**: the kernel check and the algebra of the values
give `LetterEq`. -/
theorem letterEq_one {w : ℂ → ℂ} (v : ℝ → ℝ) (hw : ∀ d : ℝ, w d = v d)
   
    {D : ThmR.Data} {j q : ℕ} {Bs : List OneLetter.Blk} {ex : List (List ℕ)}
    {reps : List (ℕ × Engine.CPoly)} {num : List (List Engine.CPoly)} {ks : List ℕ} {L : List LVal}
    (h : OneLetter.check D (D.terms.getD j ⟨0, [], []⟩) 3 q Bs ex reps num ks = true)
    (hL : ∀ d : ℝ, 4 < d → d < 5 → ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      ((v d * (Real.exp (-(ks.map (OneLetter.ph a)).sum) * (num.map fun Ns =>
        (List.zipWith (fun B P => OneLetter.oneVal B.m B.ls.length d (OneLetter.ph a B.k) P)
          Bs Ns).prod).sum) : ℝ) : ℂ) = lsum L d a) :
    LetterEq (q := q) (dataLetter w D j) L :=
  letterEq_of fun d h4 h5 a ha => by
    obtain ⟨i, e⟩ := OneLetter.letter_one h h4 ha
    refine ⟨i.const_mul (w d), ?_⟩
    rw [← hL d h4 h5 a ha, eInt]
    simp only [dataLetter, hw]
    rw [integral_const_mul, e, ← Complex.ofReal_mul]

/-- Closes identities between values of polynomials with coefficients in `d / 2` and rational
functions of `d` (for the generated files). -/
macro "letter_val" : tactic => `(tactic|
  (simp [QED.ThreeLoopE.Engine.CPoly.eval, QED.ThreeLoopE.Engine.Mono.eval,
      QED.ThreeLoopE.OneBlock.cst, QED.ThreeLoopE.OneBlock.massVals, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]
   try field_simp
   try first | ring1 | (left; ring1)))

/-- Closes the comparison of a real value with `lsum`. -/
macro "letter_sum" : tactic => `(tactic|
  (simp [QED.ChainProof.SetECrossMaj.lsum, QED.ChainProof.SetECrossMaj.LVal.val,
      QED.ChainProof.SetECrossMaj.cx]
   try ring1))

end QED.ChainProof.SetECrossMaj
