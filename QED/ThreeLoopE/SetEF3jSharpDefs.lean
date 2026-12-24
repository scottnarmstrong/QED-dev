/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDom
public import QED.ThreeLoopE.SetEF3jSharpTable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The f3j density with sharp damping

`jSharp` is the density of f3j with the twelve forests of `jSub` and the damping of ruling D-70.

* The subtraction of a block is its leading coefficient, with the exact power of the block, times
  the exponential of minus the photon parameters of the block: `exp (-(α₁ + α₂))` for `P`,
  `exp (-α₂)` for `A`.
* `P` is taken first, then `A`. The self-energy block `A` keeps the on-shell mass: its mass part is
  `Δ (u f + ρ)` with the on-shell exponential of the lines `2, 5`, where `f = 2 + (d² - 4) x / 2`,
  `ρ = x (2 - x) (2 + (d - 2) x)` and `Δ` is the reduced graph with the mass insertion (`jsDel`).
  The rest of the leading part, `u (n₁ - Δ f)` with `n₁` the coefficient of `u`, has `exp (-α₂)`.
  `SetEF3jSharpIns` ties `Δ` to the numerator of f3j.
* The soft terms `C`, `D` are undamped. `C` acts on the term of `D` as it stands.

Every other factor is that of `jTerm`. The definition is explained in `plans/f3jsharp/DEF.md`.
The density is measurable in the parameters and continuous in the dimension at four.
-/

public section

open MeasureTheory

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert

/-! ### Numerators -/

/-- The critical part along `P` of a numerator of the reduced graph: degree two in `v`. The
contracted block has taken one power of `u`. -/
@[expose] def jsP (l : LinComb) : LinComb :=
  l.filter fun t => match t.1 with
    | _ :: j :: _ => intIsZero (Int.add j (-2))
    | _ => false

/-- The mass insertion that belongs to the forest `S`: `Δ`, then `C`, then `P`, as in `jNumer`. The
insertion of the soft term `D` is zero. With `C` it is multiplied by four, as `jpC4`. -/
@[expose] def jsIns (S : JForest) : LinComb :=
  let n₀ := bif S.hasD then [] else jsDel
  let n₁ := bif S.hasC then jpC4 n₀ else n₀
  bif S.hasP then jsP n₁ else n₁

/-- `2 f u = u (4 + (d² - 4) x)`. -/
@[expose] def jsF : LinComb :=
  [([1, 0, 0, 0, 0, 0], [4]), ([1, 0, 0, 1, 0, 0], [-4, 0, 1])]

/-- The numerator on which `A` acts: that of the forest `S` without `A`. -/
@[expose] def jsBase (S : JForest) : LinComb :=
  let n₀ := bif S.hasD then jpD else jpN
  let n₁ := bif S.hasC then jpC4 n₀ else n₀
  bif S.hasP then jpP n₁ else n₁

/-- Twice the on-shell part `Δ (u f + ρ)` of the subtraction of `A`. -/
@[expose] def jsOs (S : JForest) : LinComb :=
  jpMul (LinComb.add (LinComb.smul [2] jpRho) jsF) (jsIns S)

/-- Twice the part `u (n₁ - Δ f)` of the subtraction of `A`. -/
@[expose] def jsPh (S : JForest) : LinComb :=
  LinComb.add (LinComb.smul [2] (jpU (jsBase S))) (LinComb.smul [-1] (jpMul jsF (jsIns S)))

/-! ### Terms -/

/-- The exponent of a term. The block `{2, 5}` contributes `α₅² / V` if `a` is true and its photon
parameter `α₂` otherwise; the block `{1, 4}` contributes `B² / W` if `b` is true and `α₁` otherwise;
the outer block always contributes `C² / T`. -/
@[expose] noncomputable def jsE (a b : Bool) (s t : ℝ) (α : Fin 6 → ℝ) : ℝ :=
  (bif a then α 5 ^ 2 / jV α else α 2) + (bif b then jdB s α ^ 2 / jdW s α else α 1) +
    jdC s t α ^ 2 / jdT s t α

/-- The numerator of the term of `S` with its exponentials, before the factor
`-(d - 1) (d - 2)`. -/
@[expose] noncomputable def jsNum (S : JForest) (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  let s := jParS S
  let t := jParT S
  (bif S.hasC then 1 / 4 else 1) * bif S.hasA then
      1 / 2 * ((Real.exp (-jsE true (!S.hasP) s t α) : ℂ) * jpEv d s t α (jsOs S) +
        (Real.exp (-jsE false (!S.hasP) s t α) : ℂ) * jpEv d s t α (jsPh S))
    else (Real.exp (-jsE (!S.hasP) (!S.hasP) s t α) : ℂ) * jpEv d s t α (jsBase S)

/-- **The term of the forest `S` with sharp damping**, without its sign. The power is that of
`jTerm`. The common factor `-(d - 1) (d - 2)` of the numerators `jpN`, `jpD` and `jsDel` stands
here and nowhere else. -/
@[expose] noncomputable def jsTerm (S : JForest) (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  (∏ i, (α i : ℂ) ^ (jNu i - 1)) * (jForU S α : ℂ) ^ (-d / 2) *
    (-(d - 1) * (d - 2) * jsNum S d α)

/-- **The subtracted density of f3j with sharp damping**: the signed sum of the twelve terms. -/
@[expose] noncomputable def jSharp (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  (JForest.all.map fun S => (-1) ^ S.card * jsTerm S d α).sum

variable {α : Fin 6 → ℝ}

/-- With both blocks on shell the exponent is that of the pilot terms. -/
theorem jsE_true (s t : ℝ) (α : Fin 6 → ℝ) : jsE true true s t α = jdPhi s t α := rfl

/-- **The terms without an ultraviolet subtraction are those of `jSub`**: `1`, `C`, `D`, `C D`. -/
theorem jsTerm_soft {S : JForest} (hA : S.hasA = false) (hP : S.hasP = false) (d : ℂ)
    (α : Fin 6 → ℝ) : jsTerm S d α = jTerm S d α := by
  have hn : jsBase S = jNumer S := by simp only [jsBase, jNumer, hA, hP, Bool.cond_false]
  simp only [jsTerm, jTerm, jsNum, jScale, jForE, hA, hP, hn, Bool.cond_false, Bool.not_false,
    jsE_true]
  ring

/-- The term of the empty forest is the unsubtracted integrand. -/
theorem jsTerm_one (d : ℂ) (h : ∀ i, 0 < α i) : jsTerm .one d α = jBare d α :=
  (jsTerm_soft rfl rfl d α).trans (jTerm_one d h)

/-! ### Measurability -/

private theorem measurable_blocks (s t : ℝ) : Measurable jV ∧ Measurable (jdB s) ∧
    Measurable (jdW s) ∧ Measurable (jdC s t) ∧ Measurable (jdT s t) := by
  have mV : Measurable jV := by unfold jV; fun_prop
  have mD : Measurable jdDel := by unfold jdDel; fun_prop
  have mB : Measurable (jdB s) := by unfold jdB; fun_prop
  have mW : Measurable (jdW s) := by unfold jdW; fun_prop
  have mC : Measurable (jdC s t) := by unfold jdC; fun_prop
  have mT : Measurable (jdT s t) := by unfold jdT; fun_prop
  exact ⟨mV, mB, mW, mC, mT⟩

theorem measurable_jsEv (d : ℂ) (s t : ℝ) (l : LinComb) :
    Measurable fun α => jpEv d s t α l := by
  obtain ⟨mV, mB, mW, mC, mT⟩ := measurable_blocks s t
  have mJ (l : List ℤ) : Measurable fun α => jpJ s t α l := by
    unfold jpJ
    split
    · unfold jdMon; fun_prop
    · exact measurable_const
  unfold jpEv
  induction l with
  | nil => simp only [LinComb.eval_nil]; exact measurable_const
  | cons x l ih =>
    simp only [LinComb.eval_cons]
    exact ((mJ x.1).const_mul _).add ih

theorem measurable_jsE (a b : Bool) (s t : ℝ) : Measurable (jsE a b s t) := by
  obtain ⟨mV, mB, mW, mC, mT⟩ := measurable_blocks s t
  unfold jsE
  cases a <;> cases b <;> simp only [Bool.cond_false, Bool.cond_true] <;> fun_prop

theorem measurable_jsNum (S : JForest) (d : ℂ) : Measurable (jsNum S d) := by
  have mX (a b : Bool) (s t : ℝ) : Measurable fun α => (Real.exp (-jsE a b s t α) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_jsE a b s t).neg)
  unfold jsNum
  refine Measurable.const_mul ?_ _
  cases S.hasA
  · exact (mX _ _ _ _).mul (measurable_jsEv d _ _ _)
  · exact (((mX _ _ _ _).mul (measurable_jsEv d _ _ _)).add
      ((mX _ _ _ _).mul (measurable_jsEv d _ _ _))).const_mul _

theorem measurable_jsTerm (S : JForest) (d : ℂ) : Measurable (jsTerm S d) := by
  obtain ⟨mV, mB, mW, mC, mT⟩ := measurable_blocks (jParS S) (jParT S)
  have mU : Measurable (jForU S) := (mV.mul mW).mul mT
  have mp : Measurable fun α : Fin 6 → ℝ => ∏ i, (α i : ℂ) ^ (jNu i - 1) :=
    Finset.measurable_prod _ fun i _ =>
      (Complex.measurable_ofReal.comp (measurable_pi_apply i)).pow_const _
  exact (mp.mul ((Complex.measurable_ofReal.comp mU).pow_const _)).mul
    ((measurable_jsNum S d).const_mul _)

/-- **The sharp density is measurable in the parameters**, for every `d`. -/
theorem measurable_jSharp (d : ℂ) : Measurable (jSharp d) := by
  unfold jSharp
  induction JForest.all with
  | nil => simp only [List.map_nil, List.sum_nil]; exact measurable_const
  | cons S L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((measurable_jsTerm S d).const_mul _).add ih

/-! ### Continuity in the dimension -/

theorem continuous_jsEv (s t : ℝ) (α : Fin 6 → ℝ) (l : LinComb) :
    Continuous fun d => jpEv d s t α l := by
  unfold jpEv
  induction l with
  | nil => simp only [LinComb.eval_nil]; exact continuous_const
  | cons x l ih =>
    simp only [LinComb.eval_cons]
    exact ((continuous_polyEval x.2).mul continuous_const).add ih

theorem continuous_jsNum (S : JForest) (α : Fin 6 → ℝ) : Continuous fun d => jsNum S d α := by
  unfold jsNum
  refine continuous_const.mul ?_
  cases S.hasA
  · exact continuous_const.mul (continuous_jsEv _ _ α _)
  · exact continuous_const.mul ((continuous_const.mul (continuous_jsEv _ _ α _)).add
      (continuous_const.mul (continuous_jsEv _ _ α _)))

theorem jForU_pos (S : JForest) (h : ∀ i, 0 < α i) : 0 < jForU S α := by
  have hs : 0 ≤ jParS S := by unfold jParS; cases _ || _ <;> simp
  have ht : 0 ≤ jParT S := by unfold jParT; cases _ || _ <;> simp
  exact mul_pos (mul_pos (jdV_pos h) (jdW_pos h hs)) (jdT_pos h hs ht)

/-- **The sharp density is continuous in the dimension**, at every point of the orthant. There is no
exceptional dimension, since the mass insertion has no denominator. -/
theorem continuous_jSharp (h : ∀ i, 0 < α i) : Continuous fun d => jSharp d α := by
  have hT (S : JForest) : Continuous fun d => jsTerm S d α := by
    have hU : ((jForU S α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (jForU_pos S h).ne'
    have h1 : Continuous fun d : ℂ => ((jForU S α : ℝ) : ℂ) ^ (-d / 2) :=
      (by fun_prop : Continuous fun d : ℂ => -d / 2).const_cpow (Or.inl hU)
    have h2 := continuous_jsNum S α
    unfold jsTerm; fun_prop
  unfold jSharp
  induction JForest.all with
  | nil => simp only [List.map_nil, List.sum_nil]; exact continuous_const
  | cons S L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuous_const.mul (hT S)).add ih

end QED.ThreeLoopE.SetEF3j
