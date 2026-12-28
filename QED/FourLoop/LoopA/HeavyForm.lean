/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Families
public import QED.FourLoop.LoopC.Mirror
public import QED.FourLoop.LoopC.Link
import QED.FourLoop.LoopC.Numerator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Group IV(a): the products with one massive photon

The eight products of two traces are those of group IV(c) without inner photon, multiplied by a
tadpole with the power `3`. In the family `0` the outer photon `k₁` has the squared mass `T`, in
the family `1` the middle photon.

* `formA F T`: the fourteen variables of the family `F`, and `valuesA` their values;
* `varC F T`: the variables of the products without mass, as polynomials in these variables;
* `topU i`: the eight products; `lineP i`: the powers of their lines;
* `numA F T d i`: the numerator in the variables of the family;
* `frac_heavy`: **the product with a massive photon** is the massless product times
  `s / (s + T)`, where `s` is the square of the momentum of this photon.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace MvPolynomial
open QED.FourLoop.LoopC

namespace QED.FourLoop.LoopA

/-! ### The variables -/

/-- The family `F`, with the numbers of lines and numerators as literals. -/
def famA (F : Fin 2) : Sec := ⟨11, 3, (![sec0, sec1] F).vars⟩

theorem sec_famA (F : Fin 2) : prob.sec F = famA F := by fin_cases F <;> rfl

/-- The fourteen variables of the family `F`, with the squared mass `T` of one photon. -/
noncomputable def formA (F : Fin 2) (T : ℝ) : GaussForm 4 14 := (famA F).form 4 T

/-- The values of the variables at the scalar products `G`. -/
noncomputable def valuesA (F : Fin 2) (T : ℝ) (G : Fin 5 → Fin 5 → ℂ) : Fin 14 → ℂ :=
  ![G 0 0 + (![(T : ℂ), 0] : Fin 2 → ℂ) F,
    G 0 0 - 2 * G 0 1 + G 1 1 + (![0, (T : ℂ)] : Fin 2 → ℂ) F, G 1 1,
    G 0 0 + 2 * G 0 4 + G 4 4 + 1, G 1 1 + 2 * G 1 4 + G 4 4 + 1, G 2 2 + 1,
    G 0 0 + 2 * G 0 2 + G 2 2 + 1, G 1 1 + 2 * G 1 2 + G 2 2 + 1, G 3 3 + 1,
    G 0 0 + 2 * G 0 3 + G 3 3, G 1 1 + 2 * G 1 3 + G 3 3, G 2 4, G 2 3, G 3 4]

theorem lineAt_formA (F : Fin 2) (T : ℝ) {G : Fin 5 → Fin 5 → ℂ} (hG : ∀ a b, G a b = G b a) :
    (formA F T).lineAt G = valuesA F T G := by
  have s0 := hG 1 0
  have s1 := hG 2 0
  have s2 := hG 3 0
  have s3 := hG 4 0
  have s4 := hG 2 1
  have s5 := hG 3 1
  have s6 := hG 4 1
  have s7 := hG 3 2
  have s8 := hG 4 2
  have s9 := hG 4 3
  funext h
  change ∑ a : Fin 5, ∑ b : Fin 5, ((((famA F).var h).mat a b : ℝ) / 2 : ℝ) * G a b +
    ((((famA F).var h).a + ((famA F).var h).b * T : ℝ) : ℂ) = _
  fin_cases F <;> fin_cases h <;>
    simp [valuesA, famA, sec0, sec1, Sec.var, Var.mat, Fin.sum_univ_five, s0, s1, s2, s3, s4, s5,
      s6, s7, s8, s9] <;> ring

/-- The variables of the family `6` of group IV(c), as polynomials in those of the family `F`. The
first two are the squares of the photon momenta without mass. -/
noncomputable def varC (F : Fin 2) (T : ℝ) : Fin 14 → MvPolynomial (Fin 14) ℝ :=
  let y0 := X 0 - C ((![T, 0] : Fin 2 → ℝ) F)
  let y1 := X 1 - C ((![0, T] : Fin 2 → ℝ) F)
  ![y0, y1, X 2, X 8 - 1, X 8 - 1 + 2 * X 13, X 9 + (X 3 - y0) + 2 * X 13, X 3, X 4, X 5, X 6, X 7,
    X 11, C (1 / 2) * (X 10 - X 2 - X 8 + 1), X 12]

/-- The scalar products with `l` and `r` exchanged. -/
def turn (G : Fin 5 → Fin 5 → ℂ) (a b : Fin 5) : ℂ := G (swapR a) (swapR b)

theorem aeval_varC (F : Fin 2) (T : ℝ) {G : Fin 5 → Fin 5 → ℂ} (hG : ∀ a b, G a b = G b a)
    (h4 : G 4 4 = -1) (h : Fin 14) :
    (varC F T h).aeval ((formA F T).lineAt G) = values6 1 (turn G) h := by
  have s7 := hG 3 2
  rw [lineAt_formA F T hG]
  fin_cases F <;> fin_cases h <;>
    simp [varC, valuesA, values6, turn, swapR, h4, s7] <;> ring

/-! ### The products -/

/-- One of the eight products, with the tadpole. -/
def topU (i : Fin 8) : List (Factor Mom) × Term := entry lU (treeTerm [12, 12, 12]) i

/-- The same product in the family `6` of group IV(c). -/
def topF (i : Fin 8) : List (Factor Mom) × Term := entry lF (treeTerm [6]) i

theorem isTerm_topU (i : Fin 8) : IsTerm (topU i) := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  change topU i ∈ full lU [treeTerm [12, 12, 12]]
  rw [full_eq]
  exact List.mem_ofFn.2 ⟨i, rfl⟩

/-- The powers of the three lines of the closed loop. -/
def loopP : Fin 8 → Fin 3 → ℕ :=
  ![![1, 3, 1], ![1, 3, 1], ![1, 1, 3], ![1, 1, 3], ![1, 2, 2], ![1, 2, 2], ![3, 1, 1], ![3, 1, 1]]

/-- **The powers of the lines** of the product `i` in the two families. -/
def lineP (i : Fin 8) : Fin 14 → ℕ :=
  ![1, 1, 1, 1, 1, loopP i 0, loopP i 1, loopP i 2, 3, 0, 0, 0, 0, 0]

theorem powers_topU : ∀ (i : Fin 8) (h : Fin 15), powers (topU i) h =
    (![1, 1, 1, 0, 1, 1, 0, 0, 0, loopP i 0, loopP i 1, loopP i 2, 3, 0, 0] : Fin 15 → ℕ) h := by
  decide

theorem topU_eq : ∀ i : Fin 8, (topF i).1.map (Factor.on (reorder swapR)) = (topU i).1 ∧
    (topF i).2.coef = (topU i).2.coef ∧
      (topF i).2.word.map (Factor.on (reorder swapR)) = (topU i).2.word := by decide +kernel

theorem dotOf_turn (G : Fin 5 → Fin 5 → ℂ) (v w : Mom) :
    dotOf (turn G) v w = dotOf G (reorder swapR v) (reorder swapR w) := by
  simp only [dotOf, turn, reorder, Fin.sum_univ_five, swapR, Matrix.cons_val]
  ring

/-- **The numerator** of the product `i` in the variables of the family `F`. -/
noncomputable def numA (F : Fin 2) (T d : ℝ) (i : Fin 8) : MvPolynomial (Fin 14) ℝ :=
  aeval (varC F T) (numer (C d) (C 1) (gramF 1 1 X) (topF i))

theorem aeval_numA (F : Fin 2) (T d : ℝ) (i : Fin 8) {G : Fin 5 → Fin 5 → ℂ}
    (hG : ∀ a b, G a b = G b a) (h4 : G 4 4 = -1) :
    (numA F T d i).aeval ((formA F T).lineAt G) = numer (d : ℂ) ((1 : ℝ) : ℂ) G (topU i) := by
  have h0 (p : MvPolynomial (Fin 14) ℝ) : (aeval (varC F T) p).aeval ((formA F T).lineAt G) =
      p.aeval (values6 1 (turn G)) := by
    rw [comp_aeval_apply]
    refine congrArg (fun x => aeval x p) (funext fun h => ?_)
    exact aeval_varC F T hG h4 h
  have h2 := map_numer (aeval (values6 1 (turn G)) : MvPolynomial (Fin 14) ℝ →ₐ[ℝ] ℂ).toRingHom
    (C d) (C 1) (gramF 1 1 X) (topF i)
  rw [numA, h0]
  refine h2.trans ?_
  have h3 (r : ℝ) :
      (aeval (values6 1 (turn G)) : MvPolynomial (Fin 14) ℝ →ₐ[ℝ] ℂ) (C r) = r := by simp
  have h5 : (fun a b => (aeval (values6 1 (turn G)) : MvPolynomial (Fin 14) ℝ →ₐ[ℝ] ℂ)
      (gramF 1 1 X a b)) = turn G := by
    funext a b
    rw [map_gramF]
    simp only [aeval_X]
    exact congrFun (congrFun (gramF_values6 1 (G := turn G) (fun a b => hG _ _) h4) a) b
  change numer ((aeval _ : MvPolynomial (Fin 14) ℝ →ₐ[ℝ] ℂ) (C d))
    ((aeval _ : MvPolynomial (Fin 14) ℝ →ₐ[ℝ] ℂ) (C 1)) (fun a b => (aeval _ :
      MvPolynomial (Fin 14) ℝ →ₐ[ℝ] ℂ) (gramF 1 1 X a b)) (topF i) = _
  rw [h3, h3, h5]
  obtain ⟨e1, e2, e3⟩ := topU_eq i
  rw [numer, numer, ← e1, ← e2, ← e3, ← twoWord_on _ (reorder swapR) (dotOf_turn G)]

/-- The line of the massive photon among the lines of the products. -/
def heavyLine (F : Fin 2) : Fin 15 := ![0, 1] F

/-- **The factor of the massive photon**: `s / (s + T)`. -/
noncomputable def heavyFac (F : Fin 2) (T : ℝ) (G : Fin 5 → Fin 5 → ℂ) : ℂ :=
  (formU 1).lineAt G (heavyLine F) / ((formU 1).lineAt G (heavyLine F) + T)

/-- The product of the lines with a massive photon. -/
theorem prod_heavy (F : Fin 2) (T : ℝ) (i : Fin 8) {G : Fin 5 → Fin 5 → ℂ}
    (hG : ∀ a b, G a b = G b a) :
    (formU 1).lineAt G (heavyLine F) * ∏ h, (formA F T).lineAt G h ^ lineP i h =
      ((formU 1).lineAt G (heavyLine F) + T) *
        ∏ h, (formU 1).lineAt G h ^ powers (topU i) h := by
  simp only [powers_topU, lineAt_formA F T hG, lineAt_eq 1 hG, heavyLine]
  fin_cases F <;>
    simp [Fin.prod_univ_succ, valuesA, valuesU, lineP] <;> ring

/-- **The product with a massive photon.** -/
theorem frac_heavy (F : Fin 2) (T d : ℝ) (i : Fin 8) {G : Fin 5 → Fin 5 → ℂ}
    (hG : ∀ a b, G a b = G b a) (h4 : G 4 4 = -1) (h0 : (formU 1).lineAt G (heavyLine F) ≠ 0) :
    (numA F T d i).aeval ((formA F T).lineAt G) / ∏ h, (formA F T).lineAt G h ^ lineP i h =
      heavyFac F T G * frac d 1 G (topU i) := by
  have h := prod_heavy F T i hG
  rw [aeval_numA F T d i hG h4, frac, heavyFac, div_mul_div_comm, ← h, mul_div_mul_left _ _ h0]

end QED.FourLoop.LoopA

end
