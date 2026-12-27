/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.Tadpoles
public import QED.FourLoop.LoopB.LinkGram
import Mathlib.Tactic.Ring

/-!
# Group IV(c): the numerators and the lines of the products

* `aeval_numer`: the numerator polynomial at the values of the variables is the numerator at the
  scalar products;
* `exists_base`: the lines of a product contain four that determine the loop momenta;
* `powers_off`: the two numerators of the union are not lines.
-/

@[expose] public section

open Matrix Set MvPolynomial QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace
open QED.DimReg.LineCone QED.FourLoop.LoopB

namespace QED.FourLoop.LoopC

/-- The variables of the union at the scalar products `G`. -/
theorem lineAt_eq (M : ℝ) {G : Fin 5 → Fin 5 → ℂ} (hG : ∀ a b, G a b = G b a) :
    (formU M).lineAt G = valuesU M G := funext fun h => sum_values M hG h

/-- **The numerator polynomial** at the values of the variables. -/
theorem aeval_numer (d M : ℝ) {G : Fin 5 → Fin 5 → ℂ} (hG : ∀ a b, G a b = G b a)
    (h4 : G 4 4 = -1) (τ : List (Factor Mom) × Term) :
    (numer (.C d) (.C M) (gramU M MvPolynomial.X) τ).aeval ((formU M).lineAt G) =
      numer (d : ℂ) (M : ℂ) G τ := by
  have h2 := map_numer (aeval ((formU M).lineAt G) : MvPolynomial (Fin 15) ℝ →ₐ[ℝ] ℂ).toRingHom
    (C d) (C M) (gramU M X) τ
  refine h2.trans ?_
  have h3 (r : ℝ) : (aeval ((formU M).lineAt G) : MvPolynomial (Fin 15) ℝ →ₐ[ℝ] ℂ) (C r) = r := by
    simp
  have h5 : (fun a b => (aeval ((formU M).lineAt G) : MvPolynomial (Fin 15) ℝ →ₐ[ℝ] ℂ)
      (gramU M X a b)) = G := by
    funext a b
    rw [map_gramU]
    simp only [aeval_X, lineAt_eq M hG]
    exact congrFun (congrFun (gramU_values M hG h4) a) b
  change numer ((aeval _ : MvPolynomial (Fin 15) ℝ →ₐ[ℝ] ℂ) (C d))
    ((aeval _ : MvPolynomial (Fin 15) ℝ →ₐ[ℝ] ℂ) (C M)) (fun a b => (aeval _ :
      MvPolynomial (Fin 15) ℝ →ₐ[ℝ] ℂ) (gramU M X a b)) τ = _
  rw [h3, h3, h5]

/-- The lines of the products: `k₁`, `k₃`, `l`, one of the two lines of the inner photon, and only
lines of the union. -/
theorem lines_of_mem {τ : List (Factor Mom) × Term}
    (h : τ ∈ subTerms ++ treeTerms ++ slashTerms) : (∀ i ∈ τ.2.den, i < 13) ∧
      0 ∈ τ.2.den ∧ 2 ∈ τ.2.den ∧ 9 ∈ τ.2.den ∧ (3 ∈ τ.2.den ∨ 12 ∈ τ.2.den) := by
  have hL {L : List Term} (hf : ∀ b ∈ L, (∀ i ∈ b.den, i < 13) ∧ (3 ∈ b.den ∨ 12 ∈ b.den))
      (hτ : τ ∈ full lU L) : (∀ i ∈ τ.2.den, i < 13) ∧
        0 ∈ τ.2.den ∧ 2 ∈ τ.2.den ∧ 9 ∈ τ.2.den ∧ (3 ∈ τ.2.den ∨ 12 ∈ τ.2.den) := by
    simp only [full, List.mem_flatMap, List.mem_map] at hτ
    obtain ⟨a, ha, b, hb, e, -, rfl⟩ := hτ
    have h1 : ∀ a ∈ loops lU, (∀ i ∈ a.den, i < 13) ∧ 9 ∈ a.den := by decide
    obtain ⟨h2, h3⟩ := h1 a ha
    obtain ⟨h4, h5⟩ := hf b hb
    refine ⟨fun i hi => ?_, by simp, by simp, by simp [h3], ?_⟩
    · simp only [List.mem_append] at hi
      rcases hi with (hi | hi) | hi
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
      · exact h2 i hi
      · exact h4 i hi
    · simp only [List.mem_append]
      exact h5.imp .inr .inr
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · exact hL (by decide) h
    · exact hL (by decide) h
  · exact hL (by decide) h

/-- **The lines of a product contain a base.** -/
theorem exists_base {τ : List (Factor Mom) × Term}
    (h : τ ∈ subTerms ++ treeTerms ++ slashTerms) : ∃ b : Fin 4 → Fin 13,
    IsBase (loopPart fun i => ((Unions.prob.sec 1).var i).vec 4) b ∧
      ∀ a, 0 < powers τ (linesU (b a)) := by
  obtain ⟨-, h0, h2, h9, h3⟩ := lines_of_mem h
  have key (i : Fin 13) (hi : i.val ∈ τ.2.den) (hr : i = 3 ∨ i = 12) : ∃ b : Fin 4 → Fin 13,
      IsBase (loopPart fun i => ((Unions.prob.sec 1).var i).vec 4) b ∧
        ∀ a, 0 < powers τ (linesU (b a)) := by
    refine ⟨![0, 2, 9, i], ?_, fun a => List.count_pos_iff.2 ?_⟩
    · have e1 : ∀ a b : Fin 4, rowU (![0, 2, 9, i] a) b.castSucc = if a = b then 1 else 0 := by
        rcases hr with rfl | rfl <;> decide
      have e2 : (of fun k => loopPart (fun i : Fin 13 => ((Unions.prob.sec 1).var i).vec 4)
          (![0, 2, 9, i] k)) = 1 := by
        ext a b
        change ((Unions.prob.sec 1).var (![0, 2, 9, i] a)).vec 4 b.castSucc = _
        rw [vec_eq]
        change ((rowU (![0, 2, 9, i] a) b.castSucc : ℤ) : ℝ) = _
        rw [e1, one_apply]
        split_ifs <;> simp
      rw [IsBase, e2, det_one]
      exact one_ne_zero
    · fin_cases a
      exacts [h0, h2, h9, hi]
  rcases h3 with h3 | h3
  · exact key 3 h3 (.inl rfl)
  · exact key 12 h3 (.inr rfl)

/-- **The other variables are not lines.** -/
theorem powers_off {τ : List (Factor Mom) × Term} (h : τ ∈ subTerms ++ treeTerms ++ slashTerms) :
    ∀ a ∉ range linesU, powers τ a = 0 := fun a ha => List.count_eq_zero.2 fun h1 =>
  ha ⟨⟨a.val, (lines_of_mem h).1 _ h1⟩, rfl⟩

end QED.FourLoop.LoopC

end
