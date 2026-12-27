/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceMatrix
public import QED.FourLoop.LoopB.LinkGram

/-!
# Group IV(b): the numerators at the values of the variables

The numerator of a word is a polynomial in the fourteen variables. At the values of the variables
it is the numerator for the scalar products.

* `map_numer`: a ring homomorphism applied to a numerator;
* `map_gramOf`: the same for the scalar products as functions of the variables;
* `aeval_numer`: the numerator polynomial at the values of the variables.
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace
open QED.DimReg.GaussCert

namespace QED.FourLoop.LoopB.Link

section Ring

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem map_dotOf (G : Fin 5 → Fin 5 → R) (v w : Mom) :
    f (dotOf G v w) = dotOf (fun a b => f (G a b)) v w := by
  simp only [dotOf, map_sum, map_mul, map_intCast]

theorem map_wordCoef (E : Fin 3) (w : Fin 27) (G : Fin 5 → Fin 5 → R) :
    f (wordCoef E w G) = wordCoef E w fun a b => f (G a b) := by
  simp only [wordCoef, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, map_mul, map_pow, map_intCast, map_dotOf]

/-- **A ring homomorphism applied to a numerator.** -/
theorem map_numer (E : Fin 3) (w : Fin 27) (d m : R) (G : Fin 5 → Fin 5 → R)
    (s : List (Factor Mom)) :
    f (numer E w d m G s) = numer E w (f d) (f m) (fun a b => f (G a b)) s := by
  simp only [numer, map_mul, map_wordCoef, map_wordTrace, map_dotOf]

end Ring

theorem map_gramOf {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (f : R →ₐ[ℝ] S) (E : Fin 3) (M : ℝ) (X : Fin 14 → R) (a b : Fin 5) :
    f (gramOf E M X a b) = gramOf E M (fun h => f (X h)) a b := by
  by_cases hE : E = 1 <;> fin_cases a <;> fin_cases b <;> simp [gramOf, hE]

/-- **The numerator polynomial at the values of the variables** is the numerator for the scalar
products, if `p² = -1`. -/
theorem aeval_numer (E : Fin 3) (w : Fin 27) (d M : ℝ) {G : Fin 5 → Fin 5 → ℂ}
    (hG : ∀ a b, G a b = G b a) (h4 : G 4 4 = -1) (s : List (Factor Mom)) :
    (numer E w (.C d) (.C M) (gramOf E M fun h => MvPolynomial.X (skip h)) s).aeval
      ((formX E M).lineAt G) = numer E w (d : ℂ) (M : ℂ) G s := by
  have h := map_numer (MvPolynomial.aeval (R := ℝ) ((formX E M).lineAt G)).toRingHom E w (.C d)
    (.C M) (gramOf E M fun h => MvPolynomial.X (skip h)) s
  have h1 : (fun a b => MvPolynomial.aeval (R := ℝ) ((formX E M).lineAt G)
      (gramOf E M (fun h => MvPolynomial.X (skip h)) a b)) = G := by
    refine Eq.trans ?_ (gramOf_lineAt E M hG h4)
    funext a b
    rw [map_gramOf]
    simp only [MvPolynomial.aeval_X]
  refine h.trans ?_
  change numer E w (MvPolynomial.aeval _ (.C d)) (MvPolynomial.aeval _ (.C M))
    (fun a b => MvPolynomial.aeval _ _) s = _
  rw [h1, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
  rfl

end QED.FourLoop.LoopB.Link

end
