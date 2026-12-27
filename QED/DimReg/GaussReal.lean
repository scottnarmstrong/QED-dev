/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussForm

/-!
# Values of real functions are real

* `HasVal.conj`: the value of the complex conjugate function;
* `GaussForm.val_ofReal`: the value of a label is a real number.
-/

@[expose] public section

open Matrix Set MeasureTheory QED.DimReg.F3cJet QED.DimReg.DilVal QED.DimReg.ThreeLoop
open scoped ComplexConjugate

namespace QED.DimReg

namespace DilVal

variable {ι : Type*} [Fintype ι]

/-- **The value of the conjugate function.** -/
theorem HasVal.conj {g : (ι → ℝ) → ℂ} {v : ℂ} (h : HasVal g v) :
    HasVal (fun x => conj (g x)) (conj v) := by
  obtain ⟨A, hA, hv⟩ := h
  let f : Dil ι → Dil ι := fun p => ⟨p.μ, p.t, conj p.c, p.pos, fun h => p.ne_one (by
    rw [← Complex.conj_conj p.c, h, map_one])⟩
  have h1 : ∀ A : List (Dil ι),
      app (A.map f) (fun x => conj (g x)) = fun x => conj (app A g x) := by
    intro A
    induction A with
    | nil => rfl
    | cons p A ih =>
      funext x
      simp only [List.map_cons, app, ih, dil, f, map_sub, map_mul, map_zpow₀, Complex.conj_ofReal]
  have h2 : fac (A.map f) = conj (fac A) := by
    simp only [fac, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ => by simp [f]
  refine ⟨A.map f, ?_, ?_⟩
  · rw [h1]
    exact (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).2 hA
  · rw [h1, integral_conj, hv, h2, map_mul]

/-- The value of a real function is real. -/
theorem HasVal.ofReal_re {g : (ι → ℝ) → ℝ} {v : ℂ} (h : HasVal (fun x => (g x : ℂ)) v) :
    (v.re : ℂ) = v :=
  Complex.conj_eq_iff_re.1 ((h.conj.congr fun _ _ => Complex.conj_ofReal _).unique h)

end DilVal

/-- The derivative of a real function, as a complex number. -/
theorem deriv_ofReal (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun t => (f t : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases h : DifferentiableAt ℝ f x
  · exact h.hasDerivAt.ofReal_comp.deriv
  · rw [deriv_zero_of_not_differentiableAt h, Complex.ofReal_zero]
    refine deriv_zero_of_not_differentiableAt fun h' => h ?_
    exact Complex.reCLM.differentiableAt.comp x h'

namespace GaussForm

variable {L K N : ℕ} {E : GaussForm L K} {g : Fin N ↪ Fin K} {d s : ℝ} {n : Fin K → ℤ}

/-- The density of a label is real. -/
theorem exists_dens_ofReal (E : GaussForm L K) (g : Fin N ↪ Fin K) (d s : ℝ) (n : Fin K → ℤ)
    (k : Fin K → ℕ) : ∃ f : (Fin N → ℝ) → ℝ, E.dens g d s n k = fun x => (f x : ℂ) := by
  obtain ⟨r, hr⟩ := insPow_induction (ι := Unit)
    (p := fun _ F => ∃ r : (Fin K → ℝ) → ℝ, F () = fun y => (r y : ℂ))
    (fun _ i F ⟨r, hr⟩ => ⟨fun y => -deriv (fun t => r (Function.update y i t)) (y i), by
      funext y
      simp only [F3cJet.ins, hr, deriv_ofReal, Complex.ofReal_neg]⟩)
    (f := fun _ y => (E.gauss d s y : ℂ)) ⟨_, rfl⟩ k
  refine ⟨fun x => (∏ i, x i ^ (n (g i) + k (g i) - 1) *
    (Real.Gamma ((n (g i) + k (g i) : ℤ) : ℝ))⁻¹) * r (mellinZeroExtend g x), ?_⟩
  funext x
  have h1 := congrFun hr (mellinZeroExtend g x)
  dsimp only at h1
  rw [dens, h1]
  push_cast
  simp only [← Complex.Gamma_ofReal]
  push_cast
  rfl

/-- **The value of a label is a real number.** -/
theorem val_ofReal (E : GaussForm L K) (g : Fin N ↪ Fin K) (d s : ℝ) (hn : Off g n) :
    ((E.val g d s n).re : ℂ) = E.val g d s n := by
  by_cases h : ∃ v, E.IsVal g d s n v
  · obtain ⟨v, hv⟩ := h
    obtain ⟨k, hk⟩ := exists_lift hn
    obtain ⟨f, hf⟩ := E.exists_dens_ofReal g d s n k
    have h1 := hv k hk
    rw [hf] at h1
    rw [hv.val_eq hn, h1.ofReal_re]
  · rw [val, dite_eq_right h]
    simp

end GaussForm

end QED.DimReg
