/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussTadpole

/-!
# The tadpole with an arbitrary mass

A form `E` of one line and one loop momentum with the Gaussian integral `y ^ (-d / 2) exp (-m y)`,
`m > 0`. For irrational `d` and a power `n ≥ 1` its value is
`(1 / m) ^ (n - d / 2) Γ (n - d / 2) / Γ n` (`isVal_of_gauss`). The line may contain an external
momentum. `isVal_tadpole` is the case `m = 1`.
-/

@[expose] public section

open Matrix Set QED.DimReg.F3cJet QED.DimReg.DilVal QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussForm

/-- The function `y ^ p exp (-m y)` of one parameter. -/
noncomputable def massExp (m p : ℝ) (y : Fin 1 → ℝ) : ℂ :=
  ((y 0 ^ p * Real.exp (-(m * y 0)) : ℝ) : ℂ)

theorem hasDerivAt_massExp (m p : ℝ) {y : Fin 1 → ℝ} (hy : 0 < y 0) :
    HasDerivAt (fun r => massExp m p (Function.update y 0 r))
      (-(m * massExp m p y + (-p : ℂ) * massExp m (p - 1) y)) (y 0) := by
  have h1 := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hy.ne')).mul
    ((hasDerivAt_id' (y 0)).const_mul m).neg.exp).ofReal_comp
  refine (h1.congr_of_eventuallyEq (.of_forall fun r => by simp [massExp])).congr_deriv ?_
  simp only [massExp, Pi.neg_apply]
  push_cast
  ring

/-- The combinations of the functions `y ^ (-d / 2 - j) exp (-m y)`. -/
noncomputable def massSpan (m d : ℝ) : Submodule ℂ ((Fin 1 → ℝ) → ℂ) :=
  Submodule.span ℂ (range fun j : ℕ => massExp m (-d / 2 - j))

theorem massSpan_deriv {m d : ℝ} {f : (Fin 1 → ℝ) → ℂ} (hf : f ∈ massSpan m d) :
    ∃ f' ∈ massSpan m d, ∀ y : Fin 1 → ℝ, 0 < y 0 →
      HasDerivAt (fun r => f (Function.update y 0 r)) (-f' y) (y 0) := by
  refine Submodule.span_induction (p := fun f _ => ∃ f' ∈ massSpan m d, ∀ y : Fin 1 → ℝ, 0 < y 0 →
    HasDerivAt (fun r => f (Function.update y 0 r)) (-f' y) (y 0)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨j, rfl⟩
    have h1 : massExp m (-d / 2 - j - 1) ∈ massSpan m d :=
      Submodule.subset_span ⟨j + 1, by push_cast; congr 1; ring⟩
    exact ⟨(m : ℂ) • massExp m (-d / 2 - j) +
        (-((-d / 2 - j : ℝ) : ℂ)) • massExp m (-d / 2 - j - 1),
      add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
        (Submodule.smul_mem _ _ h1),
      fun y hy => hasDerivAt_massExp _ _ hy⟩
  · exact ⟨0, zero_mem _, fun y _ => by simpa using hasDerivAt_const (y 0) (0 : ℂ)⟩
  · rintro f h - - ⟨f', hf', h1⟩ ⟨h', hh', h2⟩
    exact ⟨f' + h', add_mem hf' hh', fun y hy => ((h1 y hy).add (h2 y hy)).congr_deriv (by
      simp only [Pi.add_apply]; ring)⟩
  · rintro c f - ⟨f', hf', h1⟩
    exact ⟨c • f', Submodule.smul_mem _ c hf', fun y hy => ((h1 y hy).const_mul c).congr_deriv (by
      simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩

theorem massSpan_hasVal {m d : ℝ} (hm : 0 ≤ m) (hd : Irr d) {f : (Fin 1 → ℝ) → ℂ}
    (hf : f ∈ massSpan m d) (z : ℤ) :
    ∃ v, HasVal (fun x : Fin 1 → ℝ => (x 0 : ℂ) ^ z * f x) v := by
  refine Submodule.span_induction (p := fun f _ =>
    ∃ v, HasVal (fun x : Fin 1 → ℝ => (x 0 : ℂ) ^ z * f x) v) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨j, rfl⟩
    refine ⟨_, (hasVal_rpow_exp hm (p := z + (-d / 2 - j)) fun z₁ hz =>
      irr_half hd (z₁ - z + j) (by push_cast; linarith)).congr fun x hx => ?_⟩
    simp only [massExp]
    rw [Real.rpow_add (mem_orth.1 hx 0), Real.rpow_intCast]
    push_cast
    ring
  · exact ⟨0, by simpa using HasVal.zero⟩
  · rintro f h - - ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v + w, (hv.add hw).congr fun x _ => by simp only [Pi.add_apply]; ring⟩
  · rintro c f - ⟨v, hv⟩
    exact ⟨c * v, (hv.const_mul c).congr fun x _ => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring⟩

variable {E : GaussForm 1 1} {m d s : ℝ}

/-- The derivatives of the Gaussian integral are such combinations. -/
theorem massSpan_insPow (h : ∀ y, E.gauss d s y = massExp m (-d / 2) y) (k : Fin 1 → ℕ) :
    ∃ f ∈ massSpan m d, ∀ y : Fin 1 → ℝ, 0 < y 0 →
      insPow k (fun y => (E.gauss d s y : ℂ)) y = f y := by
  refine insPow_induction (ι := Unit) (p := fun _ F => ∃ f ∈ massSpan m d, ∀ y : Fin 1 → ℝ,
    0 < y 0 → F () y = f y) (fun m' i F ⟨f, hf, h⟩ => ?_)
    (f := fun _ y => (E.gauss d s y : ℂ)) ?_ k
  · obtain ⟨f', hf', h1⟩ := massSpan_deriv hf
    refine ⟨f', hf', fun y hy => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h2 : (fun r => F () (Function.update y 0 r)) =ᶠ[nhds (y 0)]
        fun r => f (Function.update y 0 r) := by
      filter_upwards [lt_mem_nhds hy] with r hr using h _ (by simpa using hr)
    simp only [F3cJet.ins]
    rw [h2.deriv_eq, (h1 y hy).deriv, neg_neg]
  · exact ⟨massExp m (-d / 2), Submodule.subset_span ⟨0, by simp⟩, fun y _ => h y⟩

/-- **The value of a line with the mass `m`** and the power `n ≥ 1`. -/
theorem isVal_of_gauss (hm : 0 < m) (hd : Irr d) (h : ∀ y, E.gauss d s y = massExp m (-d / 2) y)
    {g : Fin 1 ↪ Fin 1} (hl : E.Lines g s) {n : Fin 1 → ℤ} (hn : 1 ≤ n 0) :
    E.IsVal g d s n
      (((1 / m) ^ (n 0 - d / 2) * Real.Gamma (n 0 - d / 2) / Real.Gamma (n 0) : ℝ) : ℂ) := by
  obtain rfl : g = Function.Embedding.refl _ := by ext i; simp
  have hL (j : ℕ) : Lift (Function.Embedding.refl _) n fun _ : Fin 1 => j :=
    ⟨fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [Function.Embedding.refl_apply]
      omega, fun b hb => absurd ⟨b, rfl⟩ hb⟩
  have key (j : ℕ) : HasVal (E.dens (Function.Embedding.refl _) d s n fun _ => j)
      (((1 / m) ^ (n 0 - d / 2) * Real.Gamma (n 0 - d / 2) / Real.Gamma (n 0) : ℝ) : ℂ) := by
    induction j with
    | zero =>
      have h1 := (hasVal_rpow_exp hm.le (p := (n 0 - 1 : ℤ) + -d / 2) fun z hz =>
        irr_half hd (z - (n 0 - 1)) (by push_cast at hz ⊢; linarith)).const_mul
          (Complex.Gamma (n 0))⁻¹
      have h2 : ((n 0 - 1 : ℤ) : ℝ) + -d / 2 + 1 = n 0 - d / 2 := by push_cast; ring
      rw [expVal, ite_eq_right hm.ne', h2] at h1
      convert h1.congr fun x hx => ?_ using 1
      · rw [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv, ← Complex.Gamma_ofReal]
        norm_cast
      · have h3 : mellinZeroExtend (Function.Embedding.refl (Fin 1)) x = x := by
          funext i
          exact mellinZeroExtend_apply (Function.Embedding.refl _) x i
        rw [dens, h3, show (fun _ : Fin 1 => 0) = (0 : Fin 1 → ℕ) from rfl, Splits.insPow_zero,
          h, massExp, Real.rpow_add (mem_orth.1 hx 0), Real.rpow_intCast]
        simp
        ring
    | succ j ih =>
      have h0 : (fun _ : Fin 1 => j) + Pi.single (Function.Embedding.refl (Fin 1) 0) 1 =
          fun _ => j + 1 := by
        funext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp
      obtain ⟨f, hf, hf'⟩ := massSpan_insPow h fun _ => j + 1
      obtain ⟨w, hw⟩ := massSpan_hasVal hm.le hd hf (n 0 + (j + 1 : ℕ) - 1)
      have h1 : HasVal (E.dens (Function.Embedding.refl _) d s n fun _ => j + 1)
          ((Complex.Gamma (n 0 + (j + 1 : ℕ)))⁻¹ * w) := by
        refine (hw.const_mul _).congr fun x hx => ?_
        have h3 : mellinZeroExtend (Function.Embedding.refl (Fin 1)) x = x := by
          funext i
          exact mellinZeroExtend_apply (Function.Embedding.refl _) x i
        rw [dens, h3, hf' x (mem_orth.1 hx 0)]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
          Function.Embedding.refl_apply]
        ring
      rwa [hasVal_dens_succ hl (hL j) 0 ih (h0 ▸ h1)]
  intro k _
  have h1 : (fun _ => k 0) = k := funext fun i => congrArg k (Subsingleton.elim _ _)
  exact h1 ▸ key (k 0)

end QED.DimReg.GaussForm

end
