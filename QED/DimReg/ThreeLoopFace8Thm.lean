/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Int

/-!
# Continuation in the last exponent and the eight-variable boundary formula

Mellin integration by parts continues across the value of the last exponent
at a nonpositive integer. At that value, the last weighted derivative integral
is an unweighted total derivative, giving the face term in `Iline8`.
-/

@[expose] public section

open Complex Filter Set MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe eventually_list)

namespace QED.DimReg.ThreeLoop

private theorem update_snoc_last8 (ν : Fin 8 → ℂ) (s z : ℂ) :
    Function.update (Fin.snoc ν s : Fin 9 → ℂ) 8 z = Fin.snoc ν z :=
  Fin.update_snoc_last _ _ _

/-- Continuation after removing the other Gamma factors, in the last exponent. -/
noncomputable def contLast8 (n : Fin 9 → ℤ) (d₀ l s : ℂ) : ℂ :=
  (-1) ^ (ord8 n + 1) * ((Gamma (s + ((ord8 n + 1 : ℕ) : ℂ)))⁻¹ *
    ∫ x in posOrthant 9, wt9 (Fin.snoc (lineNu w8 (lbl8 n []) l)
      (s + ((ord8 n + 1 : ℕ) : ℂ))) x *
      faceDeriv (aPolys8 (ord8 n + 1)) (lineD h8 d₀ l) x)

/-- In the convergent range the Mellin continuation agrees with the normalized integral. -/
theorem eventually_lpIntegral_eq_contLast8 (n : Fin 9 → ℤ) (d₀ : ℂ) (M : ℝ) :
    ∀ᶠ l in atRe, ∀ s : ℂ, 0 < s.re → s.re ≤ M →
      (Gamma s)⁻¹ * lpIntegral (fun x => lpPoly.eval x)
        (Fin.snoc (lineNu w8 (lbl8 n []) l) s) (lineD h8 d₀ l) = contLast8 n d₀ l s := by
  set k := ord8 n
  set L := (List.range (k + 2)).map aPolys8
  filter_upwards [eventually_list L fun A =>
    eventually_integrableOn_faceDeriv8 (lbl8 n []) d₀ A (M + k + 1)] with l hl s h1 h2
  set ν := lineNu w8 (lbl8 n []) l
  set d := lineD h8 d₀ l
  have he := mellin_iter 8 [[([], 1)]] d (Fin.snoc ν s) (k + 1) fun i hi => by
    rw [snoc_nine_eight, update_snoc_last8]
    have hi' : (i : ℝ) ≤ k + 1 := by exact_mod_cast hi
    refine hl _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩) _ ?_ ?_
    · simp only [add_re, natCast_re]
      positivity
    · simp only [add_re, natCast_re]
      linarith
  rw [snoc_nine_eight, update_snoc_last8] at he
  rw [lpIntegral_eq_wt9, he, contLast8]
  rfl

private theorem hasDerivAt_last8 (ν : Fin 8 → ℂ) (A : List ZPoly) (d : ℂ)
    {w : Fin 8 → ℝ} (hw : w ∈ posOrthant 8) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => wt9 (Fin.snoc ν 1) (Fin.snoc w s) * faceDeriv A d (Fin.snoc w s))
      (wt9 (Fin.snoc ν 1) (Fin.snoc w t) * faceDeriv (derivStep 8 A) d (Fin.snoc w t)) t := by
  have h := hasDerivAt_faceDeriv A d (G_pos_snoc hw ht) 8
  have hu : ∀ s, Function.update (Fin.snoc w t : Fin 9 → ℝ) 8 s = Fin.snoc w s :=
    fun s => Fin.update_snoc_last _ _ _
  simp only [hu, snoc_nine_eight] at h
  simp only [wt9_snoc_one8, Fin.init_snoc]
  exact h.const_mul _

/-- At the nonpositive last exponent, the continuation is the face value. -/
theorem eventually_norm_mul_contLast8 (n : Fin 9 → ℤ) (d₀ : ℂ) :
    ∀ᶠ l in atRe, pfLast8 (lbl8 n []) d₀ l (-(ord8 n : ℂ)) *
      contLast8 n d₀ l (-(ord8 n : ℂ)) = Iline8 n d₀ l := by
  set k := ord8 n
  set C := aPolys8 k
  filter_upwards [eventually_Iline8_eq n d₀, eventually_list [C, derivStep 8 C] fun A =>
    eventually_integrableOn_faceDeriv8 (lbl8 n []) d₀ A 1] with l hI hl
  set ν := lineNu w8 (lbl8 n []) l
  set d := lineD h8 d₀ l
  have hint : ∀ A ∈ [C, derivStep 8 C],
      IntegrableOn (fun x => wt9 (Fin.snoc ν 1) x * faceDeriv A d x) (posOrthant 9) :=
    fun A hA => hl A hA 1 (by simp) (by simp)
  have hone : -(k : ℂ) + ((k + 1 : ℕ) : ℂ) = 1 := by push_cast; ring
  have hb : aPolys8 (k + 1) = derivStep 8 C := by
    rw [aPolys8, Function.iterate_succ_apply']
    rfl
  have he := (integral_posOrthant_deriv_last
    (fun w hw t ht => hasDerivAt_last8 ν C d hw ht) (hint C (by simp)) (hint _ (by simp))).2
  rw [hI, contLast8, hone, Complex.Gamma_one, inv_one, one_mul, hb, he, pow_succ]
  ring

/-- The last-exponent continuation is holomorphic on the strip reaching the face. -/
theorem eventually_differentiableOn_contLast8 (n : Fin 9 → ℤ) (d₀ : ℂ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ l in atRe, DifferentiableOn ℂ (contLast8 n d₀ l)
        {s | -(ord8 n : ℝ) - 1 / 2 < s.re ∧ s.re < M} := by
  set k := ord8 n
  filter_upwards [eventually_integrableOn_faceDeriv8 (lbl8 n []) d₀ (aPolys8 (k + 1))
    (M + k + 1)] with l hl
  set ν := lineNu w8 (lbl8 n []) l
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hu (z : ℂ) : Function.update (Fin.snoc ν 0 : Fin 9 → ℂ) 8 z = Fin.snoc ν z :=
    Fin.update_snoc_last _ _ _
  have hI := differentiableOn_integral_wt9 (Fin.snoc ν 0) 8 (aPolys8 (k + 1)) (lineD h8 d₀ l)
    (a₁ := 1 / 2) (a₂ := M + k + 1)
    (by rw [hu]; exact hl _ (by rw [ofReal_re]; norm_num) (by rw [ofReal_re]; linarith))
    (by rw [hu]; exact hl _ (by rw [ofReal_re]; linarith) (by rw [ofReal_re]))
  have hmaps : MapsTo (fun s : ℂ => s + ((k + 1 : ℕ) : ℂ))
      {s | -(k : ℝ) - 1 / 2 < s.re ∧ s.re < M} {s | 1 / 2 < s.re ∧ s.re < M + k + 1} := by
    intro s hs
    simp only [mem_ofPred_eq, add_re, natCast_re] at hs ⊢
    push_cast
    constructor <;> linarith [hs.1, hs.2]
  have hcomp := hI.comp (differentiable_id.add (differentiable_const _)).differentiableOn hmaps
  unfold contLast8
  refine DifferentiableOn.const_mul ?_ _
  refine (differentiable_inv_Gamma_add k).differentiableOn.mul ?_
  refine hcomp.congr fun s _ => ?_
  simp only [Function.comp_apply, hu]
  rfl

/-- Holomorphy of the Gamma prefactor as the last exponent varies. -/
theorem differentiable_pfLast8 (m : Fin 8 → ℤ) (d₀ l : ℂ) :
    Differentiable ℂ (pfLast8 m d₀ l) := by
  unfold pfLast8
  refine ((differentiable_const _).mul
    (differentiable_one_div_Gamma.comp ((differentiable_const _).sub differentiable_id))).mul
    (differentiable_const _)

end QED.DimReg.ThreeLoop
