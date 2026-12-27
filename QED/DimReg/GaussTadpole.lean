/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussExist
public import QED.DimReg.GaussProd

/-!
# The tadpole as a value of a quadratic form

`tadForm` is the form of one line with one loop momentum `p`, that is `p ^ 2 + 1`. For irrational
`d` and a power `n ≥ 1` its value is `Γ (n - d / 2) / Γ n` (`isVal_tadpole`), at every `s`.
`Splits.isVal_tadpole`, `Splits.val_tadpole`: such a factor can be split off from a value.
-/

@[expose] public section

open Matrix Set QED.DimReg.F3cJet QED.DimReg.DilVal QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussForm

/-- The form of one line with the denominator `p ^ 2 + 1`. -/
def tadForm : GaussForm 1 1 := ⟨fun _ => single 0 0 1, fun _ => 1⟩

/-- The function `y ^ p exp (-y)` of one parameter. -/
noncomputable def powExp (p : ℝ) (y : Fin 1 → ℝ) : ℂ :=
  ((y 0 ^ p * Real.exp (-(1 * y 0)) : ℝ) : ℂ)

theorem gauss_tadForm (d s : ℝ) (y : Fin 1 → ℝ) : tadForm.gauss d s y = powExp (-d / 2) y := by
  have h1 : (loopBlock (tadForm.Q y)).det = y 0 := by
    rw [det_fin_one]
    simp [loopBlock, Q, tadForm, single]
  have h2 : schur (tadForm.Q y) = 0 := by
    have h3 : Fin.last 1 = 1 := rfl
    simp [schur, dotProduct, Q, tadForm, single, h3]
  rw [gauss, h1, h2, powExp]
  simp [tadForm]

theorem hasDerivAt_powExp (p : ℝ) {y : Fin 1 → ℝ} (hy : 0 < y 0) :
    HasDerivAt (fun r => powExp p (Function.update y 0 r))
      (-(powExp p y + (-p : ℂ) * powExp (p - 1) y)) (y 0) := by
  have h1 := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hy.ne')).mul
    ((hasDerivAt_id' (y 0)).const_mul 1).neg.exp).ofReal_comp
  refine (h1.congr_of_eventuallyEq (.of_forall fun r => by simp [powExp])).congr_deriv ?_
  simp only [powExp, Pi.neg_apply]
  push_cast
  ring

/-- The combinations of the functions `y ^ (-d / 2 - j) exp (-y)`. -/
noncomputable def tadSpan (d : ℝ) : Submodule ℂ ((Fin 1 → ℝ) → ℂ) :=
  Submodule.span ℂ (range fun j : ℕ => powExp (-d / 2 - j))

theorem tadSpan_deriv {d : ℝ} {f : (Fin 1 → ℝ) → ℂ} (hf : f ∈ tadSpan d) :
    ∃ f' ∈ tadSpan d, ∀ y : Fin 1 → ℝ, 0 < y 0 →
      HasDerivAt (fun r => f (Function.update y 0 r)) (-f' y) (y 0) := by
  refine Submodule.span_induction (p := fun f _ => ∃ f' ∈ tadSpan d, ∀ y : Fin 1 → ℝ, 0 < y 0 →
    HasDerivAt (fun r => f (Function.update y 0 r)) (-f' y) (y 0)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨j, rfl⟩
    have h1 : powExp (-d / 2 - j - 1) ∈ tadSpan d :=
      Submodule.subset_span ⟨j + 1, by push_cast; congr 1; ring⟩
    exact ⟨powExp (-d / 2 - j) + (-((-d / 2 - j : ℝ) : ℂ)) • powExp (-d / 2 - j - 1),
      add_mem (Submodule.subset_span ⟨j, rfl⟩) (Submodule.smul_mem _ _ h1),
      fun y hy => hasDerivAt_powExp _ hy⟩
  · exact ⟨0, zero_mem _, fun y _ => by simpa using hasDerivAt_const (y 0) (0 : ℂ)⟩
  · rintro f h - - ⟨f', hf', h1⟩ ⟨h', hh', h2⟩
    exact ⟨f' + h', add_mem hf' hh', fun y hy => ((h1 y hy).add (h2 y hy)).congr_deriv (by
      simp only [Pi.add_apply]; ring)⟩
  · rintro c f - ⟨f', hf', h1⟩
    exact ⟨c • f', Submodule.smul_mem _ c hf', fun y hy => ((h1 y hy).const_mul c).congr_deriv (by
      simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩

theorem irr_half {d : ℝ} (hd : Irr d) (z : ℤ) : -d / 2 ≠ z := fun h => hd (-2 * z) (by
  have h1 : d = -2 * z := by linarith
  rw [h1]
  push_cast
  rfl)

theorem tadSpan_hasVal {d : ℝ} (hd : Irr d) {f : (Fin 1 → ℝ) → ℂ} (hf : f ∈ tadSpan d) (m : ℤ) :
    ∃ v, HasVal (fun x : Fin 1 → ℝ => (x 0 : ℂ) ^ m * f x) v := by
  refine Submodule.span_induction (p := fun f _ =>
    ∃ v, HasVal (fun x : Fin 1 → ℝ => (x 0 : ℂ) ^ m * f x) v) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨j, rfl⟩
    refine ⟨_, (hasVal_rpow_exp zero_le_one (p := m + (-d / 2 - j)) fun z hz =>
      irr_half hd (z - m + j) (by push_cast; linarith)).congr fun x hx => ?_⟩
    simp only [powExp]
    rw [Real.rpow_add (mem_orth.1 hx 0), Real.rpow_intCast]
    push_cast
    ring
  · exact ⟨0, by simpa using HasVal.zero⟩
  · rintro f h - - ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v + w, (hv.add hw).congr fun x _ => by simp only [Pi.add_apply]; ring⟩
  · rintro c f - ⟨v, hv⟩
    exact ⟨c * v, (hv.const_mul c).congr fun x _ => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring⟩

/-- The derivatives of the tadpole are such combinations. -/
theorem tadSpan_insPow (d s : ℝ) (k : Fin 1 → ℕ) : ∃ f ∈ tadSpan d, ∀ y : Fin 1 → ℝ, 0 < y 0 →
    insPow k (fun y => (tadForm.gauss d s y : ℂ)) y = f y := by
  refine insPow_induction (ι := Unit) (p := fun _ F => ∃ f ∈ tadSpan d, ∀ y : Fin 1 → ℝ,
    0 < y 0 → F () y = f y) (fun m i F ⟨f, hf, h⟩ => ?_)
    (f := fun _ y => (tadForm.gauss d s y : ℂ)) ?_ k
  · obtain ⟨f', hf', h1⟩ := tadSpan_deriv hf
    refine ⟨f', hf', fun y hy => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h2 : (fun r => F () (Function.update y 0 r)) =ᶠ[nhds (y 0)]
        fun r => f (Function.update y 0 r) := by
      filter_upwards [lt_mem_nhds hy] with r hr using h _ (by simpa using hr)
    simp only [F3cJet.ins]
    rw [h2.deriv_eq, (h1 y hy).deriv, neg_neg]
  · exact ⟨powExp (-d / 2), Submodule.subset_span ⟨0, by simp⟩, fun y _ => gauss_tadForm d s y⟩

theorem lines_tadForm {s : ℝ} (hs : 0 ≤ s) : tadForm.Lines (Function.Embedding.refl _) s where
  symm _ := by ext i j; fin_cases i <;> fin_cases j <;> simp [tadForm, single]
  line _ := ⟨![1, 0], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [tadForm, single, vecMulVec_apply], 0, by simp⟩
  mass _ := zero_le_one
  sq := hs
  det := ⟨fun _ => 1, fun _ => one_pos, by
    rw [det_fin_one]
    simp [loopBlock, Q_extend, tadForm, single]⟩

/-- **The value of the tadpole** with the power `n ≥ 1`. It does not depend on `s`. -/
theorem isVal_tadpole {d s : ℝ} (hd : Irr d) (hs : 0 ≤ s) {n : Fin 1 → ℤ} (hn : 1 ≤ n 0) :
    tadForm.IsVal (Function.Embedding.refl _) d s n
      ((Real.Gamma (n 0 - d / 2) / Real.Gamma (n 0) : ℝ) : ℂ) := by
  have hL (j : ℕ) : Lift (Function.Embedding.refl _) n fun _ : Fin 1 => j :=
    ⟨fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [Function.Embedding.refl_apply]
      omega, fun b hb => absurd ⟨b, rfl⟩ hb⟩
  have key (j : ℕ) : HasVal (tadForm.dens (Function.Embedding.refl _) d s n fun _ => j)
      ((Real.Gamma (n 0 - d / 2) / Real.Gamma (n 0) : ℝ) : ℂ) := by
    induction j with
    | zero =>
      have h1 := (hasVal_rpow_exp zero_le_one (p := (n 0 - 1 : ℤ) + -d / 2) fun z hz =>
        irr_half hd (z - (n 0 - 1)) (by push_cast at hz ⊢; linarith)).const_mul
          (Complex.Gamma (n 0))⁻¹
      have h2 : ((n 0 - 1 : ℤ) : ℝ) + -d / 2 + 1 = n 0 - d / 2 := by push_cast; ring
      rw [expVal, ite_eq_right one_ne_zero, h2, div_one, Real.one_rpow, one_mul] at h1
      convert h1.congr fun x hx => ?_ using 1
      · rw [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv, ← Complex.Gamma_ofReal]
        norm_cast
      · have h3 : mellinZeroExtend (Function.Embedding.refl (Fin 1)) x = x := by
          funext i
          exact mellinZeroExtend_apply (Function.Embedding.refl _) x i
        rw [dens, h3, show (fun _ : Fin 1 => 0) = (0 : Fin 1 → ℕ) from rfl, Splits.insPow_zero,
          gauss_tadForm, powExp, Real.rpow_add (mem_orth.1 hx 0), Real.rpow_intCast]
        simp
        ring
    | succ j ih =>
      have h0 : (fun _ : Fin 1 => j) + Pi.single (Function.Embedding.refl (Fin 1) 0) 1 =
          fun _ => j + 1 := by
        funext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp
      obtain ⟨f, hf, hf'⟩ := tadSpan_insPow d s fun _ => j + 1
      obtain ⟨w, hw⟩ := tadSpan_hasVal hd hf (n 0 + (j + 1 : ℕ) - 1)
      have h1 : HasVal (tadForm.dens (Function.Embedding.refl _) d s n fun _ => j + 1)
          ((Complex.Gamma (n 0 + (j + 1 : ℕ)))⁻¹ * w) := by
        refine (hw.const_mul _).congr fun x hx => ?_
        have h3 : mellinZeroExtend (Function.Embedding.refl (Fin 1)) x = x := by
          funext i
          exact mellinZeroExtend_apply (Function.Embedding.refl _) x i
        rw [dens, h3, hf' x (mem_orth.1 hx 0)]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
          Function.Embedding.refl_apply]
        ring
      rwa [hasVal_dens_succ (lines_tadForm hs) (hL j) 0 ih (h0 ▸ h1)]
  intro k _
  have h1 : (fun _ => k 0) = k := funext fun i => congrArg k (Subsingleton.elim _ _)
  exact h1 ▸ key (k 0)

namespace Splits

variable {L L₁ K K₁ N N₁ : ℕ} {E : GaussForm L K} {E₁ : GaussForm L₁ K₁}
  {a : Fin L₁ ⊕ Fin 1 ≃ Fin L} {b : Fin K₁ ⊕ Fin 1 ↪ Fin K} {d s : ℝ}
  {g : Fin N ↪ Fin K} {g₁ : Fin N₁ ↪ Fin K₁} {c : Fin N₁ ⊕ Fin 1 ≃ Fin N}

/-- **A tadpole factor can be split off.** -/
theorem val_tadpole (S : Splits E E₁ tadForm a b) (hL : ∀ i, g (c (.inl i)) = b (.inl (g₁ i)))
    (hR : ∀ i, g (c (.inr i)) = b (.inr i)) (hd : Irr d) (l₁ : E₁.Lines g₁ s)
    (v₁ : E₁.Valued g₁ d s) {n : Fin K → ℤ} (hn : Off g n) (h0 : ∀ h ∉ range b, n h = 0)
    (h1 : 1 ≤ n (b (.inr 0))) : E.val g d s n = E₁.val g₁ d s (fun h => n (b (.inl h))) *
      (Real.Gamma (n (b (.inr 0)) - d / 2) / Real.Gamma (n (b (.inr 0))) : ℝ) :=
  (S.isVal (g₂ := Function.Embedding.refl _) hL hR l₁ (lines_tadForm l₁.sq) h0
    (v₁.isVal (off_left (g₂ := Function.Embedding.refl _) hR hL hn))
    (isVal_tadpole hd l₁.sq h1)).val_eq hn

end Splits

end QED.DimReg.GaussForm
