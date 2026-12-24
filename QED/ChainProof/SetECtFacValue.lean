/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtFacInst
public import QED.ThreeLoopE.SetECtDensInt
public import QED.ThreeLoopE.SetECtNumDefs
public import QED.ThreeLoopE.SetECtNumCheck
import QED.ChainProof.SetECtFacLift
import Mathlib.Tactic.FinCases

/-!
# Contour values of the counterterm integrands are integrals of the factors of the density

A one- or two-loop contour value whose integrand is a combination `T` of labels times the regulated
photons is `I π²` or `I² π⁴` times the integral of `ctOne m T 4`, `ctTwoA m T 4` or
`ctTwoB m m' T 4` against the regulator, and this factor is integrable.

* `ctPhot`: a regulated photon times its denominator.
* `contourValue_ctTwoA`, `contourValue_ctTwoB`, `contourValue_ctOne`.
-/

public section

open Complex MeasureTheory
open QED.Algebra.IBPCert QED.Algebra.DiracTrace QED.ThreeLoopE
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetEShp (setERegulator)
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj QED.ChainProof.SetECrossDom
open QED.DimReg.DilVal

namespace QED.ChainProof.SetEThree

/-- A regulated photon times its denominator, in units of the electron mass. -/
@[expose] noncomputable def ctPhot (lam Lam : ℝ) (k : Fin 4 → ℂ) : ℂ :=
  dotV k k * ((dotV k k + (lam : ℂ) ^ 2)⁻¹ - (dotV k k + (Lam : ℂ) ^ 2)⁻¹)

/-! ### The labels on the padded lines -/

private theorem eval_pad2 {D : Fin 9 → ℂ} {D' : Fin 5 → ℂ} (h : D' = ![D 0, D 1, D 3, D 4, D 5])
    (T : LinComb) : LinComb.eval (seTraceEvalKiraLabel D) 4 (ctPad2 T) =
      LinComb.eval (seCtEvalKira D') 4 T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [LinComb.eval_cons, ← ih, ctPad2, List.map_cons, LinComb.eval_cons]
    congr 2
    subst h
    simp [seTraceEvalKiraLabel, seTraceEvalLabel, ThreeLoopD.SetDTrace.sdTraceEvalLabel,
      seCtEvalKira, Fin.prod_univ_succ]

private theorem eval_pad1 {D : Fin 9 → ℂ} {D' : Fin 2 → ℂ} (h : D' = ![D 0, D 3])
    (T : LinComb) : LinComb.eval (seTraceEvalKiraLabel D) 4 (ctPad1 T) =
      LinComb.eval (seCtEvalKira D') 4 T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [LinComb.eval_cons, ← ih, ctPad1, List.map_cons, LinComb.eval_cons]
    congr 2
    subst h
    simp [seTraceEvalKiraLabel, seTraceEvalLabel, ThreeLoopD.SetDTrace.sdTraceEvalLabel,
      seCtEvalKira, Fin.prod_univ_succ]

private theorem den_two_zero (w : Fin 3 → Fin 4 → ℂ) : seCtDen2 0 (w 0) (w 1) =
    ![denW 0 w 0, denW 0 w 1, denW 0 w 3, denW 0 w 4, denW 0 w 5] := by
  funext i
  fin_cases i <;> simp [seCtDen2, seCtMom2, denW, seTraceDen, seTraceMassSq, seTraceMomentum,
    seTraceMomentumCoeffs, Fin.sum_univ_four, sub_eq_add_neg, add_comm, add_assoc]

private theorem den_two_one (w : Fin 3 → Fin 4 → ℂ) : seCtDen2 1 (w 0) (w 1) =
    ![denW 7 w 0, denW 7 w 1, denW 7 w 3, denW 7 w 4, denW 7 w 6] := by
  funext i
  fin_cases i <;> simp [seCtDen2, seCtMom2, denW, seTraceDen, seTraceMassSq, seTraceMomentum,
    seTraceMomentumCoeffs, Fin.sum_univ_four, sub_eq_add_neg, add_comm, add_assoc]

private theorem den_one (w : Fin 3 → Fin 4 → ℂ) :
    seCtDen1 (w 0) = ![denW 0 w 0, denW 0 w 3] := by
  funext i
  fin_cases i <;> simp [seCtDen1, denW, seTraceDen, seTraceMassSq, seTraceMomentum,
    seTraceMomentumCoeffs, Fin.sum_univ_four, sub_eq_add_neg, add_comm]

/-! ### The photon parameters -/

private theorem integral_orth_two {g : ℝ × ℝ → ℂ} {G : (Fin 2 → ℝ) → ℂ}
    (h : ∀ a, G a = g (a 0, a 1)) (hG : IntegrableOn G (orth (Fin 2))) :
    IntegrableOn g (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      ∫ a in orth (Fin 2), G a = ∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0, g p := by
  have h2 : orth (Fin 2) = MeasurableEquiv.finTwoArrow ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi 0) := by
    ext x; simp [mem_orth, Fin.forall_fin_two]
  obtain rfl : G = g ∘ MeasurableEquiv.finTwoArrow := funext h
  have hm := volume_preserving_finTwoArrow ℝ
  rw [h2] at hG ⊢
  exact ⟨(hm.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).1 hG,
    hm.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) g _⟩

private theorem integral_orth_one {g : ℝ → ℂ} {G : (Fin 1 → ℝ) → ℂ}
    (h : ∀ a, G a = g (a 0)) (hG : IntegrableOn G (orth (Fin 1))) :
    IntegrableOn g (Set.Ioi 0) ∧ ∫ a in orth (Fin 1), G a = ∫ p in Set.Ioi 0, g p := by
  have h2 : orth (Fin 1) = MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Set.Ioi (0 : ℝ) := by
    ext x; simp [mem_orth]
  obtain rfl : G = g ∘ MeasurableEquiv.funUnique (Fin 1) ℝ := funext h
  have hm := volume_preserving_funUnique (Fin 1) ℝ
  rw [h2] at hG ⊢
  exact ⟨(hm.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).1 hG,
    hm.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) g _⟩

/-! ### The values -/

section Values

variable {M mγ Λ σ : ℝ}

private theorem exists_shift (h0 : 0 < σ) (h1 : σ < 1) (h2 : σ < mγ / M) :
    ∃ δ, ShiftThree (mγ / M) (Fin.snoc (fun _ : Fin 2 => σ) δ : Fin 3 → ℝ) ∧
      ShiftThree (mγ / M) (Fin.snoc (Fin.snoc (fun _ : Fin 1 => σ) δ : Fin 2 → ℝ) δ) := by
  obtain ⟨δ, h3, h4, h5⟩ : ∃ δ, 0 < δ ∧ δ ≤ σ ∧ δ ≤ 1 - σ :=
    ⟨min σ (1 - σ), lt_min h0 (by linarith), min_le_left _ _, min_le_right _ _⟩
  refine ⟨δ, ⟨fun s => ?_, ?_⟩, ⟨fun s => ?_, ?_⟩⟩
  · fin_cases s <;> simp [Fin.snoc] <;> constructor <;> linarith
  · simp [Fin.sum_univ_three, Fin.snoc]; linarith
  · fin_cases s <;> simp [Fin.snoc] <;> constructor <;> linarith
  · simp [Fin.sum_univ_three, Fin.snoc]; linarith

private theorem fac_twoA {m : ℤ} (hm : m ∈ [1, 2, 3]) :
    ctFac [m, m, m] * (∏ j : Fin (2 + 3),
    ((ctNu 1 [1, 1, 0, m, m, m] ((![0, 1, 3, 4, 5] : Fin 5 → Fin 9) j) - 1).factorial : ℂ)) =
      1 := by
  have h : ∀ m ∈ [(1 : ℤ), 2, 3], ∏ j : Fin (2 + 3), (ctNu 1 [1, 1, 0, m, m, m]
      ((![0, 1, 3, 4, 5] : Fin 5 → Fin 9) j) - 1).factorial = (m - 1).toNat.factorial ^ 3 := by
    decide
  have h1 : (((m - 1).toNat.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← Nat.cast_prod, h m hm, ctFac]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.cast_pow]
  field_simp

private theorem fac_twoB {m : ℤ} (hm : m ∈ [1, 2, 3]) : ctFac [m + 1, m] * (∏ j : Fin (2 + 2),
    ((ctNu (Equiv.swap 5 6) [1, 1, 0, m + 1, m] ((![0, 1, 3, 4] : Fin 4 → Fin 9) j) - 1).factorial :
      ℂ)) = 1 := by
  have h : ∀ m ∈ [(1 : ℤ), 2, 3], ∏ j : Fin (2 + 2), (ctNu (Equiv.swap 5 6) [1, 1, 0, m + 1, m]
      ((![0, 1, 3, 4] : Fin 4 → Fin 9) j) - 1).factorial =
        (m + 1 - 1).toNat.factorial * (m - 1).toNat.factorial := by decide
  have h1 : ∀ k : ℤ, (((k - 1).toNat.factorial : ℕ) : ℂ) ≠ 0 := fun k =>
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 := h1 (m + 1)
  have h3 := h1 m
  rw [← Nat.cast_prod, h m hm, ctFac]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.cast_mul]
  field_simp

private theorem fac_one {m : ℤ} (hm : m ∈ [1, 2, 3, 4]) : ctFac [m] * (∏ j : Fin (1 + 1),
    ((ctNu 1 [1, 0, 0, m] ((![0, 3] : Fin 2 → Fin 9) j) - 1).factorial : ℂ)) = 1 := by
  have h : ∀ m ∈ [(1 : ℤ), 2, 3, 4], ∏ j : Fin (1 + 1), (ctNu 1 [1, 0, 0, m]
      ((![0, 3] : Fin 2 → Fin 9) j) - 1).factorial = (m - 1).toNat.factorial := by decide
  have h1 : (((m - 1).toNat.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← Nat.cast_prod, h m hm, ctFac]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  field_simp

private theorem reg_two (a : Fin 2 → ℝ) : (setERegulator Finset.univ M (mγ, Λ) a : ℂ) =
    (ctReg (mγ / M) (Λ / M) (a 0) : ℂ) * ctReg (mγ / M) (Λ / M) (a 1) := by
  simp [setERegulator, ctReg]

private theorem reg_one (a : Fin 1 → ℝ) : (setERegulator Finset.univ M (mγ, Λ) a : ℂ) =
    (ctReg (mγ / M) (Λ / M) (a 0) : ℂ) := by simp [setERegulator, ctReg]

private theorem pi_ne : I * (Real.pi : ℂ) ^ 2 ≠ 0 :=
  mul_ne_zero I_ne_zero (pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero))

/-- **The `f2a` part of a two-loop constant.** -/
theorem contourValue_ctTwoA (hM : 0 < M) (hmγ : 0 < mγ) (hΛ : mγ < Λ) (h0 : 0 < σ) (h1 : σ < 1)
    (h2 : σ < mγ / M) {m : ℤ} (hm : m ∈ [1, 2, 3]) {T : LinComb}
    (hT : (ctPad2 T).all (ctOk {0, 1, 2, 3, 4, 5} [1, 1, 0, m, m, m]) = true)
    {R : (Fin 2 → Fin 4 → ℝ) → ℂ} {v : ℂ} (h : ContourValue (fun _ => σ) R v)
    (hR : ∀ k, (∀ i, seCtDen2 0 (cx (k 0)) (cx (k 1)) i ≠ 0) → R k =
      LinComb.eval (seCtEvalKira (seCtDen2 0 (cx (k 0)) (cx (k 1)))) 4 T *
        (ctPhot (mγ / M) (Λ / M) (cx (k 0)) * ctPhot (mγ / M) (Λ / M) (cx (k 1)))) :
    CtTwoInt (mγ / M) (Λ / M) (ctTwoA m T 4) ∧ v = I ^ 2 * (Real.pi : ℂ) ^ 4 *
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), ((ctReg (mγ / M) (Λ / M) p.1 : ℂ) *
        ctReg (mγ / M) (Λ / M) p.2) * ctTwoA m T 4 p.1 p.2 := by
  obtain ⟨δ, hδ, -⟩ := exists_shift h0 h1 h2
  obtain ⟨g1, g2⟩ := (ctCase_twoA hm).value hT hM hmγ hΛ hδ (h.gauss δ) fun ℓ hD => by
    have hp : ∀ c, denW 0 (fun s => cx (ℓ s)) (phLine c) = dotV (cx (ℓ c)) (cx (ℓ c)) :=
      fun c => den_photon 0 _ c
    have hd := den_two_zero fun s => cx (ℓ s)
    rw [hR _ fun i => ?_, CtCase.integrand, show ({0, 1} : Finset (Fin 3))ᶜ = {2} by decide,
      Finset.sum_singleton, Finset.prod_pair (by decide), hp, hp, hp,
      eval_pad2 (D := fun i => denW 0 (fun s => cx (ℓ s)) ((1 : Equiv.Perm (Fin 9)) i)) hd]
    · simp only [ctPhot]
      change _ * _ * exp (-dotV (cx (ℓ 2)) (cx (ℓ 2))) = _
      exact mul_right_comm _ _ _
    · change seCtDen2 0 (cx (ℓ 0)) (cx (ℓ 1)) i ≠ 0
      rw [hd]
      fin_cases i <;> exact hD _
  have h3 := g1.const_mul (ctFac [m, m, m])
  obtain ⟨g3, g4⟩ := integral_orth_two (g := fun p => ((ctReg (mγ / M) (Λ / M) p.1 : ℂ) *
    ctReg (mγ / M) (Λ / M) p.2) * ctTwoA m T 4 p.1 p.2) (fun a => by
      rw [reg_two, ctTwoA, ctPadTwo]; ring) h3
  refine ⟨g3, ?_⟩
  rw [integral_const_mul] at g4
  refine mul_right_cancel₀ pi_ne ?_
  linear_combination ctFac [m, m, m] * g2 - v * (I * (Real.pi : ℂ) ^ 2) * fac_twoA hm +
    I ^ 3 * (Real.pi : ℂ) ^ 6 * g4

/-- **The `f2b` part of a two-loop constant.** -/
theorem contourValue_ctTwoB (hM : 0 < M) (hmγ : 0 < mγ) (hΛ : mγ < Λ) (h0 : 0 < σ) (h1 : σ < 1)
    (h2 : σ < mγ / M) {m : ℤ} (hm : m ∈ [1, 2, 3]) {T : LinComb}
    (hT : (ctPad2 T).all (ctOk {0, 1, 2, 3, 4, 5} [1, 1, 0, m + 1, m]) = true)
    {R : (Fin 2 → Fin 4 → ℝ) → ℂ} {v : ℂ} (h : ContourValue (fun _ => σ) R v)
    (hR : ∀ k, (∀ i, seCtDen2 1 (cx (k 0)) (cx (k 1)) i ≠ 0) → R k =
      LinComb.eval (seCtEvalKira (seCtDen2 1 (cx (k 0)) (cx (k 1)))) 4 T *
        (ctPhot (mγ / M) (Λ / M) (cx (k 0)) * ctPhot (mγ / M) (Λ / M) (cx (k 1)))) :
    CtTwoInt (mγ / M) (Λ / M) (ctTwoB (m + 1) m T 4) ∧ v = I ^ 2 * (Real.pi : ℂ) ^ 4 *
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), ((ctReg (mγ / M) (Λ / M) p.1 : ℂ) *
        ctReg (mγ / M) (Λ / M) p.2) * ctTwoB (m + 1) m T 4 p.1 p.2 := by
  obtain ⟨δ, hδ, -⟩ := exists_shift h0 h1 h2
  obtain ⟨g1, g2⟩ := (ctCase_twoB hm).value hT hM hmγ hΛ hδ (h.gauss δ) fun ℓ hD => by
    have hp : ∀ c, denW 7 (fun s => cx (ℓ s)) (phLine c) = dotV (cx (ℓ c)) (cx (ℓ c)) :=
      fun c => den_photon 7 _ c
    have hd := den_two_one fun s => cx (ℓ s)
    have hd' : seCtDen2 1 (cx (ℓ 0)) (cx (ℓ 1)) = ![denW 7 (fun s => cx (ℓ s)) (Equiv.swap 5 6 0),
        denW 7 (fun s => cx (ℓ s)) (Equiv.swap 5 6 1),
        denW 7 (fun s => cx (ℓ s)) (Equiv.swap 5 6 3),
        denW 7 (fun s => cx (ℓ s)) (Equiv.swap 5 6 4),
        denW 7 (fun s => cx (ℓ s)) (Equiv.swap 5 6 5)] := hd
    rw [hR _ fun i => ?_, CtCase.integrand, show ({0, 1} : Finset (Fin 3))ᶜ = {2} by decide,
      Finset.sum_singleton, Finset.prod_pair (by decide), hp, hp, hp,
      eval_pad2 (D := fun i => denW 7 (fun s => cx (ℓ s)) (Equiv.swap 5 6 i)) hd']
    · simp only [ctPhot]
      change _ * _ * exp (-dotV (cx (ℓ 2)) (cx (ℓ 2))) = _
      exact mul_right_comm _ _ _
    · change seCtDen2 1 (cx (ℓ 0)) (cx (ℓ 1)) i ≠ 0
      rw [hd]
      fin_cases i <;> exact hD _
  have h3 := g1.const_mul (ctFac [m + 1, m])
  obtain ⟨g3, g4⟩ := integral_orth_two (g := fun p => ((ctReg (mγ / M) (Λ / M) p.1 : ℂ) *
    ctReg (mγ / M) (Λ / M) p.2) * ctTwoB (m + 1) m T 4 p.1 p.2) (fun a => by
      rw [reg_two, ctTwoB, ctPadTwo]; ring) h3
  refine ⟨g3, ?_⟩
  rw [integral_const_mul] at g4
  refine mul_right_cancel₀ pi_ne ?_
  linear_combination ctFac [m + 1, m] * g2 - v * (I * (Real.pi : ℂ) ^ 2) * fac_twoB hm +
    I ^ 3 * (Real.pi : ℂ) ^ 6 * g4

/-- **A one-loop constant.** -/
theorem contourValue_ctOne (hM : 0 < M) (hmγ : 0 < mγ) (hΛ : mγ < Λ) (h0 : 0 < σ) (h1 : σ < 1)
    (h2 : σ < mγ / M) {m : ℤ} (hm : m ∈ [1, 2, 3, 4]) {T : LinComb}
    (hT : (ctPad1 T).all (ctOk {0, 1, 2, 3} [1, 0, 0, m]) = true)
    {R : (Fin 1 → Fin 4 → ℝ) → ℂ} {v : ℂ} (h : ContourValue (fun _ => σ) R v)
    (hR : ∀ k, (∀ i, seCtDen1 (cx (k 0)) i ≠ 0) → R k =
      LinComb.eval (seCtEvalKira (seCtDen1 (cx (k 0)))) 4 T *
        ctPhot (mγ / M) (Λ / M) (cx (k 0))) :
    CtOneInt (mγ / M) (Λ / M) (ctOne m T 4) ∧ v = I * (Real.pi : ℂ) ^ 2 *
      ∫ x in Set.Ioi (0 : ℝ), (ctReg (mγ / M) (Λ / M) x : ℂ) * ctOne m T 4 x := by
  obtain ⟨δ, -, hδ⟩ := exists_shift h0 h1 h2
  obtain ⟨g1, g2⟩ := (ctCase_one hm).value hT hM hmγ hΛ hδ ((h.gauss δ).gauss δ) fun ℓ hD => by
    have hp : ∀ c, denW 0 (fun s => cx (ℓ s)) (phLine c) = dotV (cx (ℓ c)) (cx (ℓ c)) :=
      fun c => den_photon 0 _ c
    have hd := den_one fun s => cx (ℓ s)
    rw [hR _ fun i => ?_, CtCase.integrand, show ({0} : Finset (Fin 3))ᶜ = {1, 2} by decide,
      Finset.sum_pair (by decide), Finset.prod_singleton, hp, hp, hp,
      eval_pad1 (D := fun i => denW 0 (fun s => cx (ℓ s)) ((1 : Equiv.Perm (Fin 9)) i)) hd]
    · simp only [ctPhot]
      change _ * _ * exp (-dotV (cx (ℓ 1)) (cx (ℓ 1))) * exp (-dotV (cx (ℓ 2)) (cx (ℓ 2))) = _
      rw [neg_add, exp_add]
      have key : ∀ x p a b : ℂ, x * p * a * b = x * (a * b) * p := fun x p a b => by ring
      exact key _ _ _ _
    · change seCtDen1 (cx (ℓ 0)) i ≠ 0
      rw [hd]
      fin_cases i <;> exact hD _
  have h3 := g1.const_mul (ctFac [m])
  obtain ⟨g3, g4⟩ := integral_orth_one (g := fun x => (ctReg (mγ / M) (Λ / M) x : ℂ) *
    ctOne m T 4 x) (fun a => by rw [reg_one, ThreeLoopE.ctOne, ctPadOne]; ring) h3
  refine ⟨g3, ?_⟩
  rw [integral_const_mul] at g4
  refine mul_right_cancel₀ (mul_ne_zero pi_ne pi_ne) ?_
  linear_combination ctFac [m] * g2 - v * (I * (Real.pi : ℂ) ^ 2) ^ 2 * fac_one hm +
    I ^ 3 * (Real.pi : ℂ) ^ 6 * g4

end Values

end QED.ChainProof.SetEThree

end
