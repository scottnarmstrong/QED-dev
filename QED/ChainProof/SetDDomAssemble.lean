/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomKernel
public import QED.ChainProof.SetDDomTerm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the cancellation check to a uniform bound

If `domCheck` accepts a numerator in both orientations, the corresponding combination of
parametric derivatives of the Schwinger kernel has a uniform bound on the whole face. The two
orientations cover the cases `c ≤ a` and `a ≤ c`.
-/

public section

open Complex MvPolynomial
open QED.Algebra.IBPCert (Poly)
open QED.DimReg.ThreeLoop (symU3 symFE3)
open QED.ThreeLoopD.SetDCert (lbl)

namespace QED.ChainProof.SetDModel

/-- The Schwinger kernel. -/
@[expose] noncomputable def domKernel (d : ℂ) (z : Fin 9 → ℝ) : ℂ :=
  domSymanzik z (symU3 lbl) ^ (-(d / 2)) *
    exp (-domSymanzik z (symFE3 lbl) / domSymanzik z (symU3 lbl))

/-- The numerator applied to the kernel by negative derivatives. -/
@[expose] noncomputable def domDensity (l : List ((Fin 9 → ℕ) × Poly)) (d₀ d : ℂ)
    (z : Fin 9 → ℝ) : ℂ :=
  (l.map fun t => Poly.eval d₀ t.2 *
    ((List.finRange 9).foldr (fun i g => (domNeg i)^[t.1 i] g) (domKernel d)) z).sum

private theorem word_ten (P : DomRing) : domWord (X 10) P = X 10 * P := by
  rw [domWord_X, domLetter_apply, domDeriv_eq_zero rfl]
  exact add_zero _

private theorem word_coeff (c : Poly) (P : DomRing) :
    domWord (Poly.eval (X 10) c) P = Poly.eval (X 10) c * P := by
  induction c generalizing P with
  | nil => simp
  | cons a c ih =>
    rw [Poly.eval_cons, map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, ih, word_ten,
      map_intCast, add_mul, mul_assoc]
    congr 1
    rw [Module.End.intCast_apply, zsmul_eq_mul]

private theorem phi_ten (H d₀ : ℂ) (P : DomRing) (z : Fin 9 → ℝ) :
    domPhi H d₀ (X 10 * P) z = d₀ * domPhi H d₀ P z := by
  have h (f : DomHolo) : domAct (domCoef (domCoord z) H d₀) (X 10 * P) f =
      d₀ • domAct (domCoef (domCoord z) H d₀) P f := by
    have h2 : domAct (domCoef (domCoord z) H d₀) (X 10) = d₀ • 1 := domAct_natAdd _ 5
    rw [domAct_mul, h2, smul_one_mul]
    rfl
  rw [domPhi, h, domPhi, mul_left_comm]
  rfl

private theorem phi_coeff (H d₀ : ℂ) (c : Poly) (P : DomRing) (z : Fin 9 → ℝ) :
    domPhi H d₀ (Poly.eval (X 10) c * P) z = Poly.eval d₀ c * domPhi H d₀ P z := by
  induction c with
  | nil =>
    have h := domPhi_zsmul H d₀ 0 P z
    rw [zero_smul, Int.cast_zero, zero_mul] at h
    simpa using h
  | cons a c ih =>
    rw [Poly.eval_cons, Poly.eval_cons, add_mul, domPhi_add, mul_assoc, phi_ten, ih,
      ← zsmul_eq_mul, domPhi_zsmul]
    ring

private theorem phi_zero (H d₀ : ℂ) (z : Fin 9 → ℝ) : domPhi H d₀ 0 z = 0 := by
  have h := domPhi_zsmul H d₀ 0 0 z
  rwa [zero_smul, Int.cast_zero, zero_mul] at h

/-- The sum over the numerator is the value of one word. -/
theorem domDensity_eq {π : Fin 9 → Fin 9} (hπ : ∀ i, π (π i) = i) {d : ℂ} (d₀ : ℂ)
    (hK : ∀ z, domKernel d (z ∘ π) = domKernel d z) (l : List ((Fin 9 → ℕ) × Poly))
    {z : Fin 9 → ℝ} (hz : z ∘ π ∈ domOpen) :
    domDensity l d₀ d z = domPhi (d / 2) d₀ (domWord
      (l.map fun t => Poly.eval (X 10) t.2 * ∏ i, domLineVar (π i) ^ t.1 i).sum 1) (z ∘ π) := by
  have hf (w : Fin 9 → ℝ) (hw : w ∘ π ∈ domOpen) :
      domKernel d w = domPhi (d / 2) d₀ 1 (w ∘ π) := by
    rw [← hK, domKernel, domSymanzik_kernel _ d₀ hw]
  induction l with
  | nil => simp [domDensity, phi_zero]
  | cons t l ih =>
    rw [domDensity] at ih ⊢
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, map_add,
      LinearMap.add_apply, domPhi_add, map_mul, Module.End.mul_apply, word_coeff, phi_coeff,
      domNeg_foldr hπ (d / 2) d₀ hf t.1 _ z hz, ← Fin.prod_univ_def]

private theorem mirror_values (z : Fin 9 → ℝ) :
    domSigma (z ∘ domMirror) = domSigma z ∧ domA (z ∘ domMirror) = domC z ∧
      domC (z ∘ domMirror) = domA z ∧ domSize (z ∘ domMirror) = domSize z ∧
      domLogSum (z ∘ domMirror) = domLogSum z := by
  have hs : domSigma (z ∘ domMirror) = domSigma z := by
    change z 5 + z 7 + z 6 + z 8 = z 5 + z 6 + z 7 + z 8
    ring
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · rw [domA, domC, hs]
    change z 2 + z 4 + z 5 * z 7 / _ = _
    rfl
  · rw [domA, domC, hs]
    change z 0 + z 3 + z 5 * z 6 / _ = _
    rfl
  · change |Real.log (z 2)| + |Real.log (z 1)| + |Real.log (z 0)| + |Real.log (z 4)| +
      |Real.log (z 3)| + |Real.log (z 5)| + |Real.log (z 7)| + |Real.log (z 6)| = _
    unfold domSize
    ring
  · change Real.log (z 2) + Real.log (z 1) + Real.log (z 0) + Real.log (z 4) +
      Real.log (z 3) + Real.log (z 5) + Real.log (z 7) + Real.log (z 6) = _
    unfold domLogSum
    ring

private theorem mirror_degree (r : ℝ) (z : Fin 9 → ℝ) :
    domDegree r (z ∘ domMirror) = domDegree r z := by
  rw [domDegree, (mirror_values z).2.2.2.2, domDegree]
  change _ + Real.log (z 5) + Real.log (z 7) + Real.log (z 6) + _ = _
  ring

private theorem mirror_face {z : Fin 9 → ℝ} (hz : z ∈ domFace) : z ∘ domMirror ∈ domFace := by
  refine ⟨fun i hi => hz.1 _ fun h => hi ?_, hz.2⟩
  rw [← domMirror_involutive i, h]
  rfl

/-- The uniform bound for a numerator accepted in both orientations. -/
theorem domDensity_bound {l : List ((Fin 9 → ℕ) × Poly)}
    (h1 : domCheck (List.ofFn fun i : Fin 9 => (i : ℕ))
      (l.map fun t => (List.ofFn t.1, t.2)) = true)
    (h2 : domCheck (List.ofFn fun i => (domMirror i : ℕ))
      (l.map fun t => (List.ofFn t.1, t.2)) = true) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C, 0 ≤ C ∧ ∀ d₀ lam : ℂ, ‖d₀ - 4‖ ≤ 1 / 1000 → -(1 / 1000) ≤ lam.re → ‖lam‖ ≤ L →
      ∀ z ∈ domFace, Real.exp (domDegree lam.re z) * ‖domDensity l d₀ (d₀ + 10 * lam) z‖ ≤
        C * Real.exp (-(1 / 32) * domSize z) := by
  obtain ⟨C, hC, b1⟩ := domGood_bound hL (domCheck_sound (fun i => i) l h1)
  obtain ⟨D, hD, b2⟩ := domGood_bound hL (domCheck_sound domMirror l h2)
  refine ⟨C + D, add_nonneg hC hD, fun d₀ lam hd hl hlL z hz => ?_⟩
  have hE := (Real.exp_pos (-(1 / 32) * domSize z)).le
  rcases le_total (domC z) (domA z) with hc | hc
  · rw [domDensity_eq (π := fun i => i) (fun _ => rfl) d₀ (fun _ => rfl) l (domFace_open hz)]
    refine (b1 d₀ lam hd hl hlL z hz hc).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hE
  · have hm := mirror_face hz
    obtain ⟨-, m1, m2, m3, -⟩ := mirror_values z
    have hK (w : Fin 9 → ℝ) : domKernel (d₀ + 10 * lam) (w ∘ domMirror) =
        domKernel (d₀ + 10 * lam) w := by
      rw [domKernel, (domSymanzik_mirror w).1, (domSymanzik_mirror w).2, domKernel]
    rw [domDensity_eq domMirror_involutive d₀ hK l (domFace_open hm)]
    have h := b2 d₀ lam hd hl hlL _ hm (by rw [m1, m2]; exact hc)
    rw [mirror_degree, m3] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hE)

end QED.ChainProof.SetDModel
