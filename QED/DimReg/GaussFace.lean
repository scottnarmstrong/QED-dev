/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussJet

/-!
# The two polynomials of a Gaussian form on a face of its lines

`GaussForm.phi` is the second polynomial of a form, with all variables. If the first polynomial is
positive and the second one is not negative on a set `g'` of lines, then the value of a label that
is positive on `g'` and nonpositive off `g'` is `jetJ` (`GaussForm.val_eq_jetJ`). The value is
defined with a larger set of lines `g`, so powers at most `0` are allowed on the lines.
-/

@[expose] public section

open MvPolynomial Set Matrix QED.DimReg.F3cJet QED.DimReg.DilVal QED.DimReg.Sector
open QED.DimReg.ThreeLoop (mellinZeroExtend mellinZeroExtend_apply mellinZeroExtend_off)
open QED.DimReg.TwoLoopSESector (Irr)
open QED.DimReg.LineCont QED.DimReg.LineCont.JetBound QED.DimReg.PolyJet

namespace QED.DimReg.GaussForm

variable {L K N M : ℕ} (E : GaussForm L K) (s : ℝ)

/-- **The second polynomial** `U Σ m_h y_h + s V`. -/
noncomputable def phi : MvPolynomial (Fin K) ℝ :=
  E.polyU * ∑ h, C (E.m h) * X h + C s * E.polyV

theorem eval_phi (y : Fin K → ℝ) :
    eval y (E.phi s) = eval y E.polyU * ∑ h, E.m h * y h + s * eval y E.polyV := by
  simp [phi]

theorem Q_smul (t : ℝ) (y : Fin K → ℝ) : E.Q (t • y) = t • E.Q y := by
  simp only [Q, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

theorem eval_smul_polyU (t : ℝ) (y : Fin K → ℝ) :
    eval (t • y) E.polyU = t ^ L * eval y E.polyU := by
  rw [eval_polyU, eval_polyU, Q_smul]
  have h : loopBlock (t • E.Q y) = t • loopBlock (E.Q y) := rfl
  rw [h, det_smul, Fintype.card_fin]

theorem eval_smul_polyV (t : ℝ) (y : Fin K → ℝ) :
    eval (t • y) E.polyV = t ^ (L + 1) * eval y E.polyV := by
  rw [eval_polyV, eval_polyV, Q_smul, det_smul, Fintype.card_fin]

theorem eval_smul_phi (t : ℝ) (y : Fin K → ℝ) :
    eval (t • y) (E.phi s) = t ^ (L + 1) * eval y (E.phi s) := by
  have h : ∑ h, E.m h * (t • y) h = t * ∑ h, E.m h * y h := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [eval_phi, eval_phi, h, eval_smul_polyU, eval_smul_polyV]
  ring

variable {E s} {d : ℝ}

/-- The Gaussian factor by the two polynomials. -/
theorem gauss_eq_gaussO (hE : ∀ h, (E.B h).IsSymm) {y : Fin K → ℝ} (hy : 0 < eval y E.polyU) :
    (E.gauss d s y : ℂ) = gaussO E.polyU (E.phi s) d (some 1) y := by
  rw [E.gauss_eq_rep d s hE hy]
  simp only [gaussO, PolyJet.rep, rep, expo, factor, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, map_one, Nat.cast_zero, sub_zero, one_mul, add_zero, pow_zero, mul_one]
  have h1 : eval y (E.phi s) / eval y E.polyU =
      ∑ h, y h * E.m h + s * (eval y E.polyV / eval y E.polyU) := by
    rw [eval_phi, add_div, mul_div_cancel_left₀ _ hy.ne', mul_div_assoc]
    simp only [mul_comm]
  rw [h1, neg_add']

/-- **The conditions on a face**: signs of the two polynomials. -/
theorem face_of_signs {g : Fin N ↪ Fin K}
    (hU : ∀ x ∈ orth (Fin N), 0 < eval (mellinZeroExtend g x) E.polyU)
    (hΦ : ∀ x ∈ orth (Fin N), 0 ≤ eval (mellinZeroExtend g x) (E.phi s)) :
    Face E.polyU (E.phi s) L g :=
  ⟨E.eval_smul_polyU, E.eval_smul_phi s, hU, hΦ⟩

/-- **The value of a label as a combination of continued integrals.** `g` are all lines, `J.g` the
variables with positive powers. -/
theorem val_eq_jetJ {X : Type*} {l : Filter X} {F : FacetFamily N} {A : WeightFamily.Params F l}
    (J : JetParams A K) {g : Fin M ↪ Fin K} (hg : range J.g ⊆ range g) (hl : E.Lines g s)
    (hv : E.Valued g d s) (h : Face E.polyU (E.phi s) L J.g) (hL : F.Lp = L + 1)
    (hdeg : ∀ β ∈ (total E.polyU (E.phi s)).support, ∑ b, β b ≤ L + 1)
    (h0 : 0 < d) (hd : Irr d) {x : X} (hx : A.y x = d) (hP : J.P x = total E.polyU (E.phi s))
    {n : Fin K → ℤ} (hn : ∀ i, 1 ≤ n (J.g i)) (hoff : ∀ b ∉ range J.g, n b ≤ 0) :
    E.val g d s n = J.jetJ n x := by
  have hl' : E.Lines J.g s := by
    refine ⟨hl.symm, fun i => ?_, fun i => ?_, fun _ => 1, fun _ => one_pos, ?_⟩
    · obtain ⟨j, hj⟩ := hg ⟨i, rfl⟩
      rw [← hj]
      exact hl.line j
    · obtain ⟨j, hj⟩ := hg ⟨i, rfl⟩
      rw [← hj]
      exact hl.mass j
    · rw [← eval_polyU]
      exact (h.posU _ (mem_orth.2 fun _ => one_pos)).ne'
  have h2 := (hv.val_sub h0 hl hl' hg hoff).2 (JetParams.negPart n) ⟨fun i => ?_, fun b hb => ?_⟩
  · refine h.val_eq_jetJ J hL hdeg h0 hd hx hP hn hoff (h2.congr fun z hz => ?_)
    have h3 : ∀ i, JetParams.negPart n (J.g i) = 0 := fun i => by
      have := hn i
      simp only [JetParams.negPart]
      omega
    have h4 := insPow_congr (PolyJet.isOpen_dom E.polyU (E.phi s)) 1
      (f := fun y => (E.gauss d s y : ℂ)) (g := gaussO E.polyU (E.phi s) d (some 1))
      (fun y hy => by rw [one_mul]; exact gauss_eq_gaussO hl.symm hy.1) (JetParams.negPart n) _
      (h.mem_dom hz)
    rw [dens, h4, one_mul, pref]
    simp only [h3, Nat.cast_zero, add_zero]
  · have := hn i
    omega
  · have := hoff b hb
    simp only [JetParams.negPart]
    omega

end QED.DimReg.GaussForm
end
