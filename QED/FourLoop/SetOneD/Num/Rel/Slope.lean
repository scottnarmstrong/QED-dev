/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Slope
public import QED.FourLoop.SetOneD.Num.LabelLink

/-!
# Derivatives of the values of labels from kernel checks

`slope_of_checkD`: a checked derivative of a packed label (`GaussCert.checkD`) gives `Slope` for the
label, with explicit coefficients (`slopeComb`). `slope_rest`: the values at rest are constant.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.QuenchedLoop.Num

variable {P : Prob}

/-- The packed label `κ` stands for the label `l`, up to the factor `c`. -/
def Stands (P : Prob) (κ : ℕ) (c : ℝ) (l : Label) : Prop :=
  c ≠ 0 ∧ l.sector.loops = P.L ∧ ∀ d ∈ Dims, ∀ s, 0 < s → P.value d s κ = (c * l.val d s : ℝ)

/-- The combination of values of a checked derivative of the label `κ`. The packed label `κ`
stands for the label `lb κ` with the factor `c κ`. -/
noncomputable def slopeComb (q : Slp) (κ : ℕ) (den : List (ℕ × ℕ × ℤ))
    (E : List (ℕ × List (ℕ × ℕ × ℤ))) (c : ℕ → ℝ) (lb : ℕ → Label) : Comb :=
  E.map fun p => (fun d s => evL p.2 d s * c p.1 / (evL den d s * q.fac s * c κ),
    ⟨lb p.1, false⟩)

/-- The value of a point at rest does not depend on `s`. -/
theorem slope_rest (l : Label) : Slope ⟨l, true⟩ [] := fun d _ s _ => by
  have h : Point.val ⟨l, true⟩ d = fun _ => l.val d 0 / loopGamma d ^ l.sector.loops := by
    funext s
    simp [Point.val]
  rw [h]
  exact hasDerivAt_const s _

theorem evL_ofReal (l : List (ℕ × ℕ × ℤ)) (x y : ℝ) :
    evL l (x : ℂ) (y : ℂ) = (evL l x y : ℝ) := by
  induction l with
  | nil => simp [evL]
  | cons u l ih => simp only [evL, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; push_cast; rfl

/-- **The derivative of the value of a label** from a kernel check. -/
theorem slope_of_checkD (hP : ∀ d ∈ Dims, ∀ s, 0 < s → P.Good d s) {W D κ : ℕ} {T : T} {q : Slp}
    (hq : q.ok P = true) (hF : P.Fams q.k) {den : List (ℕ × ℕ × ℤ)}
    {E : List (ℕ × List (ℕ × ℕ × ℤ))} {l : List (Stp P)}
    (h : checkD W D T q κ den E l = true)
    (hden : ∀ d ∈ Dims, ∀ s : ℝ, 0 < s → evL den d s ≠ 0) {c : ℕ → ℝ} {lb : ℕ → Label}
    (hκ : Stands P κ (c κ) (lb κ)) (hE : ∀ p ∈ E, Stands P p.1 (c p.1) (lb p.1)) :
    Slope ⟨lb κ, false⟩ (slopeComb q κ den E c lb) := by
  intro d hd s hs
  obtain ⟨v, h1, h2⟩ := checkD_sound (hP d hd s hs) hs hq hF h
  obtain ⟨hc, hL, hval⟩ := hκ
  have h3 : HasDerivAt (fun s => c κ * (lb κ).val d s) v.re s := by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with s hs
    simp [hval d hd s hs]
  have h4 : (lb κ).val d = fun s => c κ * (lb κ).val d s / c κ := by
    funext s
    field_simp
  have h5 : HasDerivAt ((lb κ).val d) (v.re / c κ) s := by
    rw [h4]
    exact h3.div_const _
  have h6 : HasDerivAt (Point.val ⟨lb κ, false⟩ d) (v.re / c κ / loopGamma d ^ P.L) s := by
    rw [← hL]
    exact h5.div_const _
  refine h6.congr_deriv ?_
  -- the real part of the check
  have h7 : evL den d s * (q.fac s * v.re) =
      (E.map fun p => evL p.2 d s * (c p.1 * (lb p.1).val d s)).sum := by
    have h8 : (E.map fun p => evL p.2 (d : ℂ) (s : ℂ) * P.value d s p.1).sum =
        (((E.map fun p => evL p.2 d s * (c p.1 * (lb p.1).val d s)).sum : ℝ) : ℂ) := by
      refine Eq.trans ?_ (map_list_sum Complex.ofRealHom _).symm
      rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      rw [(hE p hp).2.2 d hd s hs, evL_ofReal]
      simp
    rw [h8, evL_ofReal] at h2
    have h9 := congrArg Complex.re h2
    rwa [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re] at h9
  have h10 := hden d hd s hs
  have h11 := (q.fac_pos hs).ne'
  have h12 : v.re = (E.map fun p => evL p.2 d s * (c p.1 * (lb p.1).val d s)).sum /
      (evL den d s * q.fac s) := by
    rw [← h7]
    field_simp
  rw [h12, Comb.val, slopeComb, List.map_map, div_div, div_div, div_eq_mul_inv,
    ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  simp only [Function.comp_apply, Point.val, (hE p hp).2.1, Bool.false_eq_true, ite_false,
    div_eq_mul_inv, mul_inv]
  ring

end QED.FourLoop.QuenchedLoop.Num
