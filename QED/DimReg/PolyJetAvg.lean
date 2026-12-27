/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.PolyJet
public import QED.DimReg.DilGamma
public import QED.DimReg.GaussExist

/-!
# From the parametric density with numerators to the symbols

`U` and `Φ` are homogeneous polynomials of the degrees `l` and `l + 1` with real coefficients,
positive and nonnegative on a face `g` of the variables. If the density with the derivatives of
order `k` of `U ^ (-d/2) exp (-Φ/U)` has the value `v`, then the density with the derivatives of
`Γ(d/2) (U + Φ) ^ (-d/2)` has the value `Γ(σ) v`, where `σ = (l + 1) d/2 - Σ m + Σ k`
(`hasVal_symbol`). Here `σ` may be negative.
-/

@[expose] public section

open MvPolynomial Set QED.DimReg.F3cJet QED.DimReg.DilVal QED.DimReg.Sector
open QED.DimReg.ThreeLoop (mellinZeroExtend mellinZeroExtend_apply mellinZeroExtend_off)
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.PolyJet

variable {N K : ℕ} {U Φ : MvPolynomial (Fin K) ℝ} {d : ℝ} {l : ℕ} {g : Fin N ↪ Fin K}

theorem continuous_extend (g : Fin N ↪ Fin K) :
    Continuous fun x : Fin N → ℝ => mellinZeroExtend g x := by
  refine continuous_pi fun b => ?_
  by_cases hb : b ∈ range g
  · obtain ⟨i, rfl⟩ := hb
    simpa only [mellinZeroExtend_apply] using continuous_apply i
  · simpa only [mellinZeroExtend_off g _ hb] using continuous_const

theorem extend_smul (g : Fin N ↪ Fin K) (t : ℝ) (x : Fin N → ℝ) :
    mellinZeroExtend g (fun i => t ^ (1 : ℤ) * x i) = t • mellinZeroExtend g x := by
  funext b
  by_cases hb : b ∈ range g
  · obtain ⟨i, rfl⟩ := hb
    simp [mellinZeroExtend_apply]
  · simp [mellinZeroExtend_off _ _ hb]

/-- **The conditions**: homogeneous polynomials, with signs on the face `g`. -/
structure Face (U Φ : MvPolynomial (Fin K) ℝ) (l : ℕ) (g : Fin N ↪ Fin K) : Prop where
  homU : ∀ (t : ℝ) (y : Fin K → ℝ), eval (t • y) U = t ^ l * eval y U
  homΦ : ∀ (t : ℝ) (y : Fin K → ℝ), eval (t • y) Φ = t ^ (l + 1) * eval y Φ
  posU : ∀ x ∈ orth (Fin N), 0 < eval (mellinZeroExtend g x) U
  nonnegΦ : ∀ x ∈ orth (Fin N), 0 ≤ eval (mellinZeroExtend g x) Φ

theorem Face.mem_dom (h : Face U Φ l g) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    mellinZeroExtend g x ∈ dom U Φ :=
  ⟨h.posU x hx, add_pos_of_pos_of_nonneg (h.posU x hx) (h.nonnegΦ x hx)⟩

/-- The factor after a dilation. -/
theorem Face.insPow_smul_point (h : Face U Φ l g) (k : Fin K → ℕ) {t : ℝ} (ht : 0 < t)
    {y : Fin K → ℝ} (hy : y ∈ dom U Φ) :
    insPow k (gaussO U Φ d (some 1)) (t • y) = ((t : ℂ) ^ (∑ b, k b))⁻¹ *
      (((t ^ (-(l * (d / 2))) : ℝ) : ℂ) * insPow k (gaussO U Φ d (some t)) y) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ ht'), ← insPow_smul]
  refine insPow_congr (isOpen_dom U Φ) _ (fun y hy => ?_) k y hy
  have hu := hy.1
  have h1 : t ^ (l + 1) * eval y Φ / (t ^ l * eval y U) = t * eval y Φ / eval y U := by
    field_simp
    ring
  simp only [gaussO, rep, factor, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h.homU, h.homΦ, map_one, one_mul, pow_zero, mul_one, Nat.cast_zero, sub_zero, add_zero, h1]
  rw [Real.mul_rpow (by positivity) hu.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_neg,
    ← Complex.ofReal_mul, mul_assoc]

/-- The product of the powers of the parameters, with the Gamma factors. -/
noncomputable def pref (m : Fin N → ℤ) (x : Fin N → ℝ) : ℂ :=
  ∏ i, (x i : ℂ) ^ (m i - 1) * (Complex.Gamma (m i))⁻¹

theorem continuousOn_pref (m : Fin N → ℤ) : ContinuousOn (pref m) (orth (Fin N)) :=
  continuousOn_finsetProd _ fun i _ =>
    ((Complex.continuous_ofReal.comp (continuous_apply i)).continuousOn.zpow₀ _
      fun _ hx => Or.inl (Complex.ofReal_ne_zero.2 (mem_orth.1 hx i).ne')).mul continuousOn_const

theorem continuousOn_eval (P : MvPolynomial (Fin K) ℝ) (g : Fin N ↪ Fin K) :
    ContinuousOn (fun x => eval (mellinZeroExtend g x) P) (orth (Fin N)) :=
  ((MvPolynomial.continuous_eval P).comp (continuous_extend g)).continuousOn

/-- **The average over the dilations of the density with numerators.** -/
theorem Face.hasVal_symbol (h : Face U Φ l g) (h0 : 0 < d) (hd : Irr d) (m : Fin N → ℤ)
    (k : Fin K → ℕ) {v : ℂ}
    (hv : HasVal (fun x => pref m x * insPow k (gaussO U Φ d (some 1)) (mellinZeroExtend g x)) v) :
    HasVal (fun x => pref m x * (Real.Gamma (d / 2) * ((-1) ^ (∑ b, k b) *
        jetEv (total U Φ) (d / 2) (fun b => (mellinZeroExtend g x b : ℂ))
          (jetPow (total U Φ) k 1))))
      (Real.Gamma ((l + 1) * (d / 2) - ∑ i, (m i : ℝ) + ∑ b, (k b : ℝ)) * v) := by
  set σ : ℝ := (l + 1) * (d / 2) - ∑ i, (m i : ℝ) + ∑ b, (k b : ℝ) with hσ
  obtain ⟨L, hL⟩ := exists_rep U Φ h0 k
  let c (p : MvPolynomial (Fin K) ℝ × ℕ × ℕ) (x : Fin N → ℝ) : ℂ :=
    pref m x * ((eval (mellinZeroExtend g x) p.1 *
      eval (mellinZeroExtend g x) U ^ (-(d / 2) - p.2.1) : ℝ) : ℂ)
  let r (x : Fin N → ℝ) : ℝ := eval (mellinZeroExtend g x) Φ / eval (mellinZeroExtend g x) U
  have hr : ∀ x ∈ orth (Fin N), 0 ≤ r x := fun x hx =>
    div_nonneg (h.nonnegΦ x hx) (h.posU x hx).le
  have hray : Rays (fun x => pref m x * insPow k (gaussO U Φ d (some 1)) (mellinZeroExtend g x))
      (d / 2 - σ) (L.map fun p => (c p, p.2.2)) r := by
    intro x hx t ht
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    have h1 : t ^ (d / 2 - σ) = t ^ (∑ _i : Fin N, (1 : ℤ)) * t ^ (∑ i, (m i - 1)) *
        (t ^ (∑ b, k b))⁻¹ * t ^ (-(l * (d / 2))) := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_neg ht.le,
        ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1
      rw [hσ]
      push_cast
      rw [Finset.sum_sub_distrib]
      ring
    have h2 : pref m (fun i => t ^ (1 : ℤ) * x i) = (t : ℂ) ^ (∑ i, (m i - 1)) * pref m x := by
      simp only [pref, zpow_one, Complex.ofReal_mul, mul_zpow, mul_assoc,
        Finset.prod_mul_distrib, prod_zpow_eq ht']
    have h3 : (rep U Φ d L (some t) (mellinZeroExtend g x) : ℂ) * pref m x =
        ((Real.exp (-(t * r x)) : ℝ) : ℂ) *
          ((L.map fun p => (c p, p.2.2)).map fun p => p.1 x * (t : ℂ) ^ p.2).sum := by
      rw [rep, List.map_map]
      clear hL
      induction L with
      | nil => simp
      | cons p L ih =>
        simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, add_mul, mul_add]
        rw [ih]
        congr 1
        simp only [Function.comp_apply, factor, c, r, mul_div_assoc]
        push_cast
        ring
    rw [dil, extend_smul, h2, h.insPow_smul_point k ht (h.mem_dom hx),
      hL _ _ (h.mem_dom hx), Complex.ofReal_mul, h1]
    generalize ((Real.exp (-(t * r x)) : ℝ) : ℂ) = e at h3 ⊢
    push_cast
    linear_combination (t : ℂ) ^ (∑ _i : Fin N, (1 : ℤ)) * (t : ℂ) ^ (∑ i, (m i - 1)) *
      ((t : ℂ) ^ (∑ b, k b))⁻¹ * ((t ^ (-(l * (d / 2))) : ℝ) : ℂ) * h3
  have hc : ∀ p ∈ L.map (fun p => (c p, p.2.2)), ContinuousOn p.1 (orth (Fin N)) := by
    intro p hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    exact (continuousOn_pref m).mul (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_eval _ g).mul ((continuousOn_eval U g).rpow_const fun x hx =>
        Or.inl (h.posU x hx).ne')))
  have hrc : ContinuousOn r (orth (Fin N)) :=
    (continuousOn_eval Φ g).div (continuousOn_eval U g) fun x hx => (h.posU x hx).ne'
  have hg : ContinuousOn (fun x => pref m x *
      insPow k (gaussO U Φ d (some 1)) (mellinZeroExtend g x)) (orth (Fin N)) := by
    have h4 : ContinuousOn (fun x => (Real.exp (-(1 * r x)) : ℂ) *
        ((L.map fun p => (c p, p.2.2)).map fun p => p.1 x).sum) (orth (Fin N)) := by
      refine (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul hrc).neg.rexp).mul ?_
      generalize L.map (fun p => (c p, p.2.2)) = L' at hc
      induction L' with
      | nil => simpa using continuousOn_const
      | cons p L' ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (hc p List.mem_cons_self).add (ih fun q hq => hc q (List.mem_cons_of_mem _ hq))
    refine h4.congr fun x hx => ?_
    have h5 := hray x hx 1 one_pos
    simpa [dil] using h5
  have hσ' : ∀ j : ℕ, σ ≠ -j := fun j hj => by
    have h5 : (d : ℂ) = ((2 * ((∑ i, m i : ℤ) - (∑ b, k b : ℕ) - j) / (l + 1) : ℚ) : ℂ) := by
      have h6 : d = 2 * (∑ i, (m i : ℝ) - ∑ b, (k b : ℝ) - j) / (l + 1) := by
        have : (l : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        rw [hσ] at hj
        linarith
      rw [h6]
      push_cast
      rfl
    exact hd _ h5
  refine (hasVal_gammaSum (half_pos h0) hσ' hray hc hrc hr hg hv).congr fun x hx => ?_
  have hU := h.posU x hx
  have hG := (h.mem_dom hx).2
  rw [← insPow_none U Φ k (h.mem_dom hx), hL _ _ (h.mem_dom hx), gammaSum, rep, List.map_map]
  clear hL hray hc
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, mul_add, ih, Function.comp_apply]
    congr 1
    have h6 : (1 + r x) ^ (-(d / 2 + p.2.2)) = eval (mellinZeroExtend g x) U ^ (d / 2 + p.2.2) *
        (eval (mellinZeroExtend g x) U + eval (mellinZeroExtend g x) Φ) ^ (-(d / 2 + p.2.2)) := by
      rw [show 1 + r x = (eval (mellinZeroExtend g x) U + eval (mellinZeroExtend g x) Φ) /
          eval (mellinZeroExtend g x) U by simp only [r]; field_simp,
        Real.div_rpow hG.le hU.le, Real.rpow_neg hU.le, div_inv_eq_mul, mul_comm]
    have h7 : eval (mellinZeroExtend g x) U ^ ((p.2.2 : ℝ) - p.2.1) =
        eval (mellinZeroExtend g x) U ^ (-(d / 2) - p.2.1) *
          eval (mellinZeroExtend g x) U ^ (d / 2 + p.2.2) := by
      rw [← Real.rpow_add hU]; congr 1; ring
    simp only [c, factor, h6, h7]
    push_cast
    ring

end QED.DimReg.PolyJet
end
