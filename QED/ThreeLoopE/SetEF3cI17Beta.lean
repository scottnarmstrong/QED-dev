/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.Basic
import QED.DimReg.BetaPrimeNested
import QED.DimReg.ThreeLoopVal8Dirichlet

/-!
# The Lee–Pomeransky integral of the on-shell banana with three photons

For the massive line `a` and the photons `b, c, d` the Lee–Pomeransky polynomial of `I₁₇` is
`b c d + a (1 + a) (b c + b d + c d)`. Integrating `d`, `c`, `b`, `a` in this order gives four
Beta integrals (`f3cI17Integral`), for independent complex powers.
-/

public section

open Complex MeasureTheory Set QED.DimReg QED.DimReg.ThreeLoop

namespace QED.ThreeLoopE

/-- The Lee–Pomeransky polynomial of `I₁₇`, parameters on `D₃, D₆, D₇, D₈`. -/
@[expose]
def f3cI17Active (x : Fin 4 → ℝ) : ℝ :=
  x 1 * x 2 * x 3 + x 0 * (1 + x 0) * (x 1 * x 2 + x 1 * x 3 + x 2 * x 3)

theorem f3cI17Active_pos (x : Fin 4 → ℝ) (hx : x ∈ posOrthant 4) : 0 < f3cI17Active x := by
  have p := mem_posOrthant.mp hx
  have h0 := p 0
  have h1 := p 1
  have h2 := p 2
  have h3 := p 3
  unfold f3cI17Active
  positivity

private theorem i17Fiber {N : ℕ} {a b : ℂ} {f : (Fin (N + 1) → ℝ) → ℂ}
    {g A : (Fin N → ℝ) → ℂ} {c : (Fin N → ℝ) → ℝ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hf : Measurable f)
    (hc : ∀ x ∈ posOrthant N, 0 < c x)
    (hF : ∀ t : ℝ, 0 < t → ∀ x ∈ posOrthant N,
      f (Fin.snoc x t) = A x * betaPrimeIntegrand a b (c x) t)
    (hg : ∀ x ∈ posOrthant N, A x * ((c x : ℝ) : ℂ) ^ (-a) = g x)
    (hI : IntegrableOn g (posOrthant N)) :
    IntegrableOn f (posOrthant (N + 1)) ∧
      (∫ x in posOrthant (N + 1), f x) =
        (∫ x in posOrthant N, g x) * (Gamma a * Gamma b / Gamma (a + b)) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × (Fin N → ℝ) => f (Fin.snoc z.2 z.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (posOrthant N))) :=
    (hf.comp (measurable_snoc_swap N)).aestronglyMeasurable
  have hi := hI.congr_fun (fun x hx => (hg x hx).symm) (measurableSet_posOrthant N)
  refine ⟨integrableOn_posOrthant_snoc.mpr
    (integrableOn_prod_betaPrime (measurableSet_posOrthant N) ha hb hm hc hF hi), ?_⟩
  rw [setIntegral_posOrthant_snoc,
    integral_prod_betaPrime (measurableSet_posOrthant N) ha hb hm hc hF hi,
    setIntegral_congr_fun (measurableSet_posOrthant N) hg]

private def i17K (t : ℝ) : ℝ := t * (1 + t)

private theorem i17K_pos {t : ℝ} (ht : 0 < t) : 0 < i17K t := by
  unfold i17K
  positivity

private noncomputable def i17Base3 (E B C D : ℂ) (x : Fin 3 → ℝ) : ℂ :=
  (x 0 : ℂ) ^ (E - 1) * (x 1 : ℂ) ^ (B - 1) * (x 2 : ℂ) ^ (C - 1) *
    ((i17K (x 0) * x 1 * x 2 : ℝ) : ℂ) ^ (-D)

private noncomputable def i17Scale3 (x : Fin 3 → ℝ) : ℝ :=
  (x 1 * x 2 + i17K (x 0) * (x 1 + x 2)) / (i17K (x 0) * x 1 * x 2)

private noncomputable def i17Base2 (E B D : ℂ) (x : Fin 2 → ℝ) : ℂ :=
  (x 0 : ℂ) ^ (E - 1) * (x 1 : ℂ) ^ (B - 1) * ((i17K (x 0) * x 1 : ℝ) : ℂ) ^ (-D)

private noncomputable def i17Scale2 (x : Fin 2 → ℝ) : ℝ :=
  (x 1 + i17K (x 0)) / (i17K (x 0) * x 1)

private noncomputable def i17Base1 (E D : ℂ) (x : Fin 1 → ℝ) : ℂ :=
  (x 0 : ℂ) ^ (E - 1) * (i17K (x 0) : ℂ) ^ (-D)

private noncomputable def i17Scale1 (x : Fin 1 → ℝ) : ℝ := (i17K (x 0))⁻¹

private theorem i17_add {t : ℝ} (ht : 0 < t) {a b c : ℂ} (h : a + b = c) :
    (t : ℂ) ^ a * (t : ℂ) ^ b = (t : ℂ) ^ c := by
  rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), h]

private theorem i17LP_snoc (E B C A D : ℂ) {u : ℝ} (hu : 0 < u)
    {x : Fin 3 → ℝ} (hx : x ∈ posOrthant 3) :
    lpIntegrand f3cI17Active ![E, B, C, A] (2 * D) (Fin.snoc x u) =
      i17Base3 E B C D x * betaPrimeIntegrand A (D - A) (i17Scale3 x) u := by
  have h := mem_posOrthant.mp hx
  have hb := h 1
  have hc := h 2
  have hk := i17K_pos (h 0)
  have hpoly : f3cI17Active (Fin.snoc x u) =
      (i17K (x 0) * x 1 * x 2) * (1 + i17Scale3 x * u) := by
    change x 1 * x 2 * u + x 0 * (1 + x 0) * (x 1 * x 2 + x 1 * u + x 2 * u) = _
    unfold i17Scale3
    field_simp [hk.ne', hb.ne', hc.ne']
    unfold i17K
    ring
  have hs : 0 < i17Scale3 x := by unfold i17Scale3; positivity
  unfold lpIntegrand betaPrimeIntegrand i17Base3
  rw [hpoly, show 2 * D / 2 = D by ring, cpow_ofReal_mul (by positivity) (by positivity),
    show A + (D - A) = D by ring]
  simp only [Fin.prod_univ_four]
  change ((x 0 : ℂ) ^ (E - 1) * (x 1 : ℂ) ^ (B - 1) *
    (x 2 : ℂ) ^ (C - 1) * (u : ℂ) ^ (A - 1)) * (_ * _) = _
  ring

private theorem i17Base3_snoc (E B C A D : ℂ) {c : ℝ} (hc : 0 < c)
    {x : Fin 2 → ℝ} (hx : x ∈ posOrthant 2) :
    i17Base3 E B C D (Fin.snoc x c) * (i17Scale3 (Fin.snoc x c) : ℂ) ^ (-A) =
      i17Base2 E B D x * betaPrimeIntegrand (A + C - D) (D - C) (i17Scale2 x) c := by
  let a := x 0
  let b := x 1
  let k := i17K a
  have hb : 0 < b := mem_posOrthant.mp hx 1
  have hk : 0 < k := i17K_pos (mem_posOrthant.mp hx 0)
  have he : (b * c + k * (b + c)) / (k * b * c) = (1 + (b + k) / (k * b) * c) * c⁻¹ := by
    field_simp [hc.ne', hb.ne', hk.ne']
    ring
  change ((a : ℂ) ^ (E - 1) * (b : ℂ) ^ (B - 1) * (c : ℂ) ^ (C - 1) *
      ((k * b * c : ℝ) : ℂ) ^ (-D)) * (((b * c + k * (b + c)) / (k * b * c) : ℝ) : ℂ) ^ (-A) =
    ((a : ℂ) ^ (E - 1) * (b : ℂ) ^ (B - 1) * ((k * b : ℝ) : ℂ) ^ (-D)) *
      ((c : ℂ) ^ (A + C - D - 1) * ((1 + (b + k) / (k * b) * c : ℝ) : ℂ) ^ (-(A + C - D + (D - C))))
  rw [he, ofReal_mul_inv_cpow (by positivity) hc, neg_neg, cpow_ofReal_mul (by positivity) hc.le,
    show A + C - D + (D - C) = A by ring,
    ← i17_add hc (show C - 1 + (A - D) = A + C - D - 1 by ring),
    ← i17_add hc (show -D + A = A - D by ring)]
  ring

private theorem i17Base2_snoc (E B D M : ℂ) {b : ℝ} (hb : 0 < b)
    {x : Fin 1 → ℝ} (hx : x ∈ posOrthant 1) :
    i17Base2 E B D (Fin.snoc x b) * (i17Scale2 (Fin.snoc x b) : ℂ) ^ (-M) =
      i17Base1 E D x * betaPrimeIntegrand (M + B - D) (D - B) (i17Scale1 x) b := by
  let a := x 0
  let k := i17K a
  have hk : 0 < k := i17K_pos (mem_posOrthant.mp hx 0)
  have he : (b + k) / (k * b) = (1 + k⁻¹ * b) * b⁻¹ := by
    field_simp [hb.ne', hk.ne']
    ring
  change ((a : ℂ) ^ (E - 1) * (b : ℂ) ^ (B - 1) * ((k * b : ℝ) : ℂ) ^ (-D)) *
      (((b + k) / (k * b) : ℝ) : ℂ) ^ (-M) =
    ((a : ℂ) ^ (E - 1) * (k : ℂ) ^ (-D)) *
      ((b : ℂ) ^ (M + B - D - 1) * ((1 + k⁻¹ * b : ℝ) : ℂ) ^ (-(M + B - D + (D - B))))
  rw [he, ofReal_mul_inv_cpow (by positivity) hb, neg_neg, cpow_ofReal_mul hk.le hb.le,
    show M + B - D + (D - B) = M by ring,
    ← i17_add hb (show B - 1 + (M - D) = M + B - D - 1 by ring),
    ← i17_add hb (show -D + M = M - D by ring)]
  ring

private theorem i17Base1_eq (E D S : ℂ) {x : Fin 1 → ℝ} (hx : x ∈ posOrthant 1) :
    i17Base1 E D x * (i17Scale1 x : ℂ) ^ (-S) =
      betaPrimeIntegrand (E + S - D) (2 * D - 2 * S - E) 1 (x 0) := by
  have h₀ := mem_posOrthant.mp hx 0
  have h := i17K_pos h₀
  unfold i17Base1 i17Scale1 betaPrimeIntegrand
  rw [ofReal_inv_cpow h, neg_neg, mul_assoc, i17_add h (show -D + S = S - D by ring), i17K,
    cpow_ofReal_mul h₀.le (by positivity), ← mul_assoc,
    i17_add h₀ (show E - 1 + (S - D) = E + S - D - 1 by ring), one_mul]
  congr 2
  ring

/-- The Beta factors of the integral, for the powers `E` of the massive line, `B, C, A` of the
photons, and half the dimension `D`. -/
@[expose]
noncomputable def f3cI17Product (E B C A D : ℂ) : ℂ :=
  let M := A + C - D
  let S := M + B - D
  Gamma (E + S - D) * Gamma (2 * D - 2 * S - E) / Gamma (D - S) *
    (Gamma S * Gamma (D - B) / Gamma M) * (Gamma M * Gamma (D - C) / Gamma A) *
    (Gamma A * Gamma (D - A) / Gamma D)

/-- **The four-dimensional absolutely convergent integral and its value.** -/
theorem f3cI17Integral (E B C A D : ℂ) (hA : 0 < A.re) (hDA : 0 < (D - A).re)
    (hM : 0 < (A + C - D).re) (hDC : 0 < (D - C).re)
    (hS : 0 < (A + C - D + B - D).re) (hDB : 0 < (D - B).re)
    (hE : 0 < (E + (A + C - D + B - D) - D).re)
    (hT : 0 < (2 * D - 2 * (A + C - D + B - D) - E).re) :
    LPConvergent f3cI17Active ![E, B, C, A] (2 * D) ∧
      lpIntegral f3cI17Active ![E, B, C, A] (2 * D) = f3cI17Product E B C A D := by
  let M := A + C - D
  let S := M + B - D
  let f (x : Fin 1 → ℝ) := i17Base1 E D x * (i17Scale1 x : ℂ) ^ (-S)
  have hdom : (fun x : Fin 1 → ℝ => x 0) ⁻¹' Ioi (0 : ℝ) = posOrthant 1 := by
    ext x
    exact ⟨fun h => mem_posOrthant.mpr (fun i => by fin_cases i; exact h),
      fun h => mem_posOrthant.mp h 0⟩
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique ..
  have hm : MeasurePreserving e volume volume := volume_preserving_funUnique ..
  have hI₁ : IntegrableOn f (posOrthant 1) := by
    have H := (hm.integrableOn_comp_preimage e.measurableEmbedding).mpr
      (integrableOn_betaPrime hE hT one_pos)
    change IntegrableOn (fun x : Fin 1 → ℝ => betaPrimeIntegrand _ _ 1 (x 0))
      ((fun x : Fin 1 → ℝ => x 0) ⁻¹' Ioi 0) at H
    rw [hdom] at H
    exact H.congr_fun (fun _ hx => (i17Base1_eq E D S hx).symm) (measurableSet_posOrthant 1)
  have he₁ : (∫ x in posOrthant 1, f x) =
      Gamma (E + S - D) * Gamma (2 * D - 2 * S - E) / Gamma (D - S) := by
    rw [setIntegral_congr_fun (measurableSet_posOrthant 1) (fun _ hx => i17Base1_eq E D S hx)]
    have H := hm.setIntegral_preimage_emb e.measurableEmbedding
      (betaPrimeIntegrand (E + S - D) (2 * D - 2 * S - E) 1) (Ioi 0)
    change (∫ x in (fun x : Fin 1 → ℝ => x 0) ⁻¹' Ioi 0, betaPrimeIntegrand _ _ 1 (x 0)) = _ at H
    rw [hdom] at H
    rw [H, integral_betaPrime hE hT one_pos, Complex.ofReal_one, one_cpow, one_mul,
      show E + S - D + (2 * D - 2 * S - E) = D - S by ring]
  obtain ⟨hI₂, he₂⟩ := i17Fiber hS hDB
    (f := fun x => i17Base2 E B D x * (i17Scale2 x : ℂ) ^ (-M))
    (by unfold i17Base2 i17Scale2 i17K; fun_prop)
    (fun x hx => inv_pos.mpr (i17K_pos (mem_posOrthant.mp hx 0)))
    (fun _ hz _ hx => i17Base2_snoc E B D M hz hx)
    (c := i17Scale1) (fun _ _ => rfl) hI₁
  obtain ⟨hI₃, he₃⟩ := i17Fiber hM hDC
    (f := fun x => i17Base3 E B C D x * (i17Scale3 x : ℂ) ^ (-A))
    (by unfold i17Base3 i17Scale3 i17K; fun_prop)
    (fun x hx => by
      have hb := mem_posOrthant.mp hx 1
      have hk := i17K_pos (mem_posOrthant.mp hx 0)
      unfold i17Scale2
      positivity)
    (fun _ hy _ hx => i17Base3_snoc E B C A D hy hx)
    (c := i17Scale2) (fun _ _ => rfl) hI₂
  obtain ⟨hI₄, he₄⟩ := i17Fiber hA hDA
    (f := lpIntegrand f3cI17Active ![E, B, C, A] (2 * D))
    (measurable_lpIntegrand (by unfold f3cI17Active; fun_prop) _ _)
    (fun x hx => by
      have hb := mem_posOrthant.mp hx 1
      have hc := mem_posOrthant.mp hx 2
      have hk := i17K_pos (mem_posOrthant.mp hx 0)
      unfold i17Scale3
      positivity)
    (fun _ hu _ hx => i17LP_snoc E B C A D hu hx) (fun _ _ => rfl) hI₃
  refine ⟨hI₄, ?_⟩
  unfold lpIntegral f3cI17Product
  rw [he₄, he₃]
  change ((∫ x in posOrthant 2, i17Base2 E B D x * ↑(i17Scale2 x) ^ (-M)) * _) * _ = _
  rw [he₂]
  change (((∫ x in posOrthant 1, f x) * _) * _) * _ = _
  rw [he₁, show A + C - D + B - D + (D - B) = A + C - D by ring,
    show A + C - D + (D - C) = A by ring, show A + (D - A) = D by ring]

end QED.ThreeLoopE
