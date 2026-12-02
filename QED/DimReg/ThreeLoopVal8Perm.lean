/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8Rel
public import QED.DimReg.ThreeLoopPerm

/-!
# Global polynomial symmetries of the eight-variable face values

The line has equal weight on each of the first eight coordinates. A symmetry
fixing the last coordinate transports the line and its Mellin continuation
in that coordinate. The identity theorem and the normalized line limit
give the same symmetry for the values at integer labels.
-/

public section

open Complex Filter Topology Set QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe halfPlane zero_mem_halfPlane Irr eventuallyEq_nhdsNE_of_atRe)

namespace QED.DimReg.ThreeLoop

private theorem w8_eq_two (i : Fin 8) : w8 i = 2 := by fin_cases i <;> rfl

private theorem snoc8_comp_perm (σ : Equiv.Perm (Fin 9)) (hσ : σ 8 = 8)
    (n : Fin 9 → ℤ) (l s : ℂ) :
    Fin.snoc (lineNu w8 (lbl8 (n ∘ σ) []) l) s =
      (Fin.snoc (lineNu w8 (lbl8 n []) l) s : Fin 9 → ℂ) ∘ σ := by
  funext k
  induction k using Fin.lastCases with
  | last =>
    change (Fin.snoc _ s : Fin 9 → ℂ) 8 = (Fin.snoc _ s : Fin 9 → ℂ) (σ 8)
    rw [hσ]
    rfl
  | cast i =>
    have hne : σ (Fin.castSucc i) ≠ 8 := by
      intro hi
      have := σ.injective (hi.trans hσ.symm)
      exact Fin.castSucc_ne_last i this
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hne
    simp only [Function.comp_apply, Fin.snoc_castSucc, ← hj, lineNu, lbl8,
      List.getD_nil, w8_eq_two]

private theorem normLP_comp_perm8 (σ : Equiv.Perm (Fin 9)) (ν : Fin 9 → ℂ) (d : ℂ) :
    normLP (ν ∘ σ) d = normLP ν d := by
  simp only [normLP, Function.comp_apply]
  rw [Equiv.sum_comp σ ν, Equiv.prod_comp σ (fun i => (Gamma (ν i))⁻¹)]

private theorem eventually_Iline8_comp_perm (σ : Equiv.Perm (Fin 9)) (hσ : σ 8 = 8)
    (hG : ∀ x : Fin 9 → ℝ, lpPoly.eval (x ∘ σ) = lpPoly.eval x)
    (n : Fin 9 → ℤ) (hn8 : n 8 ≤ 0) (d₀ : ℂ) :
    Iline8 (n ∘ σ) d₀ =ᶠ[atRe] Iline8 n d₀ := by
  set m := n ∘ σ
  have hm : m 8 = n 8 := by simp [m, hσ]
  have hk : ord8 m = ord8 n := by simp only [ord8, hm]
  filter_upwards [eventually_lpIntegral_eq_contLast8 m d₀ 3,
    eventually_lpIntegral_eq_contLast8 n d₀ 3,
    eventually_differentiableOn_contLast8 m d₀ (M := 3) (by norm_num),
    eventually_differentiableOn_contLast8 n d₀ (M := 3) (by norm_num),
    eventually_norm_mul_contLast8 m d₀, eventually_norm_mul_contLast8 n d₀] with
    l hEm hEn hDm hDn hFm hFn
  let V (k : Fin 9 → ℤ) (s : ℂ) := pfLast8 (lbl8 k []) d₀ l s * contLast8 k d₀ l s
  have hv (k : Fin 9 → ℤ)
      (hE : ∀ s : ℂ, 0 < s.re → s.re ≤ 3 →
        (Gamma s)⁻¹ * lpIntegral (fun x => lpPoly.eval x)
          (Fin.snoc (lineNu w8 (lbl8 k []) l) s) (lineD h8 d₀ l) = contLast8 k d₀ l s)
      (s : ℂ) (h1 : 1 < s.re) (h2 : s.re < 2) :
      V k s = normLP (Fin.snoc (lineNu w8 (lbl8 k []) l) s) (lineD h8 d₀ l) *
        lpIntegral (fun x => lpPoly.eval x) (Fin.snoc (lineNu w8 (lbl8 k []) l) s)
          (lineD h8 d₀ l) := by
    dsimp only [V]
    rw [← hE s (by linarith) (by linarith), normLP_snoc8, mul_assoc]
  have hh (s : ℂ) (h1 : 1 < s.re) (h2 : s.re < 2) : V m s - V n s = 0 := by
    rw [hv m hEm s h1 h2, hv n hEn s h1 h2, snoc8_comp_perm σ hσ n,
      normLP_comp_perm8, lpIntegral_comp_perm σ hG, sub_self]
  have hmDiff : DifferentiableOn ℂ (contLast8 m d₀ l)
      {s | -(ord8 n : ℝ) - 1 / 2 < s.re ∧ s.re < 3} := by
    simpa only [hk] using hDm
  have hn8c := intCast_eq_neg_ord8 hn8
  have hNk : ((n 8 : ℤ) : ℝ) = -(ord8 n : ℝ) := by
    simpa only [intCast_re, neg_re, natCast_re] using congrArg Complex.re hn8c
  have h0 := eqOn_zero_strip (f := fun s => V m s - V n s)
    (a := -(ord8 n : ℝ) - 1 / 2) (b := 3)
    (by linarith [Nat.cast_nonneg (α := ℝ) (ord8 n)]) (by norm_num)
    (((differentiable_pfLast8 _ _ _).differentiableOn.mul hmDiff).sub
      ((differentiable_pfLast8 _ _ _).differentiableOn.mul hDn)) hh
    (z := (n 8 : ℂ)) (by
      simp only [intCast_re, hNk]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (ord8 n)])
  have he := sub_eq_zero.mp h0
  rw [hn8c] at he
  rw [← hFm, ← hFn, hk]
  exact he

/-- A global polynomial symmetry fixing the last coordinate preserves the face values. -/
theorem val8_comp_perm_of_inv (σ : Equiv.Perm (Fin 9)) (hσ : σ 8 = 8)
    (hG : ∀ x : Fin 9 → ℝ, lpPoly.eval (x ∘ σ) = lpPoly.eval x)
    (n : Fin 9 → ℤ) (hn8 : n 8 ≤ 0) {d₀ : ℂ} (hd : Irr d₀) :
    val8 (n ∘ σ) d₀ = val8 n d₀ := by
  have he := eventuallyEq_nhdsNE_of_atRe (meromorphicOn_Iline8 (n ∘ σ) d₀)
    (meromorphicOn_Iline8 n d₀) (eventually_Iline8_comp_perm σ hσ hG n hn8 d₀)
    zero_mem_halfPlane
  exact tendsto_nhds_unique ((tendsto_Iline8 (n ∘ σ) hd).congr' he) (tendsto_Iline8 n hd)

end QED.DimReg.ThreeLoop
