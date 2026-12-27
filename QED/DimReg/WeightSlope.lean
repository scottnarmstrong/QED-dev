/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.WeightDeriv
public import QED.DimReg.WeightSchwinger
public import QED.DimReg.ValSlope

/-!
# Schwinger densities with coefficients that depend on a parameter

`WeightFamily.slope_schw`: let the coefficients of the second Symanzik polynomial have constant
derivatives in a parameter near `t₀`, and let those of the first one be constant. Then the value of
the Schwinger density is differentiable at `t₀`, and its derivative is the value of the derivative
of the density.

`WeightFamily.exists_line`: two families with the same exponents, at two values of the parameter,
are members of a family with coefficients that are linear near the first value.
-/

@[expose] public section

open Filter Topology Set QED.DimReg QED.DimReg.Sector QED.DimReg.DilVal
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.LineCont.WeightFamily

variable {N : ℕ} {F : FacetFamily N} {c : ℝ → List ℕ → ℝ}
  (pos : ∀ s, ∀ t ∈ F.G, 0 < c s t.1) {b : List ℕ → ℝ} {t₀ : ℝ}

/-- The split of the exponents, for each value of the parameter. -/
def famSplit (S : F.Split) (t : ℝ) : (fam pos t).Split := { S with }

theorem hasDerivAt_wEval {t : ℝ} {P : NPoly} (h : ∀ u ∈ P, HasDerivAt (fun s => c s u.1) (b u.1) t)
    (x : Fin N → ℝ) : HasDerivAt (fun s => wEval (c s) P x) (wEval b P x) t := by
  induction P with
  | nil => simpa [wEval] using hasDerivAt_const t (0 : ℝ)
  | cons u P ih =>
    simp only [wEval, List.map_cons, List.sum_cons]
    exact ((h u List.mem_cons_self).mul_const _).fun_add
      (ih fun v hv => h v (List.mem_cons_of_mem u hv))

/-- **The derivative of the value of a Schwinger density.** -/
theorem slope_schw (S : F.Split)
    (h : ∀ᶠ s in 𝓝 t₀, ∀ t ∈ F.G, HasDerivAt (fun s => c s t.1) (b t.1) s)
    (hb : ∀ t ∈ S.U, b t.1 = 0) {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℝ} (hd : Irr d)
    (h0 : 0 < d) : Slope (fun t => (famSplit pos S t).schw n d) t₀ := by
  set S₀ := famSplit pos S t₀
  have hJ := hasDerivAt_Jline_zero pos h hn hd
  have hc := h.self_of_nhds
  have hshift (t : List ℕ × ℕ) (i : Fin N) : 1 ≤ shiftZ n t.1 i :=
    (hn i).trans (le_add_of_nonneg_right (Int.natCast_nonneg _))
  have hs (t : List ℕ × ℕ) (ht : t ∈ S.Φ) : S₀.s (shiftZ n t.1) (d + 2) = S₀.s n d := by
    have h1 : (∑ i : Fin N, (t.1.getD i 0 : ℝ)) = S.l + 1 := by exact_mod_cast S.degΦ t ht
    simp only [FacetFamily.Split.s, shiftZ, expFn]
    push_cast
    rw [Finset.sum_add_distrib, h1]
    have h2 : ((fam pos t₀).F.Lp : ℝ) = S.l + 1 := by exact_mod_cast S.Lp_eq
    rw [h2]
    ring
  -- the value of the derivative of the density
  have hv : HasVal (fun x => (S.Φ.map fun t => (b t.1 : ℂ) *
      monFn (shiftZ n t.1) (S₀.psi (d + 2)) x).sum)
      (S.Φ.map fun t => (b t.1 : ℂ) * (Real.Gamma ((d + 2) / 2) / Real.Gamma (S₀.s n d) *
        (fam pos t₀).Jline (shiftZ n t.1) (d + 2 : ℝ) 0)).sum := by
    refine HasVal.list_sum S.Φ fun t ht => HasVal.const_mul _ ?_
    have h1 := S₀.hasVal_schw (hshift t) (d := d + 2) (by push_cast; exact hd.add_two)
      (by linarith)
    rwa [hs t ht, S₀.schw_eq] at h1
  refine ⟨_, _, _, Eventually.of_forall fun t => (famSplit pos S t).hasVal_schw hn hd h0,
    fun x hx => ?_, hv.const_mul (-1), ?_⟩
  · -- the derivative of the density at a point
    have hU : HasDerivAt (fun s => wEval (c s) S.U x) 0 t₀ := by
      have h1 := hasDerivAt_wEval (P := S.U) (b := b) (t := t₀)
        (fun u hu => hc u (S₀.mem_G_of_U hu)) x
      have h2 : wEval b S.U x = 0 := List.sum_eq_zero fun z hz => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
        rw [hb t ht, zero_mul]
      rwa [h2] at h1
    have hΦ := hasDerivAt_wEval (P := S.Φ) (b := b) (t := t₀)
      (fun u hu => hc u (S₀.mem_G_of_Φ hu)) x
    have hp : 0 < wEval (c t₀) S.U x := S₀.U_pos hx
    have h1 := (((hU.rpow_const (p := -(d / 2)) (.inl hp.ne')).fun_mul
      (hΦ.div hU hp.ne').fun_neg.exp).const_mul (∏ i, x i ^ (n i - 1))).ofReal_comp
    have h2 : (fun t => (famSplit pos S t).schw n d x) = fun t =>
        (((∏ i, x i ^ (n i - 1)) * (wEval (c t) S.U x ^ (-(d / 2)) *
          Real.exp (-(wEval (c t) S.Φ x / wEval (c t) S.U x))) : ℝ) : ℂ) := by
      funext t
      simp only [Split.schw, Split.evU, Split.evΦ, mul_assoc]
      rfl
    rw [h2]
    refine h1.congr_deriv ?_
    rw [monFn_wEval n S.Φ b _ hx, monFn, S₀.psi_add_two d hx]
    change _ = -1 * (((∏ i, x i ^ (n i - 1)) * (wEval b S.Φ x * (wEval (c t₀) S.U x ^ (-(d / 2)) *
      Real.exp (-(wEval (c t₀) S.Φ x / wEval (c t₀) S.U x)) / wEval (c t₀) S.U x)) : ℝ) : ℂ)
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
    simp only [Pi.div_apply]
    congr 1
    field_simp
    ring
  · -- the derivative of the values
    have h1 := hJ.const_mul ((Real.Gamma (d / 2) / Real.Gamma (S₀.s n d) : ℝ) : ℂ)
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · have h2 : Real.Gamma ((d + 2) / 2) = d / 2 * Real.Gamma (d / 2) := by
        rw [show (d + 2) / 2 = d / 2 + 1 by ring, Real.Gamma_add_one (by positivity)]
      have h3 : (S.U.map fun t => (b t.1 : ℂ) *
          (fam pos t₀).Jline (fun i => n i + (t.1.getD i 0 : ℤ)) (d + 2) 0).sum = 0 :=
        List.sum_eq_zero fun z hz => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
          rw [hb t ht, Complex.ofReal_zero, zero_mul]
      rw [(S.perm.map _).sum_eq, List.map_append, List.sum_append, h3, zero_add, h2,
        ← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      have h4 : (fun i => n i + (t.1.getD i 0 : ℤ)) = shiftZ n t.1 := rfl
      rw [h4]
      push_cast
      ring
    · push_cast
      rfl

/-- **Two families with the same exponents** lie on a line of families near the first one. The
coefficients of `U` are those of the first family. -/
theorem exists_line {c₀ c₁ : List ℕ → ℝ} (h₀ : ∀ t ∈ F.G, 0 < c₀ t.1) (S : F.Split) (t₁ : ℝ) :
    ∃ (c : ℝ → List ℕ → ℝ) (b : List ℕ → ℝ),
      (∀ s, ∀ t ∈ F.G, 0 < c s t.1) ∧
      (∀ᶠ s in 𝓝 t₀, ∀ t ∈ F.G, HasDerivAt (fun s => c s t.1) (b t.1) s) ∧
      (∀ t ∈ S.U, b t.1 = 0) ∧ ∀ᶠ s in 𝓝 t₀, ∀ x : Fin N → ℝ,
        wEval (c s) S.U x = wEval c₀ S.U x ∧ wEval (c s) S.Φ x = wEval c₀ S.Φ x +
          (s - t₀) / (t₁ - t₀) * (wEval c₁ S.Φ x - wEval c₀ S.Φ x) := by
  classical
  let b (a : List ℕ) : ℝ := if ∑ i : Fin N, a.getD i 0 = S.l then 0 else
    (c₁ a - c₀ a) / (t₁ - t₀)
  let l (s : ℝ) (a : List ℕ) : ℝ := c₀ a + (s - t₀) * b a
  let c (s : ℝ) (a : List ℕ) : ℝ := if ∀ t ∈ F.G, 0 < l s t.1 then l s a else c₀ a
  have hl (a : List ℕ) (s : ℝ) : HasDerivAt (fun s => l s a) (b a) s :=
    ((((hasDerivAt_id' s).sub_const t₀).mul_const (b a)).const_add (c₀ a)).congr_deriv (one_mul _)
  have hp : ∀ᶠ s in 𝓝 t₀, ∀ t ∈ F.G, 0 < l s t.1 :=
    (eventually_all_finite F.G.finite_toSet).2 fun t ht =>
      (hl t.1 t₀).continuousAt.eventually (lt_mem_nhds (by simpa [l] using h₀ t ht))
  have he : ∀ᶠ s in 𝓝 t₀, c s = l s := hp.mono fun s hs => by
    funext a
    exact ite_eq_left hs
  refine ⟨c, b, fun s t ht => ?_, ?_, fun t ht => ite_eq_left (S.degU t ht), ?_⟩
  · by_cases hs : ∀ t ∈ F.G, 0 < l s t.1
    · simpa only [c, ite_eq_left hs] using hs t ht
    · simpa only [c, ite_eq_right hs] using h₀ t ht
  · filter_upwards [he.eventually_nhds] with s hs t _
    exact (hl t.1 s).congr_of_eventuallyEq (hs.mono fun s hs => congrFun hs t.1)
  · filter_upwards [he] with s hs x
    rw [hs]
    constructor
    · refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      have : b t.1 = 0 := ite_eq_left (S.degU t ht)
      simp only [l, this, mul_zero, add_zero]
    · have h1 : ∀ P : NPoly, (∀ t ∈ P, ∑ i : Fin N, t.1.getD i 0 ≠ S.l) →
          wEval (l s) P x = wEval c₀ P x +
            (s - t₀) / (t₁ - t₀) * (wEval c₁ P x - wEval c₀ P x) := fun P => by
        induction P with
        | nil => simp [wEval]
        | cons t P ih =>
          intro hP
          have h2 := ih fun u hu => hP u (List.mem_cons_of_mem t hu)
          have h3 : b t.1 = (c₁ t.1 - c₀ t.1) / (t₁ - t₀) :=
            ite_eq_right (hP t List.mem_cons_self)
          simp only [wEval, List.map_cons, List.sum_cons] at h2 ⊢
          rw [h2]
          simp only [l, h3]
          ring
      exact h1 S.Φ fun t ht => by rw [S.degΦ t ht]; omega

end QED.DimReg.LineCont.WeightFamily
