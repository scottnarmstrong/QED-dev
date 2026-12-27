/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussSlopeVal
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Expansion of values at rest

* `WeightFamily.contDiffOn_Jline_zero`: the continued integral of a family whose coefficients
  have constant derivatives in a parameter is smooth in the parameter;
* `GaussForm.exists_expansion_rest`: a value without numerators has an expansion in powers of the
  squared external momentum `s` at `s = 0`, to every order, if the families have the same exponents
  for all `s ≥ 0`.
-/

@[expose] public section

open Filter Topology Matrix Set QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet
open QED.DimReg.ThreeLoop QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg

namespace LineCont.WeightFamily

variable {N : ℕ} {F : FacetFamily N} {c : ℝ → List ℕ → ℝ}
  (pos : ∀ s, ∀ t ∈ F.G, 0 < c s t.1) {b : List ℕ → ℝ} {V : Set ℝ}

/-- **Smoothness of the continued integral in a parameter.** -/
theorem contDiffOn_Jline_zero (hV : IsOpen V)
    (h : ∀ s ∈ V, ∀ t ∈ F.G, HasDerivAt (fun s => c s t.1) (b t.1) s) (M : ℕ) :
    ∀ {n : Fin N → ℤ}, (∀ i, 1 ≤ n i) → ∀ {d : ℂ}, Irr d →
      ContDiffOn ℝ M (fun s => (fam pos s).Jline n d 0) V := by
  have key {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℂ} (hd : Irr d) {s : ℝ} (hs : s ∈ V) :=
    hasDerivAt_Jline_zero pos (Filter.mem_of_superset (hV.mem_nhds hs) h) hn hd
  induction M with
  | zero =>
    intro n hn d hd
    exact contDiffOn_zero.2 fun s hs => (key hn hd hs).continuousAt.continuousWithinAt
  | succ M ih =>
    intro n hn d hd
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hV]
    refine ⟨fun s hs => (key hn hd hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun s hs => (key hn hd hs).deriv
    refine contDiffOn_const.mul ?_
    have h1 (l : List (List ℕ × ℕ)) : ContDiffOn ℝ M (fun s => (l.map fun t => (b t.1 : ℂ) *
        (fam pos s).Jline (fun i => n i + (t.1.getD i 0 : ℤ)) (d + 2) 0).sum) V := by
      induction l with
      | nil => simpa using contDiffOn_const
      | cons t l ihl =>
        simp only [List.map_cons, List.sum_cons]
        exact (contDiffOn_const.mul (ih (fun i =>
          (hn i).trans (le_add_of_nonneg_right (Int.natCast_nonneg _))) hd.add_two)).add ihl
    exact h1 F.G

end LineCont.WeightFamily

namespace GaussForm

open LineCont.WeightFamily

variable {L K N : ℕ} {E : GaussForm L K} {g : Fin N ↪ Fin K} {d : ℝ}

/-- **The expansion at `s = 0`** of a value without numerators, to every order. -/
theorem exists_expansion_rest (hd : Irr d) (h0 : 0 < d) (hl : ∀ t, 0 ≤ t → E.Lines g t)
    (A₀ : E.Family g 0) (A₁ : E.Family g 1) (hF : A₁.W.F = A₀.W.F) {n : Fin K → ℤ}
    (hn : ∀ i, 1 ≤ n (g i)) (hn' : ∀ b ∉ range g, n b = 0) (M : ℕ) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ M ∧ p.eval 0 = E.val g d 0 n ∧
      (fun s : ℝ => E.val g d s n - p.eval (s : ℂ)) =o[𝓝[≥] 0] fun s : ℝ => s ^ M := by
  obtain ⟨⟨F, c₀, p₀⟩, S₀, l₀, u₀, v₀⟩ := A₀
  obtain ⟨⟨F₁, c₁, p₁⟩, S₁, l₁, u₁, v₁⟩ := A₁
  obtain rfl : F₁ = F := hF
  obtain ⟨c, b, pos, h1, -, h3⟩ := exists_line (c₁ := c₁) (t₀ := 0) p₀ S₀.toSplit 1
  obtain ⟨ε, hε, hV⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set V : Set ℝ := Metric.ball 0 ε
  have h0V : (0 : ℝ) ∈ V := Metric.mem_ball_self hε
  let f (s : ℝ) : ℂ := Real.Gamma (d / 2) /
      Real.Gamma ((L + 1) * (d / 2) - ∑ i, (n (g i) : ℝ)) *
    (∏ i, (Complex.Gamma (n (g i)))⁻¹) * (fam pos s).Jline (fun i => n (g i)) d 0
  have hf : ContDiffOn ℝ M f V :=
    contDiffOn_const.mul (contDiffOn_Jline_zero pos Metric.isOpen_ball hV M hn hd)
  -- the values are given by `f` near `0`
  have hval : ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ s → E.val g d s n = f s := by
    filter_upwards [h3] with s h3 hs
    have hx (x) (hx : x ∈ orth (Fin N)) :
        (loopBlock (E.Q (mellinZeroExtend g x))).det *
          (∑ i, x i * E.m (g i) + s * schur (E.Q (mellinZeroExtend g x))) =
            wEval (c s) S₀.Φ x := by
      have h4 := wEval_split_eq S₁.toSplit S₀.toSplit (l₁.trans l₀.symm) c₁ x
      have h6 := v₀ x hx
      have h7 := v₁ x hx
      change _ = wEval c₀ S₀.Φ x at h6
      change _ = wEval c₁ S₁.Φ x at h7
      rw [h4.2] at h7
      rw [(h3 x).2, ← h6, ← h7]
      ring
    exact Family.val_eq (E := E) (g := g) (s := s) ⟨fam pos s, famSplit pos S₀.toSplit s, l₀,
      fun x hx => (u₀ x hx).trans (h3 x).1.symm, hx⟩ (hl s hs) hd h0 hn hn'
  let a (k : ℕ) : ℂ := ((k.factorial : ℝ)⁻¹ : ℝ) * iteratedDerivWithin k f V 0
  refine ⟨∑ k ∈ Finset.range (M + 1), Polynomial.monomial k (a k), ?_, ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  · rw [Polynomial.eval_finsetSum, Finset.sum_range_succ', hval.self_of_nhds le_rfl]
    simp [a]
  · have h5 := taylor_isLittleO (convex_ball (0 : ℝ) ε) h0V hf
    rw [Metric.isOpen_ball.nhdsWithin_eq h0V] at h5
    refine (h5.mono (nhdsWithin_le_nhds (s := Ici 0))).congr' ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hval, self_mem_nhdsWithin] with s h6 hs
      rw [h6 hs, taylor_within_apply, Polynomial.eval_finsetSum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.eval_monomial, Complex.real_smul]
      simp only [a, sub_zero]
      push_cast
      ring
    · exact Eventually.of_forall fun s => by simp

end GaussForm

end QED.DimReg
