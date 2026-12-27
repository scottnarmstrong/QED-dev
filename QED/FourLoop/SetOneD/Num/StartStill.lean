/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussRest
public import QED.FourLoop.SetOneD.Num.Rel.Good
public import QED.FourLoop.SetOneD.Num.StartRest

/-!
# Labels without numerators have expansions at `s = 0`

`Still k`: the polynomials of the sector `k` have the same exponents at `s = 0` as at `s > 0`, so
that there are families with common exponents. `still_of_ok` reduces this to finite checks.
`expansion_label`: then every label of the sector without numerators has an expansion in powers of
`s` to every order, and its constant term is the value at rest.
-/

@[expose] public section

open Filter Topology Polynomial Asymptotics
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.LineCont QED.DimReg.F3cJet
open QED.Algebra.CompactCert QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.QuenchedLoop.Num

open Rel

/-- The problem with the external square `0` for all values of the parameter. -/
def restProb : Prob := ⟨prob.L, 0, 0, prob.secs⟩

/-- The table with the coefficients at `s = 0`. -/
def stillTab (τ : Tab) : Tab := ⟨τ.U, τ.Φ.map fun p => (p.1, p.2.1, 0)⟩

/-- The form of the sector `k`. -/
noncomputable abbrev secG (k : ℕ) : GaussForm prob.L ((prob.sec k).N + (prob.sec k).M) :=
  (prob.sec k).form prob.L 1

/-- **There are families with common exponents** at `s = 0` and at `s = 1`. -/
def Still (k : ℕ) : Prop :=
  (∀ s, 0 ≤ s → (secG k).Lines (prob.sec k).lines s) ∧
  ∃ (A₀ : (secG k).Family (prob.sec k).lines 0) (A₁ : (secG k).Family (prob.sec k).lines 1),
    A₁.W.F = A₀.W.F

private theorem ofCheck_congr {N : ℕ} {G G' : NPoly} (e : G = G') {U : List (List ℤ)}
    {w : Fin N → ℕ} {h M : ℕ} {C : List (List ℤ × List (List ℤ))}
    (h₁ : FacetFamily.Ok N G U w h M C) (h₂ : FacetFamily.Ok N G' U w h M C) :
    FacetFamily.ofCheck G U w h M C h₁ = FacetFamily.ofCheck G' U w h M C h₂ := by
  subst e; rfl

theorem still_of_ok {k : ℕ} {τ : Tab} {U : List (List ℤ)} {w : List ℕ} {h : ℕ}
    {C : List (List ℤ × List (List ℤ))} {D : ℤ} {A : List (List ℤ)}
    (h₀ : (prob.sec k).ok prob.L D A = true)
    (h₁ : FacetFamily.Ok (prob.sec k).N (τ.polyU ++ τ.polyΦ) U (wOf _ w) h (prob.L + 1) C)
    (h₂ : τ.polyU ≠ [] ∧ (∀ t ∈ τ.polyU, ∑ i : Fin (prob.sec k).N, t.1.getD i 0 = prob.L) ∧
      (∀ t ∈ τ.polyΦ, ∑ i : Fin (prob.sec k).N, t.1.getD i 0 = prob.L + 1) ∧
      rowOf (prob.sec k).N
        (fun j => bif Nat.beq j (prob.sec k).N then ((prob.L + 1 : ℕ) : ℤ) else -1) ∈ U)
    (h₃ : τ.ok prob k = true) (h₄ : (stillTab τ).ok restProb k = true) : Still k := by
  have hl (s : ℝ) (hs : 0 ≤ s) : (secG k).Lines (prob.sec k).lines s :=
    Sec.lines_of_ok h₀ zero_le_one hs
  have e : (stillTab τ).polyΦ = τ.polyΦ := by
    simp [stillTab, Tab.polyΦ, Function.comp_def]
  have e' : τ.polyU ++ τ.polyΦ = (stillTab τ).polyU ++ (stillTab τ).polyΦ := by rw [e]; rfl
  have h₁' : FacetFamily.Ok (restProb.sec k).N ((stillTab τ).polyU ++ (stillTab τ).polyΦ) U
      (wOf _ w) h (restProb.L + 1) C := by rw [← e']; exact h₁
  have h₂' : (stillTab τ).polyU ≠ [] ∧
      (∀ t ∈ (stillTab τ).polyU, ∑ i : Fin (restProb.sec k).N, t.1.getD i 0 = restProb.L) ∧
      (∀ t ∈ (stillTab τ).polyΦ,
        ∑ i : Fin (restProb.sec k).N, t.1.getD i 0 = restProb.L + 1) ∧
      rowOf (restProb.sec k).N
        (fun j => bif Nat.beq j (restProb.sec k).N then ((restProb.L + 1 : ℕ) : ℤ) else -1) ∈
          U := by
    rw [e]; exact h₂
  have hv := h₀
  simp only [Sec.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
  have q0 : restProb.sq 1 = 0 := by simp [Prob.sq, restProb]
  have a0 : ∃ A : ((restProb.sec k).form restProb.L 1).Family (restProb.sec k).lines
      (restProb.sq 1), A.W.F = FacetFamily.ofCheck _ U _ h _ C h₁' :=
    ⟨Sec.family h₁' h₂' h₄ (by rw [q0]; exact hl 0 le_rfl) hv.1 one_pos, rfl⟩
  have a1 : ∃ A : ((prob.sec k).form prob.L 1).Family (prob.sec k).lines (prob.sq 1),
      A.W.F = FacetFamily.ofCheck _ U _ h _ C h₁ :=
    ⟨Sec.family h₁ h₂ h₃ (by rw [prob_sq]; exact hl 1 zero_le_one) hv.1 one_pos, rfl⟩
  rw [q0] at a0
  rw [prob_sq] at a1
  obtain ⟨A₀, e0⟩ := a0
  obtain ⟨A₁, e1⟩ := a1
  exact ⟨hl, A₀, A₁, e1.trans ((ofCheck_congr e' h₁ h₁').trans e0.symm)⟩

/-- The form does not depend on the parameter. -/
theorem form_still {k : ℕ} (hk : k < sectors.length) (t : ℝ) :
    (prob.sec k).form prob.L t = secG k := by
  have h := (same_sectors.sec hk).1
  have h1 (i : Fin ((prob.sec k).N + (prob.sec k).M)) : ((prob.sec k).var i).b = 0 := by
    revert i
    rw [h]
    refine Fin.addCases (fun i => ?_) fun i => ?_
    · exact congrArg Var.b (toSec_line _ i)
    · exact congrArg Var.b (toSec_dot _ i)
  simp only [secG, Sec.form, h1, Int.cast_zero, zero_mul]

/-- **The expansion of a label without numerators.** -/
theorem expansion_label {κ : ℕ} (hκ : Proper sectors κ) (hS : Still (κ / 16 ^ 9))
    (h0 : deg (unpack sectors κ) = 0) {d : ℝ} (hd : d ∈ Dims) (M : ℕ) :
    ∃ p : ℝ[X], p.eval 0 = (unpack sectors κ).val d 0 ∧
      Agrees (fun s => (unpack sectors κ).val d s) p M := by
  obtain ⟨hl, A₀, A₁, hF⟩ := hS
  have hd0 : 0 < d := by have := hd.1; linarith
  have hi := irr_of_mem hd
  have hval {t : ℝ} (ht : 0 ≤ t)
      (hV : (secG (κ / 16 ^ 9)).Valued (prob.sec (κ / 16 ^ 9)).lines d t) :
      (secG (κ / 16 ^ 9)).val (prob.sec (κ / 16 ^ 9)).lines d t (idx _ κ) =
        (((unpack sectors κ).val d t : ℝ) : ℂ) := by
    have h1 := value_eq same_sectors hκ (t := t) hd0
      (show prob.Fine d t _ by rw [Prob.Fine, form_still hκ.1, prob_sq]; exact ⟨hl t ht, hV⟩)
    rw [Prob.value, Prob.val, form_still hκ.1, prob_sq, h0, pow_zero, one_mul] at h1
    exact h1
  obtain ⟨h5, h6, h7⟩ := hκ
  have hs := (same_sectors.sec h5).1
  have e1 : (prob.sec (κ / 16 ^ 9)).N =
    (sectors.getD (κ / 16 ^ 9) ⟨0, [], []⟩).lines.length := by rw [hs]; rfl
  have e2 : (prob.sec (κ / 16 ^ 9)).M =
    (sectors.getD (κ / 16 ^ 9) ⟨0, [], []⟩).dots.length := by rw [hs]; rfl
  have hn (i) : 1 ≤ (idx _ κ : Fin ((prob.sec (κ / 16 ^ 9)).N + _) → ℤ)
      ((prob.sec (κ / 16 ^ 9)).lines i) := by
    have h8 : 7 ≤ dgt κ i := h6 i (by have := i.2; omega)
    have h9 : (idx _ κ : Fin ((prob.sec (κ / 16 ^ 9)).N + _) → ℤ)
      ((prob.sec (κ / 16 ^ 9)).lines i) = (dgt κ i : ℤ) - 6 := rfl
    omega
  have hn' : ∀ b ∉ Set.range (prob.sec (κ / 16 ^ 9)).lines,
      (idx _ κ : Fin ((prob.sec (κ / 16 ^ 9)).N + _) → ℤ) b = 0 := by
    intro b hb
    rw [mem_range_lines, not_lt] at hb
    have h8 : idx _ κ b = (dgt κ b : ℤ) - 6 := rfl
    have h9 := b.2
    replace hb : (sectors.getD (κ / 16 ^ 9) ⟨0, [], []⟩).lines.length ≤ (b : ℕ) := e1 ▸ hb
    have hj : (b : ℕ) - (sectors.getD (κ / 16 ^ 9) ⟨0, [], []⟩).lines.length <
      (sectors.getD (κ / 16 ^ 9) ⟨0, [], []⟩).dots.length := by omega
    have h10 := h7 _ hj
    have h11 : (unpack sectors κ).num.getD _ 0 = 6 - _ := getD_range hj
    have h12 := (Finset.sum_eq_zero_iff.1 h0) ⟨_, hj⟩ (Finset.mem_univ _)
    rw [h12] at h11
    rw [Nat.add_sub_cancel' hb] at h10 h11
    rw [h8]
    omega
  obtain ⟨p, -, h1, h2⟩ :=
    GaussForm.exists_expansion_rest (n := idx _ κ) hi hd0 hl A₀ A₁ hF hn hn' M
  · refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), monomial k (p.coeff k).re, ?_, ?_⟩
    · rw [hval le_rfl (A₀.valued (hl 0 le_rfl) hi)] at h1
      have h3 := congrArg Complex.re h1
      rw [Complex.ofReal_re, ← coeff_zero_eq_eval_zero] at h3
      rw [← h3, eval_finsetSum, Finset.sum_range_succ']
      simp
    · refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_)
        (h2.mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs : 0 < s := hs
      rw [hval hs.le (by
        have := (prob_fine hi hs _ h5).2
        rwa [form_still h5, prob_sq] at this)]
      have h4 : (p.eval (s : ℂ)).re =
          (∑ k ∈ Finset.range (p.natDegree + 1), monomial k (p.coeff k).re).eval s := by
        rw [eval_eq_sum_range, Complex.re_sum, eval_finsetSum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [eval_monomial, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
      rw [one_mul, ← h4]
      refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, Complex.ofReal_re, Real.norm_eq_abs]

end QED.FourLoop.QuenchedLoop.Num

end
