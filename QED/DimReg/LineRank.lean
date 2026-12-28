/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LineFamily
public import QED.DimReg.FacetPole
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The rank of the rows that vanish at a label

A row of the family of a set of lines is a linear form that is not negative on all exponents.
A label with positive powers is a point of the cone of the exponents. We show that the rows that
vanish at such a point have at most the rank `L`, the number of the loop momenta, for any number
of lines. This number bounds the order of the pole at `d = 4`.

* `IsBase.exists_exchange`: a line of one base can be exchanged for a line of another base so that
  both stay bases;
* `Kinds.eq_zero`: a combination of the rows that vanishes on the lines of one base on which all
  rows vanish is zero on every line that occurs in an exponent on which all rows vanish;
* `Kinds.finrank_le`: **the rank is at most `L`**;
* `lineFamily_finrank_le`: the same for the rows of the family with the slack `0` at a label.
-/

@[expose] public section

open Matrix Finset QED.DimReg.Sector QED.DimReg.LineCont

namespace QED.DimReg.LineCone

variable {L N M : ℕ} {u : Fin N → Fin L → ℝ} {Hv El : Fin N → Prop}
  {Phi : (Fin (L + 1) → Fin N) → Prop} {b b₀ : Fin L → Fin N}

/-! ### Exchange -/

/-- **Exchange of two lines.** For two bases and a line of the second one there is a line of the
first one such that both stay bases if these lines are exchanged. -/
theorem IsBase.exists_exchange (h₀ : IsBase u b₀) (hb : IsBase u b) (k : Fin L) :
    ∃ j, IsBase u (Function.update b₀ j (b k)) ∧ IsBase u (Function.update b k (b₀ j)) := by
  obtain ⟨a, ha, h1⟩ := h₀.exists_coeff (b k)
  let A : Matrix (Fin L) (Fin L) ℝ := of fun l => u (b l)
  let f : (Fin L → ℝ) →ₗ[ℝ] ℝ :=
    (detRowAlternating (n := Fin L) (R := ℝ)).toMultilinearMap.toLinearMap A k
  have hf (w : Fin N) : f (u w) = (of fun l => u (Function.update b k w l)).det := by
    refine congrArg (fun B : Fin L → Fin L → ℝ => det (of B)) (funext fun l => ?_)
    by_cases hl : l = k
    · subst hl
      exact (Function.update_self ..).trans (by rw [Function.update_self])
    · exact (Function.update_of_ne hl ..).trans (by rw [Function.update_of_ne hl]; rfl)
  have h2 : f (u (b k)) ≠ 0 := by
    rw [hf, Function.update_eq_self]
    exact hb
  rw [ha, map_sum] at h2
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h2
  rw [map_smul, smul_eq_mul, hf] at hj
  exact ⟨j, h1 j (left_ne_zero_of_mul hj), right_ne_zero_of_mul hj⟩

/-! ### Linear forms on the exponents -/

/-- The value of the row `(r, e)` at the exponent of a tuple. -/
def ev (v : (Fin N → ℝ) × ℝ) (q : Fin M → Fin N) : ℝ := ∑ k, v.1 (q k) + v.2

theorem ev_update (v : (Fin N → ℝ) × ℝ) (b : Fin L → Fin N) (k : Fin L) (i : Fin N) :
    ev v (Function.update b k i) = ev v b - v.1 (b k) + v.1 i := by
  rw [ev, sum_update, ev]
  ring

theorem ev_cons (v : (Fin N → ℝ) × ℝ) (b : Fin M → Fin N) (i : Fin N) :
    ev v (Fin.cons i b : Fin (M + 1) → Fin N) = v.1 i + ev v b := by
  rw [ev, Fin.sum_univ_succ, ev]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

theorem ev_succAbove (v : (Fin N → ℝ) × ℝ) (q : Fin (M + 1) → Fin N) (j : Fin (M + 1)) :
    ev v q = v.1 (q j) + ev v (q ∘ j.succAbove) := by
  rw [ev, Fin.sum_univ_succAbove _ j, ev]
  simp only [Function.comp_apply]
  ring

theorem ev_eq_zero_of_span {R : Set ((Fin N → ℝ) × ℝ)} {q : Fin M → Fin N}
    (h : ∀ r ∈ R, ev r q = 0) {v : (Fin N → ℝ) × ℝ} (hv : v ∈ Submodule.span ℝ R) :
    ev v q = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp [ev]
  | add x y _ _ hx hy =>
    simp only [ev, Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib] at hx hy ⊢
    linarith
  | smul a x _ hx =>
    simp only [ev, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← mul_sum] at hx ⊢
    rw [← mul_add, hx, mul_zero]

/-! ### The rank -/

section Rank

variable {R : Set ((Fin N → ℝ) × ℝ)} {v : (Fin N → ℝ) × ℝ}

/-- A combination of the rows that vanishes on the lines of the base `b₀` vanishes on the lines of
each base on which all rows vanish. -/
theorem IsBase.eq_zero (hU : ∀ r ∈ R, ∀ b, IsBase u b → 0 ≤ ev r b) (h₀ : IsBase u b₀)
    (hz₀ : ∀ r ∈ R, ev r b₀ = 0) (hv : v ∈ Submodule.span ℝ R) (hv₀ : ∀ k, v.1 (b₀ k) = 0)
    (hb : IsBase u b) (hz : ∀ r ∈ R, ev r b = 0) (k : Fin L) : v.1 (b k) = 0 := by
  obtain ⟨j, h1, h2⟩ := h₀.exists_exchange hb k
  have h3 := ev_eq_zero_of_span (q := Function.update b₀ j (b k)) (fun r hr => by
    have h3 := hU r hr _ h1
    have h4 := hU r hr _ h2
    have h5 := hz₀ r hr
    have h6 := hz r hr
    rw [ev_update] at h3 h4 ⊢
    linarith) hv
  have h4 := ev_eq_zero_of_span hz₀ hv
  rw [ev_update, h4, hv₀] at h3
  linarith

/-- The same for the lines of a base `b` with one of its electrons counted twice. -/
theorem Kinds.eq_zero_shell (hK : Kinds u Hv El Phi)
    (hU : ∀ r ∈ R, ∀ b, IsBase u b → 0 ≤ ev r b) (hP : ∀ r ∈ R, ∀ q, Phi q → 0 ≤ ev r q)
    (h₀ : IsBase u b₀) (hz₀ : ∀ r ∈ R, ev r b₀ = 0) (hv : v ∈ Submodule.span ℝ R)
    (hv₀ : ∀ k, v.1 (b₀ k) = 0) (hb : IsBase u b) {e : Fin L} (he : El (b e))
    (hz : ∀ r ∈ R, ev r (Fin.cons (b e) b : Fin (L + 1) → Fin N) = 0) (k : Fin L) :
    v.1 (b k) = 0 := by
  obtain ⟨j, h1, h2⟩ := h₀.exists_exchange hb k
  have h4 := ev_eq_zero_of_span hz₀ hv
  by_cases hk : k = e
  · subst hk
    have h5 := hK.shell _ h1 j (by rwa [Function.update_self])
    rw [Function.update_self] at h5
    have h3 := ev_eq_zero_of_span
      (q := (Fin.cons (b k) (Function.update b₀ j (b k)) : Fin (L + 1) → Fin N)) (fun r hr => by
        have h6 := hP r hr _ h5
        have h7 := hU r hr _ h2
        have h8 := hz₀ r hr
        have h9 := hz r hr
        rw [ev_cons, ev_update] at h6 ⊢
        rw [ev_update] at h7
        rw [ev_cons] at h9
        linarith) hv
    rw [ev_cons, ev_update, h4, hv₀] at h3
    linarith
  · have h5 := hK.shell _ h2 e (by rwa [Function.update_of_ne (Ne.symm hk)])
    rw [Function.update_of_ne (Ne.symm hk)] at h5
    have h3 := ev_eq_zero_of_span (q := Function.update b₀ j (b k)) (fun r hr => by
      have h6 := hP r hr _ h5
      have h7 := hU r hr _ h1
      have h8 := hz₀ r hr
      have h9 := hz r hr
      rw [ev_cons, ev_update] at h6
      rw [ev_update] at h7 ⊢
      rw [ev_cons] at h9
      linarith) hv
    rw [ev_update, h4, hv₀] at h3
    linarith

/-- The same for the lines of an exponent of the second polynomial. -/
theorem Kinds.eq_zero (hK : Kinds u Hv El Phi)
    (hU : ∀ r ∈ R, ∀ b, IsBase u b → 0 ≤ ev r b) (hP : ∀ r ∈ R, ∀ q, Phi q → 0 ≤ ev r q)
    (h₀ : IsBase u b₀) (hz₀ : ∀ r ∈ R, ev r b₀ = 0) (hv : v ∈ Submodule.span ℝ R)
    (hv₀ : ∀ k, v.1 (b₀ k) = 0) {q : Fin (L + 1) → Fin N} (hq : Phi q)
    (hz : ∀ r ∈ R, ev r q = 0) (i : Fin (L + 1)) : v.1 (q i) = 0 := by
  obtain ⟨j, hb, h | ⟨h, j', hj, hb', h'⟩⟩ := hK.only q hq
  · have h1 := hK.heavy _ h₀ _ h
    have h2 (r) (hr : r ∈ R) : ev r (Fin.cons (q j) b₀ : Fin (L + 1) → Fin N) = 0 ∧
        ev r (q ∘ j.succAbove) = 0 := by
      have h3 := hP r hr _ h1
      have h4 := hU r hr _ hb
      have h5 := hz₀ r hr
      have h6 := hz r hr
      rw [ev_cons] at h3 ⊢
      rw [ev_succAbove r q j] at h6
      constructor <;> linarith
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · have h3 := ev_eq_zero_of_span (fun r hr => (h2 r hr).1) hv
      rwa [ev_cons, ev_eq_zero_of_span hz₀ hv, add_zero] at h3
    · exact h₀.eq_zero hU hz₀ hv hv₀ hb (fun r hr => (h2 r hr).2) k
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq (x := j) (y := j.succAbove k) hj.symm
    have e1 : (q ∘ (j.succAbove k).succAbove) k' = q j := congrArg q hk'
    have h1 := hK.shell _ hb k h'
    have h2 := hK.shell _ hb' k' (by rwa [e1])
    have h3 (r) (hr : r ∈ R) :
        ev r (Fin.cons ((q ∘ j.succAbove) k) (q ∘ j.succAbove) : Fin (L + 1) → Fin N) = 0 ∧
        ev r (Fin.cons ((q ∘ (j.succAbove k).succAbove) k')
          (q ∘ (j.succAbove k).succAbove) : Fin (L + 1) → Fin N) = 0 := by
      have h4 := hP r hr _ h1
      have h5 := hP r hr _ h2
      have h6 := hz r hr
      have h7 := ev_succAbove r q j
      have h8 := ev_succAbove r q (j.succAbove k)
      rw [ev_cons] at h4 h5 ⊢
      rw [ev_cons]
      rw [e1] at h5 ⊢
      change 0 ≤ r.1 (q (j.succAbove k)) + _ at h4
      change r.1 (q (j.succAbove k)) + _ = 0 ∧ _
      constructor <;> linarith
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨l, rfl⟩
    · have h4 := hK.eq_zero_shell hU hP h₀ hz₀ hv hv₀ hb' (e := k') (by rwa [e1])
        (fun r hr => (h3 r hr).2) k'
      rwa [e1] at h4
    · exact hK.eq_zero_shell hU hP h₀ hz₀ hv hv₀ hb (e := k) h' (fun r hr => (h3 r hr).1) l

/-- **The rank of the rows that vanish is at most the number of the loop momenta.** All rows of `R`
are not negative on all exponents, they vanish on the base `b₀`, and each line occurs in an
exponent on which all of them vanish. -/
theorem Kinds.finrank_le (hK : Kinds u Hv El Phi)
    (hU : ∀ r ∈ R, ∀ b, IsBase u b → 0 ≤ ev r b) (hP : ∀ r ∈ R, ∀ q, Phi q → 0 ≤ ev r q)
    (h₀ : IsBase u b₀) (hz₀ : ∀ r ∈ R, ev r b₀ = 0)
    (hall : ∀ i, (∃ b k, IsBase u b ∧ (∀ r ∈ R, ev r b = 0) ∧ b k = i) ∨
      ∃ q k, Phi q ∧ (∀ r ∈ R, ev r q = 0) ∧ q k = i) :
    Module.finrank ℝ (Submodule.span ℝ R) ≤ L := by
  let f : Submodule.span ℝ R →ₗ[ℝ] Fin L → ℝ :=
    (LinearMap.funLeft ℝ ℝ b₀ ∘ₗ LinearMap.fst ℝ (Fin N → ℝ) ℝ) ∘ₗ (Submodule.span ℝ R).subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ h
    have hv₀ (k : Fin L) : v.1 (b₀ k) = 0 := congrFun h k
    have h1 : v.1 = 0 := by
      funext i
      rcases hall i with ⟨b, k, hb, hz, rfl⟩ | ⟨q, k, hq, hz, rfl⟩
      · exact h₀.eq_zero hU hz₀ hv hv₀ hb hz k
      · exact hK.eq_zero hU hP h₀ hz₀ hv hv₀ hq hz k
    have h2 : v.2 = 0 := by
      have h3 := ev_eq_zero_of_span hz₀ hv
      simpa [ev, h1] using h3
    exact Subtype.ext (Prod.ext h1 h2)
  simpa using LinearMap.finrank_le_finrank_of_injective hf

end Rank

/-! ### The rows of the family -/

/-- A row as a pair of real numbers. -/
def rowV (N : ℕ) (a : List ℤ) : (Fin N → ℝ) × ℝ := (fun i => (a.getD i 0 : ℝ), (a.getD N 0 : ℝ))

theorem ev_rowV (a : List ℤ) (q : Fin M → Fin N) : ev (rowV N a) q = rowNat N a (expL q) := by
  simp only [ev, rowV, rowNat, expL_getD]
  push_cast
  rw [sum_mul_cnt q fun i => (a.getD i 0 : ℝ)]

/-- **The rows with the slack `0` at a label have at most the rank `L`.** The powers `n` are
positive, no slack is negative at the dimension `4 + 2 j`, and the slack of the total degree is
positive. -/
theorem lineFamily_finrank_le (hK : Kinds u Hv El Phi) (h0 : ∃ b, IsBase u b) (hu : ∀ i, u i ≠ 0)
    (hS : NonSplit u Hv El) {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {j : ℕ}
    (h : ∀ a ∈ (lineFamily hK h0 hu hS).U, 0 ≤ FacetPole.slack4 N a n j)
    (ht : ∑ i, n i < (L + 1) * (2 + j)) :
    Module.finrank ℝ (Submodule.span ℝ (rowV N ''
      {a | a ∈ (lineFamily hK h0 hu hS).U ∧ FacetPole.slack4 N a n j = 0})) ≤ L := by
  classical
  set F := lineFamily hK h0 hu hS with hF
  have hslack (a : List ℤ) : (FacetPole.slack4 N a n j : ℝ) =
      ∑ i : Fin N, (a.getD i 0 : ℝ) * (n i : ℝ) + (a.getD N 0 : ℝ) * (2 + j : ℝ) := by
    simp only [FacetPole.slack4]
    push_cast
    rfl
  obtain ⟨t, h1, h2, h3⟩ := F.complete (fun i => (n i : ℝ)) (2 + j) fun a ha => by
    rw [← hslack]
    exact_mod_cast h a ha
  -- the exponents which occur
  have hzero {a : List ℤ} (ha : a ∈ F.U) (h4 : FacetPole.slack4 N a n j = 0)
      (l : Fin F.G.length) (hl : 0 < t l) : rowNat N a (F.G.get l).1 = 0 := by
    have h5 : ∑ l, t l * (rowNat N a (F.G.get l).1 : ℝ) = 0 := by
      have h6 := hslack a
      rw [h4, Int.cast_zero, h3] at h6
      rw [h6]
      simp only [h2, rowNat]
      push_cast
      simp only [mul_add, sum_add_distrib, mul_sum]
      rw [sum_comm]
      congr 1
      · exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
      · exact sum_congr rfl fun l _ => by ring
    have h6 := (sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg (h1 l) (by
      exact_mod_cast F.valid a ha _ (List.get_mem _ _))).1 h5 l (mem_univ l)
    exact_mod_cast (mul_eq_zero.1 h6).resolve_left hl.ne'
  have hmem (l : Fin F.G.length) := mem_allG.1 (show F.G.get l ∈ allG u Phi from List.get_mem _ _)
  obtain ⟨b₀, h₀, hz₀⟩ : ∃ b₀, IsBase u b₀ ∧ ∀ r ∈ rowV N ''
      {a | a ∈ F.U ∧ FacetPole.slack4 N a n j = 0}, ev r b₀ = 0 := by
    by_contra! hno
    refine ht.ne ?_
    have h4 (l : Fin F.G.length) : t l * ∑ i : Fin N, ((F.G.get l).1.getD i 0 : ℝ) =
        t l * (L + 1) := by
      rcases (h1 l).eq_or_lt with h5 | h5
      · rw [← h5, zero_mul, zero_mul]
      · rcases (hmem l).1 with ⟨b, hb, h6⟩ | ⟨q, -, h6⟩
        · obtain ⟨_, ⟨a, ⟨ha, ha'⟩, rfl⟩, h7⟩ := hno b hb
          refine absurd ?_ h7
          rw [ev_rowV, h6, hzero ha ha' l h5, Int.cast_zero]
        · rw [← h6]
          have h7 := sum_expL q
          congr 1
          exact_mod_cast h7
    have h5 : ∑ i, (n i : ℝ) = (L + 1) * (2 + j) := by
      rw [h3, mul_sum]
      simp only [h2]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [← mul_sum, h4, mul_comm]
    exact_mod_cast h5
  refine hK.finrank_le ?_ ?_ h₀ hz₀ fun i => ?_
  · rintro _ ⟨a, ⟨ha, -⟩, rfl⟩ b hb
    rw [ev_rowV]
    exact_mod_cast F.valid a ha (expL b, 1) (mem_allG.2 ⟨.inl ⟨b, hb, rfl⟩, rfl⟩)
  · rintro _ ⟨a, ⟨ha, -⟩, rfl⟩ q hq
    rw [ev_rowV]
    exact_mod_cast F.valid a ha (expL q, 1) (mem_allG.2 ⟨.inr ⟨q, hq, rfl⟩, rfl⟩)
  · obtain ⟨l, h4, h5⟩ : ∃ l, 0 < t l ∧ (F.G.get l).1.getD i 0 ≠ 0 := by
      by_contra! hno
      have h4 : (n i : ℝ) = 0 := by
        rw [h2]
        refine sum_eq_zero fun l _ => ?_
        rcases (h1 l).eq_or_lt with h5 | h5
        · rw [← h5, zero_mul]
        · rw [hno l h5, Nat.cast_zero, mul_zero]
      have h5 := hn i
      have h6 : n i = 0 := by exact_mod_cast h4
      omega
    have hz {M : ℕ} (q : Fin M → Fin N) (hq : expL q = (F.G.get l).1) : (∀ r ∈ rowV N ''
        {a | a ∈ F.U ∧ FacetPole.slack4 N a n j = 0}, ev r q = 0) ∧ ∃ k, q k = i := by
      constructor
      · rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩
        rw [ev_rowV, hq, hzero ha ha' l h4, Int.cast_zero]
      · rw [← hq, expL_getD, cnt, card_ne_zero] at h5
        obtain ⟨k, hk⟩ := h5
        exact ⟨k, by simpa using hk⟩
    rcases (hmem l).1 with ⟨b, hb, h6⟩ | ⟨q, hq, h6⟩
    · obtain ⟨h7, k, hk⟩ := hz b h6
      exact .inl ⟨b, k, hb, h7, hk⟩
    · obtain ⟨h7, k, hk⟩ := hz q h6
      exact .inr ⟨q, k, hq, h7, hk⟩

end QED.DimReg.LineCone

end
