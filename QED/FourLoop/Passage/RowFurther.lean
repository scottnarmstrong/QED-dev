/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The functions of the further rows

A further row `X` for the functions `G` stands for the function `(∑ j, X j * G j) / lead`, which is
defined where `lead` does not vanish. Near an end of the path this is the case.

* `OpenEnd`: what is used of an end, for a point approached from the right and for infinity;
* `Further.fn`: the function of a further row, and `Further.eventually_fn`: its equation;
* `Further.fn_deriv`: **by the test `derivTest`, the function of one row is the derivative of the
  function of another row**, near the end;
* `Size.isBd`: the test of a size, for a function with a known bound.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Filter Topology

noncomputable section

/-- An end of the path: what holds near the end also holds in neighbourhoods of the points near the
end, and near the end there are no roots of a given polynomial. -/
structure OpenEnd (l : Filter ℝ) : Prop where
  nhds : ∀ {p : ℝ → Prop}, (∀ᶠ x in l, p x) → ∀ᶠ x in l, ∀ᶠ y in 𝓝 x, p y
  roots : ∀ s : Finset ℝ, ∀ᶠ x in l, x ∉ s

theorem openEnd_right (a : ℝ) : OpenEnd (𝓝[>] a) where
  nhds {p} h := by
    filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with x h1 h2
    rwa [IsOpen.nhdsWithin_eq isOpen_Ioi h2] at h1
  roots s := by
    have h1 : ∀ᶠ x in 𝓝[≠] a, x ∉ s := by
      have h2 : ((s.erase a : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 a :=
        (s.erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with x h3 h4 h5
      exact h3 (mem_coe.2 (mem_erase.2 ⟨h4, h5⟩))
    exact h1.filter_mono (nhdsWithin_mono a fun x hx => ne_of_gt hx)

theorem openEnd_top : OpenEnd atTop where
  nhds {p} h := by
    obtain ⟨R, hR⟩ := eventually_atTop.1 h
    filter_upwards [eventually_gt_atTop R] with x hx
    filter_upwards [lt_mem_nhds hx] with y hy using hR y hy.le
  roots s := by
    obtain ⟨R, hR⟩ := s.bddAbove
    filter_upwards [eventually_gt_atTop R] with x hx h1
    exact absurd (hR h1) (not_le.2 hx)

variable {l : Filter ℝ}

/-- Functions which agree near the end have derivatives which agree near the end. -/
theorem OpenEnd.deriv (hl : OpenEnd l) {f g : ℝ → ℝ} (h : f =ᶠ[l] g) :
    _root_.deriv f =ᶠ[l] _root_.deriv g := by
  filter_upwards [hl.nhds h] with x h1 using Filter.EventuallyEq.deriv_eq h1

/-- Not all numbers of the list are zero. -/
def nonzeroL (l : List ℤ) : Bool := l.any fun c => !Nat.beq (Int.natAbs c) 0

theorem polL_ne_zero {p : List ℤ} (h : nonzeroL p = true) : polL p ≠ 0 := by
  obtain ⟨c, h1, h2⟩ := List.any_eq_true.1 h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h1
  intro h3
  have h4 : (polL p).coeff k = (0 : ℤ[X]).coeff k := by rw [h3]
  simp only [coeff_polL, coeff_zero] at h4
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at h4
  rw [h4] at h2
  exact absurd h2 (by decide)

/-- The first coefficient of a further row does not vanish near the end. -/
theorem OpenEnd.ne (hl : OpenEnd l) {p : List ℤ} (h : nonzeroL p = true) :
    ∀ᶠ x in l, evp p x ≠ 0 := by
  have h1 : (polL p).map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).2 (polL_ne_zero h)
  filter_upwards [hl.roots ((polL p).map (Int.castRingHom ℝ)).roots.toFinset] with x h2 h3
  refine h2 (Multiset.mem_toFinset.2 ((mem_roots h1).2 ?_))
  rw [IsRoot, eval_map, ← h3, ← aeval_polL]
  rfl

variable {N : ℕ} {G : ℝ → Fin N → ℝ}

/-- **The function of a further row.** -/
def Further.fn (X : Further) (G : ℝ → Fin N → ℝ) (x : ℝ) : ℝ :=
  (∑ j : Fin N, evp (X.get j) x * G x j) / evp X.1 x

theorem Further.mul_fn (X : Further) {x : ℝ} (h : evp X.1 x ≠ 0) :
    evp X.1 x * X.fn G x = ∑ j : Fin N, evp (X.get j) x * G x j := mul_div_cancel₀ _ h

/-- The equations of all further rows near the end. -/
theorem Further.eventually_fn (hl : OpenEnd l) {Xs : List Further}
    (h : (Xs.all fun X => nonzeroL X.1) = true) : ∀ᶠ x in l, ∀ e : Fin Xs.length,
      evp Xs[e].1 x * Xs[e].fn G x = ∑ j : Fin N, evp (Xs[e].get j) x * G x j :=
  eventually_all.2 fun e =>
    (hl.ne (List.all_eq_true.1 h _ (List.getElem_mem e.2))).mono fun _ hx => mul_fn _ hx

/-- **The derivative of the function of a further row** is the function of the next row. -/
theorem Further.fn_deriv (hl : OpenEnd l) {S : List Col} {X X' : Further} {c : List ℤ}
    {Y : List (ℕ × List ℤ)} (h : derivTest S N X X' c Y = true) (hS : incrs S = true)
    (hN : N ≤ S.length) (h1 : nonzeroL X.1 = true) (h2 : nonzeroL X'.1 = true)
    (hG : ∀ᶠ x in l, ∀ i, DifferentiableAt ℝ (fun x => G x i) x)
    (hE : ∀ᶠ x in l, ∀ i : Fin N, evp (eqLead S i) x * _root_.deriv (fun x => G x i) x =
      ∑ j : Fin N, evp (eqCoef S i j) x * G x j) : X'.fn G =ᶠ[l] _root_.deriv (X.fn G) := by
  filter_upwards [hl.nhds (((hl.ne h1).and (hl.ne h2)).and (hG.and hE))] with x hx
  obtain ⟨s, h3, h4, h5⟩ := eventually_nhds_iff.1 hx
  have h6 := (derivTest_sound h hS hN h4 (fun y hy => (h3 y hy).1.1)
    (fun y hy i => ((h3 y hy).2.1 i).hasDerivAt) (fun y hy => (h3 y hy).2.2)
    (fun y hy => mul_fn _ (h3 y hy).1.1) x h5).2
  rw [Further.fn, ← h6, mul_div_cancel_left₀ _ (h3 x h5).1.2]

theorem Further.sum_cons {l l' : List ℤ} {a : Fin N} {p : List ℤ} {L : List (ℕ × List ℤ)}
    (h : Further.get (l', L) a = []) (g : Fin N → ℝ) (x : ℝ) :
    ∑ j : Fin N, evp (Further.get (l, ((a : ℕ), p) :: L) j) x * g j =
      evp p x * g a + ∑ j : Fin N, evp (Further.get (l', L) j) x * g j := by
  have h1 := sum_erase_add univ (fun j : Fin N => evp (Further.get (l', L) j) x * g j) (mem_univ a)
  rw [h, evp_nil, zero_mul, add_zero] at h1
  rw [← sum_erase_add _ _ (mem_univ a), ← h1, add_comm]
  congr 1
  · change evp (bif Nat.beq a a then p else _) x * g a = _
    rw [Nat.beq_refl]
    rfl
  · refine sum_congr rfl fun j hj => ?_
    change evp (bif Nat.beq a j then p else Further.get (l', L) j) x * g j = _
    rw [Bool.eq_false_iff.2 fun h' => (mem_erase.1 hj).1 (Fin.ext (Nat.eq_of_beq_eq_true h')).symm]
    rfl

/-- The function of a row with one entry. -/
theorem Further.fn_one (l p : List ℤ) (a : Fin N) (x : ℝ) :
    Further.fn (l, [((a : ℕ), p)]) G x = evp p x * G x a / evp l x := by
  rw [Further.fn, sum_cons (l' := []) (by rfl)]
  simp [Further.get]

/-- The function of a row with two entries. -/
theorem Further.fn_two (l p q : List ℤ) {a b : Fin N} (h : b ≠ a) (x : ℝ) :
    Further.fn (l, [((a : ℕ), p), ((b : ℕ), q)]) G x =
      (evp p x * G x a + evp q x * G x b) / evp l x := by
  have h1 : Nat.beq b a = false :=
    Bool.eq_false_iff.2 fun h' => h (Fin.ext (Nat.eq_of_beq_eq_true h'))
  have h2 : Further.get ([], [((b : ℕ), q)]) a = [] := by
    change (bif Nat.beq b a then q else []) = []
    rw [h1]
    rfl
  rw [Further.fn, sum_cons h2, sum_cons (l' := []) (by rfl)]
  simp [Further.get]

/-! ### The size of a function with a known bound -/

/-- The size is a bound with the power `r` of the variable. -/
def Size.isBd (σ : Size) (r : ℚ) : Bool :=
  match σ with
  | .bd p q => decide (0 < q) && decide ((p / q : ℚ) = r)
  | .lim _ => false

theorem Size.isBd_iff {σ : Size} {r : ℚ} (h : σ.isBd r = true) :
    ∃ (p : ℤ) (q : ℕ), σ = .bd p q ∧ 0 < q ∧ (p : ℝ) / q = r := by
  cases σ with
  | lim k => exact absurd (show false = true from h) (by decide)
  | bd p q =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    exact ⟨p, q, rfl, of_decide_eq_true h1, by rw [← of_decide_eq_true h2]; push_cast; rfl⟩

end

end QED.FourLoop.Passage.Leg
