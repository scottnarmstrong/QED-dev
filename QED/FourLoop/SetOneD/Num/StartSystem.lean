/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartRowCheck
public import QED.FourLoop.SetOneD.Num.StartRest
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expansions of the solutions of a system of differential equations at `s = 0`

A system of differential equations (`MRow`) consists of blocks of at most three functions; the
right sides contain functions of the same block and of earlier blocks. If three tables satisfy the
equations (`rowK`), a combination of the tables with constant coefficients has the same values at
`s = 0` as the functions, and the matrices of the blocks are regular (`regK`), then the
combination is the expansion of the functions (`system_agrees`).
-/

@[expose] public section

open Polynomial Filter Topology QED.FourLoop.QuenchedLoop.Num.Red
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

namespace QED.FourLoop.QuenchedLoop.Num

/-! ### Sums over lists of functions -/

/-- The coefficient of the function of number `c`. -/
noncomputable def coefP (L : List (ℕ × ℕ × List (List ℤ))) (ε : ℝ) (c : ℕ) : ℝ[X] :=
  (L.map fun e => if e.1 = c then X ^ e.2.1 * pvP e.2.2 ε else 0).sum

theorem sumP_nil (P : ℕ → ℝ[X]) (ε : ℝ) : sumP P [] ε = 0 := rfl

theorem sumP_cons (P : ℕ → ℝ[X]) (e : ℕ × ℕ × List (List ℤ)) (L) (ε : ℝ) :
    sumP P (e :: L) ε = X ^ e.2.1 * pvP e.2.2 ε * P e.1 + sumP P L ε := rfl

theorem sumP_append (P : ℕ → ℝ[X]) (L L' : List (ℕ × ℕ × List (List ℤ))) (ε : ℝ) :
    sumP P (L ++ L') ε = sumP P L ε + sumP P L' ε := by simp [sumP]

theorem sumP_fiber {ι : Type*} [Fintype ι] (j : ι → ℕ) (hj : Function.Injective j)
    (P : ℕ → ℝ[X]) (ε : ℝ) (L : List (ℕ × ℕ × List (List ℤ))) (h : ∀ e ∈ L, ∃ i, j i = e.1) :
    sumP P L ε = ∑ i, coefP L ε (j i) * P (j i) := by
  classical
  induction L with
  | nil => simp [sumP_nil, coefP]
  | cons e L ih =>
    obtain ⟨i, hi⟩ := h e (by simp)
    rw [sumP_cons, ih fun e he => h e (by simp [he])]
    have h1 (c) : coefP (e :: L) ε c =
      (if e.1 = c then X ^ e.2.1 * pvP e.2.2 ε else 0) + coefP L ε c := rfl
    simp only [h1, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left hi.symm, hi]
    · intro b _ hb
      rw [ite_eq_right fun h2 => hb (hj (h2.symm.trans hi.symm)), zero_mul]
    · simp

/-! ### Combinations of tables -/

/-- **The combination of three tables** with the coefficients `c`. -/
noncomputable def tabP (rs : List (List ℤ)) (tab : Fin 3 → ℕ → List (List ℤ)) (c : Fin 3 → ℝ)
    (ε : ℝ) (a : ℕ) : ℝ[X] := ∑ v, C (c v) * serP rs (tab v a) ε

theorem sumP_tabP (rs : List (List ℤ)) (tab : Fin 3 → ℕ → List (List ℤ)) (c : Fin 3 → ℝ) (ε : ℝ)
    (L : List (ℕ × ℕ × List (List ℤ))) : sumP (tabP rs tab c ε) L ε =
      ∑ v, C (c v) * sumP (fun b => serP rs (tab v b) ε) L ε := by
  induction L with
  | nil => simp [sumP_nil]
  | cons e L ih =>
    simp only [sumP_cons, ih, mul_add, Finset.sum_add_distrib, tabP, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring

theorem tabP_row {W D : ℕ} {rs : List (List ℤ)} {tab : Fin 3 → ℕ → List (List ℤ)} {R : MRow}
    {a : ℕ} (h : ∀ v, rowK W D rs (tab v) R a = true) {ε : ℝ} (h0 : denV rs ε ≠ 0)
    (c : Fin 3 → ℝ) :
    X ^ (R.w + (R.M + 1)) ∣ X * (X ^ R.w * pvP R.q ε) * derivative (tabP rs tab c ε a) -
      sumP (tabP rs tab c ε) R.all ε := by
  have h2 := Finset.dvd_sum fun v (_ : v ∈ Finset.univ) =>
    (rowK_ok (h v) h0).mul_left (C (c v))
  convert h2 using 1
  rw [sumP_tabP, tabP, derivative_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [derivative_C_mul]
  ring

/-! ### Regular matrices -/

/-- The determinant of a matrix with at most three rows. -/
def det3 {R : Type*} [CommRing R] : ℕ → (ℕ → ℕ → R) → R
  | 1, f => f 0 0
  | 2, f => f 0 0 * f 1 1 - f 0 1 * f 1 0
  | 3, f => f 0 0 * (f 1 1 * f 2 2 - f 1 2 * f 2 1) - f 0 1 * (f 1 0 * f 2 2 - f 1 2 * f 2 0) +
      f 0 2 * (f 1 0 * f 2 1 - f 1 1 * f 2 0)
  | _, _ => 0

theorem kernel_zero {n : ℕ} {f : ℕ → ℕ → ℝ} (h : det3 n f ≠ 0) {v : Fin n → ℝ}
    (hv : ∀ i : Fin n, ∑ j : Fin n, f i j * v j = 0) : v = 0 := by
  have h1 : (Matrix.of fun i j : Fin n => f i j).det ≠ 0 := by
    match n, h with
    | 1, h => simpa [det3] using h
    | 2, h => simpa [det3, Matrix.det_fin_two] using h
    | 3, h =>
      rw [Matrix.det_fin_three]
      simp only [det3] at h
      intro h2
      refine h (Eq.trans ?_ h2)
      simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    | 0, h => exact absurd rfl h
    | n + 4, h => exact absurd rfl h
  exact Matrix.eq_zero_of_mulVec_eq_zero h1 (funext hv)

/-- The value of a list of coefficients at an integer. -/
def evZ (l : List ℤ) (x : ℤ) : ℤ := l.foldr (fun c r => c + x * r) 0

theorem evZ_cast (l : List ℤ) (x : ℤ) : ((evZ l x : ℤ) : ℝ) = ev l x := by
  induction l with
  | nil => simp [evZ, ev_nil]
  | cons c l ih =>
    rw [ev_cons, ← ih]
    simp [evZ]

/-- **The matrix of a block** for the coefficient of `s ^ k`, in terms of the values `g` of the
coefficients at `s = 0`. The block starts at `b`. -/
def blockEnt {R : Type*} [CommRing R] (g : List ℤ → R) (Rs : ℕ → MRow) (b k i j : ℕ) : R :=
  (if i = j then (k : R) * g ((Rs (b + i)).q.headD []) else 0) -
    ((Rs (b + i)).own.map fun e => if e.1 = b + j then g (e.2.headD []) else 0).sum

/-- **The matrices are regular**: their determinants do not vanish at the integer `x`. A block is
given by its start, its size and its order. -/
def regK (x : ℤ) (Rs : ℕ → MRow) (B : List (ℕ × ℕ × ℕ)) : Bool :=
  B.all fun b => (List.range b.2.2).all fun k =>
    det3 b.2.1 (blockEnt (evZ · x) Rs b.1 (k + 1)) != 0

/-- A function given by a polynomial. -/
def IsPoly (f : ℝ → ℝ) : Prop := ∃ P : ℝ[X], ∀ x, P.eval x = f x

namespace IsPoly

variable {f g : ℝ → ℝ}

theorem const (c : ℝ) : IsPoly fun _ => c := ⟨C c, by simp⟩
theorem add : IsPoly f → IsPoly g → IsPoly fun x => f x + g x := by
  rintro ⟨P, h⟩ ⟨Q, h'⟩; exact ⟨P + Q, by simp [h, h']⟩
theorem sub : IsPoly f → IsPoly g → IsPoly fun x => f x - g x := by
  rintro ⟨P, h⟩ ⟨Q, h'⟩; exact ⟨P - Q, by simp [h, h']⟩
theorem mul : IsPoly f → IsPoly g → IsPoly fun x => f x * g x := by
  rintro ⟨P, h⟩ ⟨Q, h'⟩; exact ⟨P * Q, by simp [h, h']⟩

theorem ev (l : List ℤ) : IsPoly (ev l) := by
  induction l with
  | nil => exact const 0
  | cons c l ih => exact (const c).add (IsPoly.mul ⟨X, fun x => eval_X⟩ ih)

theorem list_sum {α : Type*} (L : List α) {F : α → ℝ → ℝ} (h : ∀ a ∈ L, IsPoly (F a)) :
    IsPoly fun x => (L.map fun a => F a x).sum := by
  induction L with
  | nil => exact const 0
  | cons a L ih => exact (h a (by simp)).add (ih fun a ha => h a (by simp [ha]))

theorem list_prod {α : Type*} (L : List α) {F : α → ℝ → ℝ} (h : ∀ a ∈ L, IsPoly (F a)) :
    IsPoly fun x => (L.map fun a => F a x).prod := by
  induction L with
  | nil => exact const 1
  | cons a L ih => exact (h a (by simp)).mul (ih fun a ha => h a (by simp [ha]))

theorem det {F : ℕ → ℕ → ℝ → ℝ} (h : ∀ i j, IsPoly (F i j)) :
    ∀ n, IsPoly fun x => det3 n fun i j => F i j x
  | 0 => const 0
  | 1 => h 0 0
  | 2 => ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  | 3 => (((h 0 0).mul (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))).sub
      ((h 0 1).mul (((h 1 0).mul (h 2 2)).sub ((h 1 2).mul (h 2 0))))).add
      ((h 0 2).mul (((h 1 0).mul (h 2 1)).sub ((h 1 1).mul (h 2 0))))
  | _ + 4 => const 0

/-- A polynomial that is not zero at one point has no zeros near `x`, except possibly `x`. -/
theorem eventually_ne (h : IsPoly f) {x₀ : ℝ} (h0 : f x₀ ≠ 0) (x : ℝ) :
    ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := by
  obtain ⟨P, hP⟩ := h
  have h1 : P ≠ 0 := fun h => h0 (by rw [← hP, h, eval_zero])
  have h2 : ((P.roots.toFinset : Set ℝ) \ {x})ᶜ ∈ 𝓝 x :=
    ((P.roots.toFinset.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl).mem_nhds
      (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with y hy hx h3
  exact hy ⟨by simp [h1, hP, h3], hx⟩

end IsPoly

/-- **What is needed of `ε`**: the denominators and the determinants are not zero. -/
def Regular (rs : List (List ℤ)) (Rs : ℕ → MRow) (B : List (ℕ × ℕ × ℕ)) (ε : ℝ) : Prop :=
  denV rs ε ≠ 0 ∧ ∀ b ∈ B, ∀ k < b.2.2, det3 b.2.1 (blockEnt (ev · ε) Rs b.1 (k + 1)) ≠ 0

theorem eventually_regular {rs : List (List ℤ)} {Rs : ℕ → MRow} {B : List (ℕ × ℕ × ℕ)} {x : ℤ}
    (h0 : rs.all (fun r => evZ r x != 0) = true) (h : regK x Rs B = true) (y : ℝ) :
    ∀ᶠ ε in 𝓝[≠] y, Regular rs Rs B ε := by
  refine Eventually.and ?_ ?_
  · refine (IsPoly.list_prod rs fun r _ => IsPoly.ev r).eventually_ne (x₀ := x) ?_ y
    refine List.prod_ne_zero fun h1 => ?_
    obtain ⟨r, hr, h2⟩ := List.mem_map.1 h1
    have h3 := List.all_eq_true.1 h0 r hr
    rw [← evZ_cast, Int.cast_eq_zero] at h2
    simp [h2] at h3
  · have h1 : ∀ b ∈ B, ∀ k ∈ Finset.range b.2.2,
        ∀ᶠ ε in 𝓝[≠] y, det3 b.2.1 (blockEnt (ev · ε) Rs b.1 (k + 1)) ≠ 0 := by
      intro b hb k hk
      refine (IsPoly.det (fun i j => ?_) _).eventually_ne (x₀ := x) ?_ y
      · refine IsPoly.sub ?_ (IsPoly.list_sum _ fun e _ => ?_)
        · split_ifs
          · exact (IsPoly.const _).mul (IsPoly.ev _)
          · exact IsPoly.const 0
        · split_ifs
          · exact IsPoly.ev _
          · exact IsPoly.const 0
      · have h2 := List.all_eq_true.1 (List.all_eq_true.1 h b hb) k
          (List.mem_range.2 (Finset.mem_range.1 hk))
        have h3 : det3 b.2.1 (blockEnt (ev · (x : ℝ)) Rs b.1 (k + 1)) =
            ((det3 b.2.1 (blockEnt (evZ · x) Rs b.1 (k + 1)) : ℤ) : ℝ) := by
          have h4 (i j) : blockEnt (ev · (x : ℝ)) Rs b.1 (k + 1) i j =
              ((blockEnt (evZ · x) Rs b.1 (k + 1) i j : ℤ) : ℝ) := by
            simp only [blockEnt, Int.cast_sub, Int.cast_ite, Int.cast_mul, Int.cast_natCast,
              Int.cast_zero, evZ_cast, Int.cast_list_sum, List.map_map]
            congr 3
            funext e
            simp only [Function.comp_apply, Int.cast_ite, evZ_cast, Int.cast_zero]
          rcases b.2.1 with - | - | - | - | n <;> simp [det3, h4]
        change det3 b.2.1 (blockEnt (ev · (x : ℝ)) Rs b.1 (k + 1)) ≠ 0
        rw [h3]
        exact_mod_cast (by simpa using h2 :
          det3 b.2.1 (blockEnt (evZ · x) Rs b.1 (k + 1)) ≠ 0)
    have h2 := (eventually_all_finite (List.finite_toSet B)).2 fun b hb =>
      (Filter.eventually_all_finset _).2 (h1 b hb)
    exact h2.mono fun ε h b hb k hk => h b hb k (Finset.mem_range.2 hk)

/-! ### The expansions -/

/-- **The shape of the system**: the block `(b, n, M)` starts at `b`, has `n` functions and the
order `M`; the functions of earlier blocks are known to a sufficient order. -/
def shapeK (Rs : ℕ → MRow) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | m, b :: B => b.1 == m && (List.range b.2.1).all (fun i => (Rs (m + i)).M == b.2.2 &&
      (Rs (m + i)).own.all (fun e => decide (m ≤ e.1 ∧ e.1 < m + b.2.1)) &&
      (Rs (m + i)).low.all fun e => decide (e.1 < m ∧
        (Rs (m + i)).w + b.2.2 ≤ e.2.1 + (Rs e.1).M)) && shapeK Rs (m + b.2.1) B

/-- The number of functions. -/
def total (B : List (ℕ × ℕ × ℕ)) : ℕ := (B.map fun b => b.2.1).sum

section

variable {Rs : ℕ → MRow} {rs : List (List ℤ)} {P T : ℕ → ℝ[X]} {ε : ℝ}

/-- **Uniqueness** of the solutions with given values at `s = 0`. -/
theorem system_unique : ∀ (B : List (ℕ × ℕ × ℕ)) (m : ℕ), shapeK Rs m B = true →
    (∀ b ∈ B, ∀ k < b.2.2, det3 b.2.1 (blockEnt (ev · ε) Rs b.1 (k + 1)) ≠ 0) →
    (∀ a < m + total B, X ^ ((Rs a).w + ((Rs a).M + 1)) ∣
      X * (X ^ (Rs a).w * pvP (Rs a).q ε) * derivative (P a) - sumP P (Rs a).all ε) →
    (∀ a < m + total B, X ^ ((Rs a).w + ((Rs a).M + 1)) ∣
      X * (X ^ (Rs a).w * pvP (Rs a).q ε) * derivative (T a) - sumP T (Rs a).all ε) →
    (∀ a < m + total B, (P a).eval 0 = (T a).eval 0) →
    (∀ a < m, X ^ ((Rs a).M + 1) ∣ P a - T a) →
    ∀ a < m + total B, X ^ ((Rs a).M + 1) ∣ P a - T a
  | [], m, _, _, _, _, _, h => by simpa [total] using h
  | (b, n, M) :: B, m, hs, hk, hP, hT, h0, h => by
    simp only [shapeK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hs
    obtain ⟨⟨rfl, h1⟩, h2⟩ := hs
    have ht : b + total ((b, n, M) :: B) = b + n + total B := by simp [total, add_assoc]
    rw [ht] at hP hT h0 ⊢
    refine system_unique B (b + n) h2 (fun c hc => hk c (by simp [hc])) hP hT h0 fun a ha => ?_
    rcases lt_or_ge a b with hab | hab
    · exact h a hab
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hi : i < n := by omega
    rw [(h1 i hi).1.1]
    have key (Q : ℕ → ℝ[X]) (i : Fin n) : sumP Q (Rs (b + i)).all ε =
        ∑ j : Fin n, X ^ (Rs (b + i)).w * ((Rs (b + i)).own.map fun e =>
          if e.1 = b + j then pvP e.2 ε else 0).sum * Q (b + j) +
        ∑ c : Fin b, coefP (Rs (b + i)).low ε c * Q c := by
      rw [MRow.all, sumP_append, sumP_fiber (fun j : Fin n => b + j)
        (fun x y h => Fin.ext (Nat.add_left_cancel h)) Q ε (_ : List _),
        sumP_fiber (fun c : Fin b => (c : ℕ)) Fin.val_injective Q ε (Rs (b + i)).low]
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [coefP, List.map_map, ← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
        simp only [Function.comp_apply, mul_ite, mul_zero]
      · intro e he
        exact ⟨⟨e.1, ((h1 i i.2).2 e he).1⟩, rfl⟩
      · intro e he
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        have h3 := (h1 i i.2).1.2 e' he'
        exact ⟨⟨e'.1 - b, by omega⟩, by simp only; omega⟩
    have hM (i : Fin n) : (Rs (b + i)).M = M := (h1 i i.2).1.1
    have hb (i : Fin n) : b + (i : ℕ) < b + n + total B := by have := i.2; omega
    refine rows_unique (ι := Fin n) (κ := Fin b) (w := fun i => (Rs (b + i)).w)
      (q := fun i => pvP (Rs (b + i)).q ε)
      (N := fun i j => ((Rs (b + i)).own.map fun e => if e.1 = b + j then pvP e.2 ε else 0).sum)
      (N' := fun i c => coefP (Rs (b + i)).low ε c) (P := fun i => P (b + i))
      (T := fun i => T (b + i)) (P' := fun c => P c) (T' := fun c => T c)
      (fun i => ?_) (fun i => ?_) (fun i c => ?_) (fun i => h0 _ (hb i)) (fun k hk1 hk2 v hv => ?_)
      ⟨i, hi⟩
    · have h3 := hP _ (hb i)
      rwa [key, hM] at h3
    · have h3 := hT _ (hb i)
      rwa [key, hM] at h3
    · have h4 (L : List (ℕ × ℕ × List (List ℤ))) (hL : ∀ e ∈ L, e.1 < b ∧
          (Rs (b + i)).w + M ≤ e.2.1 + (Rs e.1).M) :
          X ^ ((Rs (b + i)).w + (M + 1)) ∣ coefP L ε c * (P c - T c) := by
        induction L with
        | nil => simp [coefP]
        | cons e L ih =>
          have h5 : coefP (e :: L) ε c =
            (if e.1 = c then X ^ e.2.1 * pvP e.2.2 ε else 0) + coefP L ε c := rfl
          rw [h5, add_mul]
          refine dvd_add ?_ (ih fun e he => hL e (by simp [he]))
          obtain ⟨h6, h7⟩ := hL e (by simp)
          split_ifs with h8
          · have h9 := h c c.2
            rw [← h8] at h9 ⊢
            refine (pow_dvd_pow X (show _ ≤ e.2.1 + ((Rs e.1).M + 1) by omega)).trans ?_
            rw [pow_add, mul_assoc]
            exact mul_dvd_mul_left _ (h9.mul_left _)
          · simp
      exact h4 _ (h1 i i.2).2
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      refine kernel_zero (hk (b, n, M) (by simp) k (show k < M by omega)) fun i => ?_
      have h3 := hv i
      have e1 (p : List (List ℤ)) : (pvP p ε).eval 0 = ev (p.headD []) ε := by
        cases p with
        | nil => simp [pvP, ev_nil]
        | cons r p => simp [pvP]
      have e2 (j : Fin n) : (((Rs (b + i)).own.map fun e =>
          if e.1 = b + j then pvP e.2 ε else 0).sum).eval 0 = ((Rs (b + i)).own.map fun e =>
          if e.1 = b + j then ev (e.2.headD []) ε else 0).sum := by
        induction (Rs (b + i)).own with
        | nil => simp
        | cons e L ih =>
          rw [List.map_cons, List.sum_cons, eval_add, ih, List.map_cons, List.sum_cons]
          congr 1
          split_ifs
          · exact e1 _
          · simp
      simp only [e1, e2] at h3
      simp only [blockEnt, sub_mul, Finset.sum_sub_distrib, ← h3, ite_mul, zero_mul]
      simp [Fin.val_inj]

/-- **The expansions of the functions of a system.** The functions `f a` have the derivatives
`f' a` which satisfy the differential equations near `s = 0`; they have expansions of every order
(`h2`); their values at `s = 0` are those of the tables (`h3`). -/
theorem system_agrees {W D : ℕ} {tab : Fin 3 → ℕ → List (List ℤ)} {B : List (ℕ × ℕ × ℕ)}
    (hs : shapeK Rs 0 B = true) (hr : Regular rs Rs B ε)
    (ht : ∀ a < total B, ∀ v, rowK W D rs (tab v) (Rs a) a = true) {f f' : ℕ → ℝ → ℝ}
    {c : Fin 3 → ℝ}
    (h1 : ∀ a < total B, ∀ᶠ s in 𝓝[>] 0, HasDerivAt (f a) (f' a s) s ∧
      s ^ (Rs a).w * pv (Rs a).q s ε * (s * f' a s) =
        ((Rs a).all.map fun e => s ^ e.2.1 * pv e.2.2 s ε * f e.1 s).sum)
    (h2 : ∀ a < total B, ∀ K, ∃ p : ℝ[X], p.eval 0 = (tabP rs tab c ε a).eval 0 ∧
      Agrees (f a) p K) {a : ℕ} (ha : a < total B) :
    Agrees (f a) (tabP rs tab c ε a) (Rs a).M := by
  have low : ∀ a < total B, ∀ e ∈ (Rs a).all, e.1 < total B := by
    have : ∀ (B : List (ℕ × ℕ × ℕ)) (m : ℕ), shapeK Rs m B = true → ∀ a, m ≤ a →
        a < m + total B → ∀ e ∈ (Rs a).all, e.1 < m + total B := by
      intro B
      induction B with
      | nil => intro m _ a h h'; simp [total] at h'; omega
      | cons b B ih =>
        obtain ⟨b, n, M⟩ := b
        intro m hs a h h' e he
        have ht : m + total ((b, n, M) :: B) = m + n + total B := by simp [total, add_assoc]
        rw [ht] at h' ⊢
        simp only [shapeK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
          decide_eq_true_eq] at hs
        obtain ⟨⟨rfl, h1⟩, h2⟩ := hs
        rcases lt_or_ge a (b + n) with h3 | h3
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
          have h4 := h1 i (by omega)
          rcases List.mem_append.1 he with h5 | h5
          · obtain ⟨e', h6, rfl⟩ := List.mem_map.1 h5
            have := h4.1.2 e' h6
            simp only; omega
          · have := h4.2 e h5
            omega
        · exact ih _ h2 a h3 h' e he
    intro a ha
    simpa using this B 0 hs a (Nat.zero_le _) (by simpa using ha)
  obtain ⟨K, hK⟩ : ∃ K, ∀ a < total B, (Rs a).w + (Rs a).M ≤ K :=
    ⟨(Finset.range (total B)).sup fun a => (Rs a).w + (Rs a).M, fun a ha =>
      Finset.le_sup (f := fun a => (Rs a).w + (Rs a).M) (Finset.mem_range.2 ha)⟩
  have h2' : ∀ a, ∃ p : ℝ[X], a < total B →
      p.eval 0 = (tabP rs tab c ε a).eval 0 ∧ Agrees (f a) p K := fun a => by
    by_cases ha : a < total B
    · obtain ⟨p, hp⟩ := h2 a ha K; exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose P hP using h2'
  have hrow : ∀ a < total B, X ^ ((Rs a).w + ((Rs a).M + 1)) ∣
      X * (X ^ (Rs a).w * pvP (Rs a).q ε) * derivative (P a) - sumP P (Rs a).all ε := by
    intro a ha
    have h3 := row_of_deriv (ι := Fin (Rs a).all.length) (q := X ^ (Rs a).w * pvP (Rs a).q ε)
      (N := fun i => X ^ (Rs a).all[i].2.1 * pvP (Rs a).all[i].2.2 ε)
      (g := fun i => f (Rs a).all[i].1) (P := fun i => P (Rs a).all[i].1) (f' := f' a)
      (hP a ha).2 (fun i => (hP _ (low a ha _ (List.getElem_mem _))).2)
      ((h1 a ha).mono fun s hs => ⟨hs.1, ?_⟩)
    · refine (pow_dvd_pow X (Nat.succ_le_succ (hK a ha))).trans ?_
      convert h3 using 2
      exact (Fin.sum_univ_fun_getElem (Rs a).all
        fun e => X ^ e.2.1 * pvP e.2.2 ε * P e.1).symm
    · simp only [eval_mul, eval_pow, eval_X, pvP_eval]
      refine Eq.trans ?_ (hs.2.trans (Fin.sum_univ_fun_getElem (Rs a).all
        fun e => s ^ e.2.1 * pv e.2.2 s ε * f e.1 s).symm)
      ring
  have h4 := system_unique (P := P) (T := tabP rs tab c ε) B 0 hs hr.2
    (by simpa using hrow) (by simpa using fun a ha => tabP_row (ht a ha) hr.1 c)
    (by simpa using fun a ha => (hP a ha).1) (by simp) a (by simpa using ha)
  have h5 : (Rs a).M ≤ K := (Nat.le_add_left _ _).trans (hK a ha)
  exact ((hP a ha).2.mono h5).of_dvd h4

end

end QED.FourLoop.QuenchedLoop.Num

end
