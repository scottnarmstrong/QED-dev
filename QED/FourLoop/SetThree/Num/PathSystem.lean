/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.LimitIndep
public import QED.Quadrature.ComplexJoin
public import QED.Quadrature.ComplexPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The limit system on a path in the half plane

`SysData.pathRows` is the system for complex panels: the rows of the matrix `A` of `SysData`, and
one more row for the integral with the weight `rho`, divided by `v`, where `T = 4 / (1 - v²)`.

`RowChecks.exists_path`: a solution `F` of the limit system, whose component `i₀` is a function `g`
that is the restriction of a holomorphic function on `Re T > 0`, is continued by functions `W` that
solve `pathRows` for `Re T > 0`, `Im T ≥ 0` wherever the denominators are not zero. At real points
they are the functions `F`, and the real part of the last function is the integral.
-/

@[expose] public section

open Set Polynomial
open QED.TwoLoop.VPUnit (rho)
open QED.Quadrature QED.Quadrature.ObservableMod QED.Quadrature.ComplexPanel
open QED.Quadrature.ListPoly (ev)
open QED.Quadrature.ComplexPanel.P2 (cev cev_cons)
open QED.FourLoop.QuenchedLoop.Num.Red (leE subE)

namespace QED.FourLoop.SetThree.Num

/-- The factors of a denominator at `t = 0`, each as often as its exponent says. -/
def facRow : List (List (List ℤ)) → List ℕ → List (List ℤ)
  | f :: F, k :: e => List.replicate k (f.headD []) ++ facRow F e
  | _, _ => []

theorem pev_append (F G : List (List ℤ)) (T : ℂ) : pev (F ++ G) T = pev F T * pev G T := by
  simp [pev]

theorem pev_replicate (k : ℕ) (f : List ℤ) (T : ℂ) :
    pev (List.replicate k f) T = cev f T ^ k := by simp [pev]

theorem valC_C (r : ℕ) (T : ℂ) (c : ℤ) : valC (r : ℤ) T (C c) = c := by simp [valC]

theorem valC_toP (r : ℕ) (T : ℂ) (l : List ℤ) : valC r T (toP r l) = cev l T := by
  have hX : valC (r : ℤ) T X = T - r := by
    change aeval (T - ((r : ℤ) : ℂ)) (X : ℤ[X]) = _; rw [aeval_X]; push_cast; rfl
  have hC := valC_C r T
  induction l with
  | nil => simp [toP, cev]
  | cons c l ih =>
    change valC r T (C c + (X + C (r : ℤ)) * toP r l) = _
    rw [map_add, map_mul, map_add, hC, hC, hX, ih, cev_cons]
    push_cast; ring

theorem valC_facP (r : ℕ) (T : ℂ) : ∀ (F : List (List (List ℤ))) (e : List ℕ),
    valC r T (facP r F e) = pev (facRow F e) T
  | [], e => by simp [facP, facRow, pev]
  | f :: F, [] => by simp [facP, facRow, pev]
  | f :: F, k :: e => by
    rw [facP, map_mul, map_pow, valC_toP, valC_facP r T F e, facRow, pev_append, pev_replicate]

theorem facRow_nil (F : List (List (List ℤ))) : facRow F [] = [] := by cases F <;> rfl

theorem pev_sub (T : ℂ) : ∀ (F : List (List (List ℤ))) (e x : List ℕ), leE e x = true →
    pev (facRow F x) T * pev (facRow F (subE e x)) T = pev (facRow F e) T
  | F, [], [], _ => by rw [show subE [] [] = [] from rfl, facRow_nil]; simp [pev]
  | _, [], _ :: _, h => absurd h (by exact Bool.false_ne_true)
  | F, a :: e, [], _ => by rw [show subE (a :: e) [] = a :: e from rfl, facRow_nil]; simp [pev]
  | [], a :: e, b :: x, _ => by simp [facRow, pev]
  | f :: F, a :: e, b :: x, h => by
    have h' : (Nat.ble b a && leE e x) = true := h
    rw [Bool.and_eq_true] at h'
    have h1 := pev_sub T F e x h'.2
    have h2 : cev (f.headD []) T ^ b * cev (f.headD []) T ^ (a - b) = cev (f.headD []) T ^ a := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_ble_eq_true h'.1)]
    rw [show subE (a :: e) (b :: x) = (a - b) :: subE e x from rfl, facRow, facRow, facRow,
      pev_append, pev_append, pev_append, pev_replicate, pev_replicate, pev_replicate, ← h1, ← h2]
    ring

/-- The entries of a row that are not empty. -/
def rowEnt (l : List (List ℤ)) (n : ℕ) : List (ℕ × List ℤ) :=
  ((List.range n).map fun j => (j, l.getD j [])).filter fun e => !e.2.isEmpty

namespace SysData

variable (S : SysData)

/-- The factor `1` with the formal degree `k`. -/
def one (k : ℕ) : List ℤ := 1 :: List.replicate k 0

/-- The row `i` of the matrix `A`. The factor `1` with a formal degree is for the case that the
degree of a numerator is larger than that of the denominator. -/
def rowA (i : ℕ) : RowD :=
  ⟨[(S.ak.getD i 0 : ℤ)] :: one (((S.am.getD i []).map List.length).foldr max 0 - 1 -
    deg (facRow S.F (S.ae.getD i []))) :: facRow S.F (S.ae.getD i []), rowEnt (S.am.getD i []) S.n⟩

theorem cev_one (k : ℕ) (T : ℂ) : cev (one k) T = 1 := by
  have h : cev (List.replicate k 0) T = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, cev_cons, ih]; simp
  rw [one, cev_cons, h]; simp

theorem pev_rowA (i : ℕ) (T : ℂ) :
    pev (S.rowA i).den T = S.ak.getD i 0 * pev (facRow S.F (S.ae.getD i [])) T := by
  rw [rowA, pev_cons, pev_cons, cev_one, one_mul, cev_cons]; simp [cev]

/-- The row of the integral. -/
def rowK : RowD := ⟨[[3], [0, 1], [0, 1], [-4, 1]], [(S.i₀, [-8, -2, 1]), (S.n, [0, -6])]⟩

/-- **The system for complex panels**: the limit system and the integral. -/
def pathRows : List RowD := (List.range S.n).map S.rowA ++ [S.rowK]

theorem pathRows_lt {i : ℕ} (h : i < S.n) : S.pathRows.getD i ⟨[], []⟩ = S.rowA i := by
  rw [pathRows, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
  simp [h]

theorem pathRows_last : S.pathRows.getD S.n ⟨[], []⟩ = S.rowK := by
  simp [pathRows]

/-- Each factor of the common denominator occurs in one of the rows. -/
def coverTest (e : List ℕ) : Bool :=
  (List.range e.length).all fun l => (e.getD l 0 == 0) ||
    (List.range S.n).any fun i => 0 < (S.ae.getD i []).getD l 0

theorem sum_rowEnt (l : List (List ℤ)) (n : ℕ) (D : ℂ) (V : ℕ → ℂ) (T : ℂ) :
    ((rowEnt l n).map fun e => cev e.2 T / D * V e.1).sum =
      ∑ j : Fin n, cev (l.getD j []) T / D * V j := by
  have key : ∀ L : List (ℕ × List ℤ), ((L.filter fun e => !e.2.isEmpty).map
      fun e => cev e.2 T / D * V e.1).sum = (L.map fun e => cev e.2 T / D * V e.1).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons e L ih =>
      rcases e with ⟨j, _ | ⟨c, l⟩⟩
      · simpa [cev] using ih
      · simpa using ih
  rw [rowEnt, key, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Finset.sum_range]
  rfl

theorem rhs_rowA (i : ℕ) (V : ℕ → ℂ) (T : ℂ) : (S.rowA i).rhs V T =
    ∑ j : Fin S.n, cev ((S.am.getD i []).getD j []) T / pev (S.rowA i).den T * V j :=
  sum_rowEnt _ _ _ _ _

theorem cev_replicate_ne {F : List (List (List ℤ))} {T : ℂ} : ∀ {e : List ℕ},
    pev (facRow F e) T ≠ 0 ↔
      ∀ l < e.length, 0 < e.getD l 0 → l < F.length → cev ((F.getD l []).headD []) T ≠ 0 := by
  induction F with
  | nil => intro e; simp [facRow, pev]
  | cons f F ih =>
    intro e
    rcases e with _ | ⟨k, e⟩
    · simp [facRow, pev]
    · rw [facRow, pev_append, pev_replicate, mul_ne_zero_iff, ih]
      constructor
      · rintro ⟨h1, h2⟩ l hl h0 hF
        rcases l with _ | l
        · simp only [List.getD_cons_zero] at h0 ⊢
          exact fun h => h1 (by rw [h, zero_pow h0.ne'])
        · simpa using h2 l (by simpa using hl) (by simpa using h0) (by simpa using hF)
      · intro h
        refine ⟨?_, fun l hl h0 hF => ?_⟩
        · rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · exact pow_ne_zero _ (by simpa using h 0 (by simp) (by simpa using hk) (by simp))
        · simpa using h (l + 1) (by simpa using hl) (by simpa using h0) (by simpa using hF)

variable {S} {p r k : ℕ} {e : List ℕ} {B q eN : ℕ} {tab rows inv : List (List ℕ)}

namespace RowChecks

theorem valC_den (T : ℂ) : valC r T (S.denP r k e) = k * pev (facRow S.F e) T := by
  rw [denP, map_mul, valC_facP, valC_C]
  push_cast; rfl

/-- The common denominator is not zero where those of the rows are not zero. -/
theorem den_ne_zero (H : S.RowChecks p r k e B q eN tab rows inv) (hc : S.coverTest e = true)
    (hF : e.length ≤ S.F.length) {T : ℂ} (h : ∀ i < S.n, pev (S.rowA i).den T ≠ 0) :
    valC r T (S.denP r k e) ≠ 0 := by
  rw [valC_den]
  refine mul_ne_zero ?_ (cev_replicate_ne.2 fun l hl h0 _ => ?_)
  · have h1 := H.den_ne r (by exact_mod_cast H.pos) H.regular
    rw [SysData.den] at h1
    exact_mod_cast left_ne_zero_of_mul h1
  · rw [coverTest, List.all_eq_true] at hc
    have h1 := hc l (List.mem_range.2 hl)
    rw [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h1
    obtain ⟨i, hi, hi0⟩ := h1.resolve_left h0.ne'
    have hi' := List.mem_range.1 hi
    have h2 := h i hi'
    rw [pev_rowA, mul_ne_zero_iff] at h2
    have h3 : 0 < (S.ae.getD i []).getD l 0 := by simpa using hi0
    refine cev_replicate_ne.1 h2.2 l ?_ h3 (hl.trans_le hF)
    by_contra h4
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at h3
    exact lt_irrefl _ h3

theorem quotC (H : S.RowChecks p r k e B q eN tab rows inv) {T : ℂ}
    (h : valC r T (S.denP r k e) ≠ 0) (i j : Fin S.n) :
    valC r T (S.matP r k e i j) / valC r T (S.denP r k e) =
      cev ((S.am.getD i []).getD j []) T / pev (S.rowA i).den T := by
  obtain ⟨h1, h2⟩ := H.common i i.2
  have h3 := pev_sub T S.F e _ h2
  have h5 : (S.ak.getD i 0 : ℂ) * ((k / S.ak.getD i 0 : ℕ) : ℂ) = k := by exact_mod_cast h1
  have e1 : valC r T (S.matP r k e i j) = ((k / S.ak.getD i 0 : ℕ) : ℂ) *
      pev (facRow S.F (subE e (S.ae.getD i []))) T * cev ((S.am.getD i []).getD j []) T := by
    rw [matP, map_mul, map_mul, valC_facP, valC_toP, valC_C]
    push_cast; rfl
  have e2 := S.pev_rowA i T
  rw [valC_den, ← h3, ← h5] at h
  rw [valC_den, e1, e2, ← h3, ← h5]
  have h6 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h7 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h8 := left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have h9 := right_ne_zero_of_mul (right_ne_zero_of_mul h)
  field_simp

/-- **The solution and the integral on a path.** -/
theorem exists_path (H : S.RowChecks p r k e B q eN tab rows inv) (hc : S.coverTest e = true)
    (hF : e.length ≤ S.F.length) {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ}
    (hd : ∀ T, 0 < T → T ∉ S.sing → HasDerivAt F (fun i => ∑ j, S.reduction.A T i j * F T j) T)
    (h0 : ∀ T, 0 < T → T ∉ S.sing → F T S.i₀ = g T)
    (hg : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | 0 < z.re} ∧ ∀ T : ℝ, 0 < T → G T = g T)
    (hs : ∀ T ∈ S.sing, 0 < T → S.den k e 4 T = 0) {a : ℝ} (ha : 0 < a) (ha4 : a < 4)
    (has : a ∉ S.sing) :
    ∃ W : ℕ → ℂ → ℂ, (∀ T : ℝ, 0 < T → T ∉ S.sing → ∀ i : Fin S.n, W i T = F T i) ∧
      W S.n a = 0 ∧
      (∀ v : ℝ, 0 < v → v < 1 → ∫ u in (0 : ℝ)..v, rho u * g (4 / (1 - u ^ 2)) =
        v * (W S.n ((4 / (1 - v ^ 2) : ℝ) : ℂ)).re) ∧
      ∀ T : ℂ, 0 < T.re → 0 ≤ T.im →
        (∀ i < S.n + 1, pev (S.pathRows.getD i ⟨[], []⟩).den T ≠ 0) → ∀ i < S.n + 1,
          HasDerivAt (W i) ((S.pathRows.getD i ⟨[], []⟩).rhs (fun j => W j T) T) T := by
  obtain ⟨G, hG, hg⟩ := hg
  have hns {T : ℝ} (hT : 0 < T) (h : valAt r T (S.denP r k e) ≠ 0) : T ∉ S.sing := fun h' => by
    rw [valAt_den] at h; exact h (hs T h' hT)
  have hdet : (rowMat (S.denP r k e) (S.matP r k e) S.i₀).det ≠ 0 := fun h =>
    H.toRows.det_valAt r (by rw [h, map_zero])
  have hne {T : ℝ} (hT : 0 < T) (h : T ∉ S.sing) : valAt r T (S.denP r k e) ≠ 0 := by
    rw [valAt_den]; exact H.den_ne T hT h
  obtain ⟨W, h1, h2, h3, h4⟩ := QED.Quadrature.exists_path hG hg hdet (fun T hT hE => by
      refine (hd T hT (hns hT hE)).congr_deriv ?_
      funext i
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← H.quotient hT (hns hT hE) i j, mul_div_cancel_left₀ _ hE])
    (fun T hT hE => h0 T hT (hns hT hE)) ha ha4 (hne ha has)
  refine ⟨W, fun T hT h i => h1 T hT (hne hT h) i, h2, h3, fun T hT hT0 hden i hi => ?_⟩
  have hE : valC r T (S.denP r k e) ≠ 0 := H.den_ne_zero hc hF fun i hi => by
    have := hden i (by omega); rwa [S.pathRows_lt hi] at this
  obtain ⟨h5, h6⟩ := h4 T hT hT0 hE
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · rw [S.pathRows_lt hi, rhs_rowA]
    refine (h5 ⟨i, hi⟩).congr_deriv (Finset.sum_congr rfl fun j _ => ?_)
    rw [H.quotC hE]
  · have h7 := hden S.n hi
    rw [S.pathRows_last] at h7 ⊢
    have e1 : pev S.rowK.den T = 3 * (T * (T * (T - 4))) := by
      simp only [pev, rowK, cev, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.foldr_cons, List.foldr_nil]
      push_cast; ring
    rw [e1] at h7
    have hT1 : T ≠ 0 := fun h => h7 (by rw [h]; ring)
    have hT4 : T - 4 ≠ 0 := fun h => h7 (by rw [h]; ring)
    refine (h6 (sub_ne_zero.1 hT4)).congr_deriv ?_
    rw [RowD.rhs, e1]
    simp [rowK, cev]
    field_simp
    ring

end RowChecks

end SysData

end QED.FourLoop.SetThree.Num
end
