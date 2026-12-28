/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.TableLabel
public import QED.FourLoop.SetFour.TraceReadBound
public import QED.FourLoop.SetFour.TraceSum
public import QED.FourLoop.SetFour.TraceSumDegree

/-!
# The lists of the traces with inner photon

The list of steps computes a polynomial `T` that leaves out some factors of the lines; `hT` below
is this relation to the sum of the traces.

* `topT`: the largest powers of the lines without these factors;
* `real_traceSum`: the sum of the traces at a real dimension;
* `real_readPoly`: the polynomial of a list, with the factors, is `listPoly` for the powers `top`;
* `Layout`: the numbers in the reading of a list;
* `eq_readPoly`: **a comparison of packed values proves that `T` is the polynomial of the list**;
* `isTwo_of_runs`: **two runs prove `IsTwo` for every real dimension**.
-/

@[expose] public section

open Finset MvPolynomial
open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.LoopB.Link QED.FourLoop.LoopB.Table
open QED.DimReg.FormalTrace
open QED.FourLoop.TraceKernel (Read Tabs)

namespace QED.FourLoop.TraceModel

/-! ### The values at a real dimension -/

/-- The largest powers of the lines without the factors that the list of steps leaves out: two of
the first line and one of each other line of the closed loop. -/
def topT (E : Fin 3) (h : Fin 14) : ℕ :=
  if h.val < 6 then 1 else if h = lineVar E 0 then 4 else if h.val < 11 then 2 else 0

/-- The product of the factors that the list of steps leaves out. -/
noncomputable def leftOut (E : Fin 3) : MvPolynomial (Fin 14) ℝ :=
  X (lineVar E 0) * ∏ i, X (lineVar E i)

theorem realHom_some (d : ℝ) (h : Fin 14) :
    realHom d (X (some h)) = if h.val < 11 then C (1 / 2) * X h else X h := eval₂Hom_X' _ _ _

theorem realHom_none (d : ℝ) : realHom d (X none) = C d := eval₂Hom_X' _ _ _

private theorem two_half (p : MvPolynomial (Fin 14) ℝ) : 2 * (C (1 / 2) * p) = p := by
  rw [← mul_assoc, ← map_ofNat C 2, ← C_mul]
  norm_num

theorem lineVar_lt : ∀ E i, (lineVar E i).val < 11 := by decide

theorem realHom_line (d : ℝ) (E : Fin 3) (i : Fin 5) :
    realHom d (2 * X (some (lineVar E i))) = X (lineVar E i) := by
  rw [map_mul, map_ofNat, realHom_some, ite_eq_left (lineVar_lt E i), two_half]

/-- **The sum of the traces at a real dimension.** -/
theorem real_traceSum (d : ℝ) (E : Fin 3) (S : Finset (Fin 27)) {Q : Finset Place}
    (hQ : Q ⊆ places) : realHom d (2 ^ 11 * traceSum E S Q) =
      ∑ w ∈ S, ∑ p ∈ Q, (p.sign : MvPolynomial (Fin 14) ℝ) *
        power E (fun i => X (Fin.ofNat 14 (lineNo E (Fin.ofNat 5 (i - 1))))) (bareWord E w p) *
          numer E w (.C d) (.C 1) (gramOf E 1 X) (bareWord E w p) := by
  have hG (a b : Fin 5) : realHom d (gramZ E a b) = gramOf E 1 X a b := by
    rw [map_gramZ]
    congr 1
    funext h
    rw [realHom_some]
    split_ifs
    exacts [two_half _, rfl]
  have hP (w : Fin 27) (p : Place) : realHom d (power E (fun k => 2 * lineX E k) (bareWord E w p)) =
      power E (fun i => X (Fin.ofNat 14 (lineNo E (Fin.ofNat 5 (i - 1))))) (bareWord E w p) := by
    rw [power, power, map_prod]
    refine prod_congr rfl fun i _ => ?_
    have h1 : Fin.ofNat 5 (i.val + 1 + 4) = i := by revert i; decide
    have h2 := (by decide : ∀ (E : Fin 3) (i : Fin 5),
      Fin.ofNat 14 (lineNo E (Fin.ofNat 5 (i.val + 1 - 1))) = lineVar E i) E i
    rw [map_pow, lineX, h1, h2, realHom_line]
  rw [traceSum, mul_sum, map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_left_comm, mul_sum, mul_sum, map_sum]
  refine sum_congr rfl fun p hp => ?_
  have h3 : wordCoef E w (gramZ E) * (2 ^ 11 * ((p.sign : PolyZ) * power E (lineX E)
      (bareWord E w p) * wordTrace (X none) (dotMom (gramZ E)) 1 (bareWord E w p))) =
      (p.sign : PolyZ) * power E (fun k => 2 * lineX E k) (bareWord E w p) *
        numer E w (X none) 1 (gramZ E) (bareWord E w p) := by
    rw [power_two_mul E w (hQ hp), numer]
    change _ = _ * (_ * wordTrace (X none) (dotMom (gramZ E)) 1 (bareWord E w p))
    ring
  rw [h3, map_mul, map_mul, map_intCast, hP, map_numer, realHom_none, map_one, C_1]
  simp only [hG]

theorem sum_topT : ∀ E, ∑ h : Fin 14, (if h.val < 11 then topT E h + 6 else 0) = 84 := by decide

/-- **The polynomial of a list at a real dimension**, with the factors that were left out. -/
theorem real_readPoly (d : ℝ) (E : Fin 3) {L : ℕ →₀ Polynomial ℤ}
    (hL : ∀ κ ∈ L.support, (∀ h : Fin 14, dgt κ h ≤ topT E h + 6) ∧ lineSum κ ≤ 84) :
    realHom d (readPoly (fun h : Fin 14 => h.val) 84 (fun h => topT E h + 6) L) * leftOut E =
      listPoly d (top E) L := by
  have h1 := realHom_readPoly d 84 (topT E) hL
  rw [sum_topT] at h1
  have h2 : (C (2 ^ 84 : ℝ) : MvPolynomial (Fin 14) ℝ) ≠ 0 :=
    (map_ne_zero_iff _ (C_injective _ _)).2 (by positivity)
  rw [mul_left_cancel₀ h2 h1, listPoly, listPoly, Finsupp.sum, Finsupp.sum, sum_mul]
  refine sum_congr rfl fun κ hκ => ?_
  rw [mul_assoc]
  refine congrArg _ ?_
  have h3 : leftOut E = ∏ h : Fin 14, X h ^ (top E h - topT E h) := by
    have h7 : ∀ (E : Fin 3) (h : Fin 14), top E h - topT E h =
        (if h = lineVar E 0 then 1 else 0) + ∑ i, if h = lineVar E i then 1 else 0 := by decide
    simp only [h7, pow_add, prod_mul_distrib, ← prod_pow_eq_pow_sum, leftOut]
    rw [prod_comm]
    simp only [pow_ite, pow_one, pow_zero, prod_ite_eq', mem_univ, ite_true]
  rw [h3, mono, mono, ← prod_mul_distrib]
  refine prod_congr rfl fun h _ => ?_
  rw [← pow_add]
  have h4 := (hL κ hκ).1 h
  have h5 : ∀ E h, topT E h ≤ top E h := by decide
  have h6 := h5 E h
  congr 1
  omega

/-! ### The comparison -/

/-- The first and the second variable that are packed into the numbers. -/
def packVar (E : Fin 3) : Fin 14 × Fin 14 := ![(6, 9), (6, 7), (6, 9)] E

/-- The largest exponents of these variables. -/
def packTop (E : Fin 3) : ℕ × ℕ := ![(8, 5), (5, 8), (5, 8)] E

/-- **The numbers in the reading of a list**, for fields of `B` bits. -/
structure Layout (E : Fin 3) (B N : ℕ) (r : Read) (lo up : ℕ) : Prop where
  read : r = .mk
    (∑ t : Fin 14, if t.val = (packVar E).1.val ∨ t.val = (packVar E).2.val then 0
      else (topT E t + 6) * 16 ^ t.val)
    (∑ t : Fin 14, if t.val = (packVar E).1.val ∨ t.val = (packVar E).2.val then 0
      else 15 * 16 ^ t.val)
    (packVar E).1.val (topT E (packVar E).1 + 6) (B * 4)
    (packVar E).2.val (topT E (packVar E).2 + 6) (B * (4 * ((packTop E).1 + 1))) 84
  up_le : ∀ t : Fin 14, dgt up t ≤ topT E t + 6
  lo_one : topT E (packVar E).1 + 6 ≤ dgt lo (packVar E).1 + (packTop E).1
  lo_two : topT E (packVar E).2 + 6 ≤ dgt lo (packVar E).2 + (packTop E).2
  odd : Odd N
  lt : B * (4 * ((packTop E).1 + 1) * ((packTop E).2 + 1)) < N

/-- The conditions for a list: the labels, the powers of the dimension, and the size. -/
structure InBox (lo up b : ℕ) (l : List (ℕ × List ℤ)) : Prop where
  len : ∀ e ∈ l, e.2.length ≤ 4
  lab : ∀ e ∈ l, ∀ t : Fin 14, dgt lo t ≤ dgt e.1 t ∧ dgt e.1 t ≤ dgt up t
  sum_le : ∀ e ∈ l, lineSum e.1 ≤ 84
  size : ∀ j, (l.map fun e => |e.2.getD j 0| * 2 ^ (84 - lineSum e.1)).sum < (b : ℤ)

theorem sumLabels_eq (l : Tabs) : sumLabels l =
    (((tabs l).flatMap entries).map fun e => Finsupp.single e.1 (poly e.2)).sum := by
  rw [sumLabels]
  induction tabs l with
  | nil => rfl
  | cons t l ih => rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append,
      List.sum_append, labels]

/-- **The comparison of the packed values.** `T` is the polynomial that the list of steps computes;
the program computes `u` times its packed value, and it finds the value of the lists. -/
theorem eq_readPoly {E : Fin 3} {S : Finset (Fin 27)} {Q : Finset Place} (hQ : Q ⊆ places)
    {T : PolyZ} (hT : T * (2 * X (some (lineVar E 0))) * ∏ i, (2 * X (some (lineVar E i))) =
      2 ^ 11 * traceSum E S Q) {B N lo up b : ℕ} {r : Read} (hr : Layout E B N r lo up)
    {l : List (ℕ × List ℤ)} (hl : InBox lo up b l) (hb : 2 ^ 55 + b ≤ 2 ^ B)
    {u : ZMod (2 ^ N - 1)} (hu : IsUnit u)
    (h : AddMonoidAlgebra.single 0 u * packHom (2 ^ N - 1)
        (readKey (fun h : Fin 14 => h.val) (packVar E).1.val (packVar E).2.val)
        (readWidth (fun h : Fin 14 => h.val) B (packVar E).1.val (B * 4) (packVar E).2.val
          (B * (4 * ((packTop E).1 + 1)))) T =
      (l.map fun e => AddMonoidAlgebra.single (r.key e.1)
        (u * 2 ^ r.pos e.1 * (((poly e.2).eval ((2 ^ B : ℕ) : ℤ) : ℤ) : ZMod (2 ^ N - 1)))).sum) :
    T = readPoly (fun h : Fin 14 => h.val) 84 (fun h => topT E h + 6)
      (l.map fun e => Finsupp.single e.1 (poly e.2)).sum := by
  obtain ⟨h1, h2, h3⟩ := steps_bounds hQ hT
  have hne : ∀ E, (packVar E).1.val ≠ (packVar E).2.val := by decide
  have hread := packHom_readPoly (M := 2 ^ N - 1) (B := B) (A := 84) (w₁ := B * 4)
    (w₂ := B * (4 * ((packTop E).1 + 1))) (pl := fun h : Fin 14 => h.val)
    (C := fun h => topT E h + 6) Fin.val_injective (hne E) (t₁ := (packVar E).1)
    (t₂ := (packVar E).2) rfl rfl rfl rfl rfl rfl (l.map fun e => (e.1, poly e.2))
    (fun e he t => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact ((hl.lab e' he' t).2).trans (hr.up_le t))
  rw [← hr.read, List.map_map, List.map_map] at hread
  let K : Finset (Option (Fin 14)) := {none, some (packVar E).1, some (packVar E).2}ᶜ
  have hK (t : Fin 14) : some t ∈ K ↔
      ¬ (t.val = (packVar E).1.val ∨ t.val = (packVar E).2.val) := by
    simp [K, Fin.ext_iff]
  have hT1 : ∀ E t, topT E t + 6 < 16 := by decide
  have hT2 : ∀ E, degT E (packVar E).1 ≤
      (packTop E).1 + (if (packVar E).1 = lineVar E 0 then 1 else 0) ∧
        degT E (packVar E).2 ≤ (packTop E).2 +
          (if (packVar E).2 = lineVar E 0 then 1 else 0) := by
    decide
  have hT3 : ∀ E t, degT E t < 16 := by decide
  refine eq_of_fields
    (κ := readKey (fun h : Fin 14 => h.val) (packVar E).1.val (packVar E).2.val)
    (w := readWidth (fun h : Fin 14 => h.val) B (packVar E).1.val (B * 4) (packVar E).2.val
      (B * (4 * ((packTop E).1 + 1)))) (K := K) (pos := fun i => i.elim 0 Fin.val) (i₀ := none)
    (i₁ := some (packVar E).1) (i₂ := some (packVar E).2) (n₀ := 4) (n₁ := (packTop E).1 + 1)
    (n₂ := (packTop E).2 + 1) (B := B) (c := 2 ^ 55) (c' := b) ?_ (by simp) (by simp)
    (fun h => hne E (congrArg Fin.val (Option.some_injective _ h))) (compl_compl _) ?_ ?_ ?_
    ?_ ?_ ?_ ?_ h1 ?_ (by exact_mod_cast hb) hr.lt hr.odd ?_
  · rintro (_ | s) hs (_ | t) ht hst
    · rfl
    · simp [K] at hs
    · simp [K] at ht
    · exact congrArg some (Fin.ext hst)
  · rintro (_ | t)
    · simp [K, readKey]
    · by_cases ht : some t ∈ K
      · rw [ite_eq_left ht]
        exact ite_eq_right ((hK t).1 ht)
      · rw [ite_eq_right ht]
        exact ite_eq_left (not_not.1 fun h => ht ((hK t).2 h))
  · rintro (_ | t) ht
    · simp [K] at ht
    · have h4 := not_or.1 ((hK t).1 ht)
      exact (ite_eq_right h4.1).trans (ite_eq_right h4.2)
  · rfl
  · exact ite_eq_left rfl
  · exact (ite_eq_right (hne E).symm).trans (ite_eq_left rfl)
  · intro m hm
    have h4 := h2 m hm
    refine ⟨?_, Nat.lt_succ_of_le (h3 m hm), ?_, ?_⟩
    · rintro (_ | t) ht
      · simp [K] at ht
      · exact ((Nat.le_add_right _ _).trans (h4 t)).trans_lt (hT3 E t)
    · have := h4 (packVar E).1
      have := (hT2 E).1
      omega
    · have := h4 (packVar E).2
      have := (hT2 E).2
      omega
  · intro m hm
    obtain ⟨⟨e, he, h4⟩, h5⟩ := readPoly_exp hl.len hm
    refine ⟨?_, h5, ?_, ?_⟩
    · rintro (_ | t) ht
      · simp [K] at ht
      · rw [h4]
        exact (Nat.sub_le _ _).trans_lt (hT1 E t)
    · have := (hl.lab e he (packVar E).1).1
      have := hr.lo_one
      rw [h4]
      omega
    · have := (hl.lab e he (packVar E).2).1
      have := hr.lo_two
      rw [h4]
      omega
  · exact fun m => (abs_coeff_readPoly_le l m).trans (hl.size _).le
  · obtain ⟨v, hv⟩ := hu.exists_left_inv
    have h4 (x y : AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ)
        (hxy : AddMonoidAlgebra.single 0 u * x = AddMonoidAlgebra.single 0 u * y) : x = y := by
      have h5 := congrArg (AddMonoidAlgebra.single 0 v * ·) hxy
      simpa only [← mul_assoc, AddMonoidAlgebra.single_mul_single, hv, add_zero,
        ← AddMonoidAlgebra.one_def, one_mul] using h5
    refine h4 _ _ (h.trans ?_)
    refine Eq.trans ?_ (congrArg _ hread.symm)
    rw [← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun e _ => ?_)
    simp only [Function.comp_apply, AddMonoidAlgebra.single_mul_single, zero_add, mul_assoc]
    push_cast
    rfl

/-- The labels of a list in the box. -/
theorem InBox.support {E : Fin 3} {B N lo up b : ℕ} {r : Read} (hr : Layout E B N r lo up)
    {l : List (ℕ × List ℤ)} (hl : InBox lo up b l) :
    ∀ κ ∈ (l.map fun e => Finsupp.single e.1 (poly e.2)).sum.support,
      (∀ h : Fin 14, dgt κ h ≤ topT E h + 6) ∧ lineSum κ ≤ 84 := by
  classical
  have key : ∀ l : List (ℕ × List ℤ), ∀ κ ∈ (l.map fun e =>
      Finsupp.single e.1 (poly e.2)).sum.support, ∃ e ∈ l, e.1 = κ := by
    intro l
    induction l with
    | nil => intro κ hκ; simp at hκ
    | cons e l ih =>
      intro κ hκ
      rw [List.map_cons, List.sum_cons] at hκ
      rcases mem_union.1 (Finsupp.support_add hκ) with h | h
      · exact ⟨e, by simp, (mem_singleton.1 (Finsupp.support_single_subset h)).symm⟩
      · obtain ⟨e', he', h'⟩ := ih κ h
        exact ⟨e', List.mem_cons_of_mem _ he', h'⟩
  intro κ hκ
  obtain ⟨e, he, rfl⟩ := key l κ hκ
  exact ⟨fun h => (hl.lab e he h).2.trans (hr.up_le h), hl.sum_le e he⟩

/-- **The traces with inner photon are the lists of labels, for every real dimension.** The values
`true` and `false` stand for the inner photon around one outer photon and around none. -/
theorem isTwo_of_runs (d : ℝ) {E : Fin 3} {T : Bool → PolyZ} (hT : ∀ v,
      T v * (2 * X (some (lineVar E 0))) * ∏ i, (2 * X (some (lineVar E i))) =
        2 ^ 11 * traceSum E univ {p ∈ places | p.vert = v})
    {L : Bool → ℕ →₀ Polynomial ℤ} (hL : ∀ v, ∀ κ ∈ (L v).support,
      (∀ h : Fin 14, dgt κ h ≤ topT E h + 6) ∧ lineSum κ ≤ 84)
    (h : ∀ v, T v = readPoly (fun h : Fin 14 => h.val) 84 (fun h => topT E h + 6) (L v)) :
    IsTwo E d (L true + L false) := by
  have h1 (v : Bool) : realHom d (2 ^ 11 * traceSum E univ {p ∈ places | p.vert = v}) =
      listPoly d (top E) (L v) := by
    rw [← hT, map_mul, map_mul, map_prod, realHom_line, mul_assoc]
    simp only [realHom_line]
    rw [h, ← real_readPoly d E (hL v), leftOut]
  have h2 : listPoly d (top E) (L true + L false) =
      listPoly d (top E) (L true) + listPoly d (top E) (L false) := by
    classical
    exact Finsupp.sum_add_index' (by simp) fun κ P Q => by rw [map_add, C_add, add_mul]
  rw [IsTwo, h2, ← h1, ← h1, real_traceSum d E _ (filter_subset _ _),
    real_traceSum d E _ (filter_subset _ _), ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_filter_add_sum_filter_not places fun p => p.vert = true]
  simp only [Bool.not_eq_true]

end QED.FourLoop.TraceModel

end
