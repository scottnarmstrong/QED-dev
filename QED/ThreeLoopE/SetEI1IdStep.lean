/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1IdChain

/-!
# From families of moving words to the chain of checks

* `idStep_family`: a family of moving words with a correct table gives a step `IdStep`;
* `idU_step`: the step in `u`, for words that satisfy the fibration identity;
* `idLowS_eval`: the constants depend on the letters that occur only;
* `idComb`, `idComb_value`: a sum of rows with coefficients in a basis, sorted by the basis;
* `idTab_value`: the same for the rows of the table.
-/

@[expose] public section

open Set QED.Polylog QED.Polylog.MwordPacked QED.Polylog.MwordSum

namespace QED.ThreeLoopE

variable {T : MwordTable} {G : Gaps} {W W' At : Table} {Λ : ℕ → ℝ}

/-- Values of the moving words with the letters `c`. -/
noncomputable def idVal (W : Table) (c : ℕ → ℝ) (id : ℕ) : ℝ :=
  mwordInf ((dec 5 (W.code id)).map c)

theorem idVal_zero (W : Table) (c : ℕ → ℝ) : idVal W c 0 = 1 := by
  rw [idVal, Table.code, Table.get_zero]; simp [dec]

theorem atomV_eq_idVal : atomV Λ At = idVal At Λ := rfl

/-- **A family of moving words gives a step.** The names of the words are taken from `W'`. -/
theorem idStep_family {B y : ℝ} {c c' K : ℕ → ℝ → ℝ} (h : MwordFamily T B 0 c c' K Λ)
    (hT : T.ok = true) (hG : Gaps.ok T G = true)
    (hW : W.Rows fun w d m => rowOk T G W At w d m = true) (hL : Table.lettersOk T W = true)
    (hy : y ∈ Ioo 0 B) : IdStep W (idAgree W W') (idVal W' (c · y)) (idVal At Λ)
      fun v => mwordK K 0 (v.map Nat.pred) y := by
  intro E m F ha hE
  rw [← idAgree_eval (idVal_zero W _) (idVal_zero W' _) (fun i hi => by rw [idVal, idVal, hi]) _ ha]
  exact h.packed_eq hT (Gaps.good_of_ok hG) hW (Table.wordOk hL) hE hy

/-- The same if the names are those of the table. -/
theorem idStep_family' {B y : ℝ} {c c' K : ℕ → ℝ → ℝ} (h : MwordFamily T B 0 c c' K Λ)
    (hT : T.ok = true) (hG : Gaps.ok T G = true)
    (hW : W.Rows fun w d m => rowOk T G W At w d m = true) (hL : Table.lettersOk T W = true)
    (hy : y ∈ Ioo 0 B) : IdStep W (fun _ => true) (idVal W (c · y)) (idVal At Λ)
      fun v => mwordK K 0 (v.map Nat.pred) y :=
  fun _ _ _ _ hE => h.packed_eq hT (Gaps.good_of_ok hG) hW (Table.wordOk hL) hE hy

/-- **The step in `u`.** -/
theorem idU_step (hT : T.ok = true) (hG : Gaps.ok T G = true)
    (hW : W.Rows fun w d m => rowOk T G W At w d m = true) (hL : Table.lettersOk T W = true)
    {Y : List ℕ → ℝ} (hY : Mult Y) {H : List ℕ → ℝ}
    (hH : ∀ w, WordOk T w → H w = (T.fib w.length w).value 0 Λ Y) {fuel : ℕ} {E m : Sum}
    {F : Target} (hE : check W fuel E m F = true) :
    E.eval (keyVal (fun v => Y (v.map Nat.pred)) fun id => H (dec 5 (W.code id))) =
      ((idList m F).map fun x =>
        x.2.eval (digitProd (idVal At Λ)) * Y (x.1.map Nat.pred)).sum := by
  rw [value_of_fib hY hH (Table.wordOk hL)
    (check_eval (Table.ok_of_rows hT (Gaps.good_of_ok hG) hW) fuel hE), idList, List.map_cons,
    List.sum_cons, idFlat_value (idVal At Λ) (fun v => Y (v.map Nat.pred)) [] F]
  simp only [List.map_nil, hY.one, mul_one, List.nil_append]
  rfl

/-! ### Change of the letters of the constants -/

/-- The words of a product have letters below `n` only. -/
noncomputable def idLowP (At : Table) (n : ℕ) : ℕ → ℕ → Bool
  | 0, p => Nat.beq p 0
  | f + 1, p => cond (Nat.beq p 0) true
      (cond ((dec 5 (At.code (p % 4096))).all fun i => Nat.blt i n)
        (idLowP At n f (p / 4096)) false)

/-- All words of a sum of products have letters below `n` only. -/
noncomputable def idLowS (At : Table) (n : ℕ) : Sum → Bool
  | .nil => true
  | .cons k _ _ S => cond (idLowP At n 5 k) (idLowS At n S) false

theorem idLowS_eval {n : ℕ} {c c' : ℕ → ℝ} (h : ∀ i < n, c i = c' i) {S : Sum}
    (hS : idLowS At n S = true) :
    S.eval (digitProd (idVal At c)) = S.eval (digitProd (idVal At c')) := by
  have h1 (f p : ℕ) (hp : idLowP At n f p = true) :
      digitProd (idVal At c) p = digitProd (idVal At c') p := by
    induction f generalizing p with
    | zero => obtain rfl := Nat.eq_of_beq_eq_true hp; simp
    | succ f ih =>
      rw [idLowP] at hp
      cases h2 : Nat.beq p 0 with
      | true => obtain rfl := Nat.eq_of_beq_eq_true h2; simp
      | false =>
        rw [h2, Bool.cond_false, Bool.cond_false_right, Bool.and_eq_true, List.all_eq_true] at hp
        rw [digitProd_step (idVal_zero At c) p, digitProd_step (idVal_zero At c') p, ih _ hp.2,
          idVal, idVal, List.map_congr_left fun i hi => h i (Nat.le_of_ble_eq_true (hp.1 i hi))]
  induction S with
  | nil => rfl
  | cons k a b S ih =>
    rw [idLowS, Bool.cond_false_right, Bool.and_eq_true] at hS
    rw [Sum.eval, Sum.eval, ih hS.2, h1 _ _ hS.1]

/-! ### Rows with coefficients in a basis -/

/-- A sum times an integer. -/
def idScale (z : ℤ) : Sum → Sum
  | .nil => .nil
  | .cons k a b S =>
    .cons k (a * z.toNat + b * (-z).toNat) (a * (-z).toNat + b * z.toNat) (idScale z S)

theorem idScale_eval (φ : ℕ → ℝ) (z : ℤ) (S : Sum) : (idScale z S).eval φ = z * S.eval φ := by
  have e : ((z.toNat : ℕ) : ℝ) - ((-z).toNat : ℕ) = z := by
    have h1 : ((z.toNat : ℕ) : ℤ) - ((-z).toNat : ℕ) = z := by omega
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h1
  induction S with
  | nil => simp [idScale, Sum.eval]
  | cons k a b S ih =>
    rw [idScale, Sum.eval, Sum.eval, ih, ← e]
    push_cast; ring

/-- Coordinate `i` of a coefficient. -/
def idCo (l : List (ℤ × ℕ)) (i : ℕ) : ℤ :=
  l.foldr (fun e z => bif Nat.beq e.2 i then e.1 + z else z) 0

/-- The part of the rows with basis element `i`. -/
def idComb (ex : ℕ → List (ℤ × ℕ)) (i : ℕ) : List (ℕ × Sum) → Sum
  | [] => .nil
  | r :: l => bif decide (idCo (ex r.1) i = 0) then idComb ex i l else
      idApp (idScale (idCo (ex r.1) i) r.2) (idComb ex i l)

theorem idCo_sum {N : ℕ} (P : ℕ → ℝ) (l : List (ℤ × ℕ)) (h : ∀ e ∈ l, e.2 < N) :
    ∑ i ∈ Finset.range N, (idCo l i : ℝ) * P i = (l.map fun e => (e.1 : ℝ) * P e.2).sum := by
  induction l with
  | nil => simp [idCo]
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, ← ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    have h1 (i : ℕ) : (idCo (e :: l) i : ℝ) * P i =
        (if e.2 = i then (e.1 : ℝ) * P e.2 else 0) + idCo l i * P i := by
      have h2 : idCo (e :: l) i = bif Nat.beq e.2 i then e.1 + idCo l i else idCo l i := rfl
      by_cases h3 : e.2 = i
      · rw [h2, h3, Nat.beq_refl]; simp [add_mul]
      · rw [h2, Bool.eq_false_iff.2 fun h4 => h3 (Nat.eq_of_beq_eq_true h4)]; simp [h3]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range,
      h e List.mem_cons_self, ite_true]

theorem idComb_eval (ex : ℕ → List (ℤ × ℕ)) (i : ℕ) (φ : ℕ → ℝ) (l : List (ℕ × Sum)) :
    (idComb ex i l).eval φ = (l.map fun r => (idCo (ex r.1) i : ℝ) * r.2.eval φ).sum := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [idComb, List.map_cons, List.sum_cons, ← ih]
    by_cases h : idCo (ex r.1) i = 0
    · simp [h]
    · simp [h, idApp_eval, idScale_eval]

theorem idSum_comm (N : ℕ) (P : ℕ → ℝ) {α : Type} (l : List α) (f : ℕ → α → ℝ) :
    ∑ i ∈ Finset.range N, P i * (l.map (f i)).sum =
      (l.map fun r => ∑ i ∈ Finset.range N, P i * f i r).sum := by
  induction l with
  | nil => simp
  | cons r l ih => simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]

/-- **A sum of rows, sorted by the basis.** -/
theorem idComb_value {N : ℕ} {ex : ℕ → List (ℤ × ℕ)} {E : ℕ → Sum} {l : List (ℕ × Sum)}
    (h : ∀ i < N, idZero (idApp (E i) (idNeg (idComb ex i l))) = true)
    (hN : ∀ r ∈ l, ∀ e ∈ ex r.1, e.2 < N) (P φ : ℕ → ℝ) :
    (l.map fun r => ((ex r.1).map fun e => (e.1 : ℝ) * P e.2).sum * r.2.eval φ).sum =
      ∑ i ∈ Finset.range N, P i * (E i).eval φ := by
  have h1 (i : ℕ) (hi : i ∈ Finset.range N) : P i * (E i).eval φ =
      P i * (l.map fun r => (idCo (ex r.1) i : ℝ) * r.2.eval φ).sum := by
    have h2 := idZero_eval φ (h i (Finset.mem_range.1 hi))
    rw [idApp_eval, idNeg_eval, idComb_eval] at h2
    rw [add_neg_eq_zero.1 h2]
  rw [Finset.sum_congr rfl h1, idSum_comm]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  rw [← idCo_sum P _ (hN r hr), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem idRen_value {a b c : List ℕ} {U S G : List ℕ → ℝ} (z : ℤ) (l : List I1B1Term) :
    ((l.map fun t => ((z * t.1, t.2.1, t.2.2.1.map (a.getD · 0), t.2.2.2.1.map (b.getD · 0),
      t.2.2.2.2.map (c.getD · 0)) : I1B1Term)).map (idTerm U S G)).sum =
      z * (l.map (idTerm (fun w => U (w.map (a.getD · 0))) (fun w => S (w.map (b.getD · 0)))
        fun w => G (w.map (c.getD · 0)))).sum := by
  rw [List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply, idTerm]
  push_cast; ring

/-- The rows of the table for the basis element `i` as a sum over the rows. -/
theorem idTab_value {N : ℕ} {row : ℕ → List I1B1Term} {ex : ℕ → List (ℤ × ℕ)} {a b c : List ℕ}
    (hN : ∀ n < 21, ∀ e ∈ ex (n + 1), e.2 < N) (P : ℕ → ℝ) (U S G : List ℕ → ℝ) :
    ∑ i ∈ Finset.range N, P i * ((idTab row ex a b c i).map (idTerm U S G)).sum =
      ((List.range 21).map fun n => ((ex (n + 1)).map fun e => (e.1 : ℝ) * P e.2).sum *
        ((row (n + 1)).map (idTerm (fun w => U (w.map (a.getD · 0)))
          (fun w => S (w.map (b.getD · 0))) fun w => G (w.map (c.getD · 0)))).sum).sum := by
  set X : ℕ → ℝ := fun n => ((row (n + 1)).map (idTerm (fun w => U (w.map (a.getD · 0)))
    (fun w => S (w.map (b.getD · 0))) fun w => G (w.map (c.getD · 0)))).sum with hX
  have h1 (i : ℕ) : ((idTab row ex a b c i).map (idTerm U S G)).sum =
      ((List.range 21).map fun n => (idCo (ex (n + 1)) i : ℝ) * X n).sum := by
    rw [idTab]
    induction List.range 21 with
    | nil => rfl
    | cons n l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
      congr 1
      induction ex (n + 1) with
      | nil => simp [idCo]
      | cons e m ih' =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ih']
        have h2 : idCo (e :: m) i = bif Nat.beq e.2 i then e.1 + idCo m i else idCo m i := rfl
        rw [h2]
        cases Nat.beq e.2 i with
        | false => simp
        | true =>
          have h3 : (((row (n + 1)).map fun t => (e.1 * t.1, t.2.1, t.2.2.1.map (a.getD · 0),
              t.2.2.2.1.map (b.getD · 0), t.2.2.2.2.map (c.getD · 0))).map (idTerm U S G)).sum =
              (e.1 : ℝ) * X n :=
            idRen_value e.1 (row (n + 1))
          rw [Bool.cond_true, Bool.cond_true, h3]
          push_cast; ring
  simp only [h1]
  rw [idSum_comm]
  refine congrArg List.sum (List.map_congr_left fun n hn => ?_)
  rw [← idCo_sum P _ (hN n (List.mem_range.1 hn)), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end QED.ThreeLoopE

end
