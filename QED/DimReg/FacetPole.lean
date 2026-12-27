/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetFamily

/-!
# Orders of poles from the facet relations and a table

A family of functions `K n j` of `d`, and perhaps of masses (an integral at the label `n` and the
dimension `d + 2 j`), satisfies the facet relations if for each row `u` the slack times `K n j` is
a combination of the functions `K (n + α) (j + 1)`, where only exponents `α` with positive raise
`rowNat N u α` occur and the coefficients are bounded near `d = 4`.

A *state* is the list of the slacks at `d = 4`, cut off at `1`. A table gives for a state a number
`p` and a row. `stepOk` compares an entry with the entries of its successors: a division by a slack
that vanishes at `d = 4` costs one power of `d - 4`. For the rows in `D` the relation has no slack
on the left, and the division is free; this is so for the total degree and a normalized `K`. If all
entries pass, then `K n j` is `O((d - 4) ^ (-p))` for each positive label `n` whose state has the
entry `p` (`isBigO_of_table`).
-/

@[expose] public section

open Filter Topology Asymptotics

namespace QED.DimReg.LineCont.FacetPole

variable {N : ℕ}

/-- The slack of the row `u` at the label `n` and the dimension `4 + 2 j`. -/
def slack4 (N : ℕ) (u : List ℤ) (n : Fin N → ℤ) (j : ℕ) : ℤ :=
  ∑ i : Fin N, u.getD i 0 * n i + u.getD N 0 * (2 + j)

/-- The label raised by an exponent. -/
def raise (n : Fin N → ℤ) (a : List ℕ) : Fin N → ℤ := fun i => n i + (a.getD i 0 : ℤ)

/-- The slacks at `d = 4`, cut off at `1`. -/
def state (U : List (List ℤ)) (n : Fin N → ℤ) (j : ℕ) : List ℤ :=
  U.map fun u => min 1 (slack4 N u n j)

/-- The state after a raise by the exponent `a`. -/
def next (N : ℕ) (U : List (List ℤ)) (a : List ℕ) (v : List ℤ) : List ℤ :=
  List.zipWith (fun u e => min 1 (e + rowNat N u a)) U v

/-- The number of powers of `d - 4` that a division by a slack costs; `b` marks a free row. -/
def cost (b : Bool) (e : ℤ) : ℕ := if b = false ∧ e = 0 then 1 else 0

/-- The check of one entry `(p, k)` of the table `P` at the state `v`. The slacks of the free rows
(`D u = true`) need not be positive at the end. -/
def stepOk (N : ℕ) (U : List (List ℤ)) (D : List ℤ → Bool) (A : List (List ℕ))
    (P : List ℤ → Option (ℕ × ℕ)) (v : List ℤ) (p k : ℕ) : Bool :=
  (List.zipWith (fun u e => D u || decide (1 ≤ e)) U v).all id ||
    match U[k]?, v[k]? with
    | some u, some e => decide (e ≤ 0) &&
        (D u || decide (e ≠ 0) || decide (u.getD N 0 ≠ 0)) && decide (cost (D u) e ≤ p) &&
        A.all fun a => decide (rowNat N u a = 0) || match P (next N U a v) with
          | some q => decide (q.1 + cost (D u) e ≤ p)
          | none => false
    | _, _ => false

theorem slack4_raise (u : List ℤ) (n : Fin N → ℤ) (j : ℕ) (a : List ℕ) :
    slack4 N u (raise n a) (j + 1) = slack4 N u n j + rowNat N u a := by
  simp only [slack4, raise, rowNat, mul_add, Finset.sum_add_distrib]
  push_cast
  ring

theorem next_state {U : List (List ℤ)} {a : List ℕ} (ha : ∀ u ∈ U, 0 ≤ rowNat N u a)
    (n : Fin N → ℤ) (j : ℕ) : next N U a (state U n j) = state U (raise n a) (j + 1) := by
  simp only [next, state, List.zipWith_map_right, List.zipWith_self]
  refine List.map_congr_left fun u hu => ?_
  have := ha u hu
  rw [slack4_raise]
  omega

/-- The sum of the amounts by which the slacks stay below `1`. -/
def defect (U : List (List ℤ)) (n : Fin N → ℤ) (j : ℕ) : ℕ :=
  (U.map fun u => (1 - slack4 N u n j).toNat).sum

theorem defect_lt {U : List (List ℤ)} {a : List ℕ} (ha : ∀ u ∈ U, 0 ≤ rowNat N u a)
    {n : Fin N → ℤ} {j : ℕ} {u : List ℤ} (hu : u ∈ U) (h0 : slack4 N u n j ≤ 0)
    (h1 : 1 ≤ rowNat N u a) : defect U (raise n a) (j + 1) < defect U n j := by
  refine List.sum_lt_sum _ _ (fun w hw => ?_) ⟨u, hu, ?_⟩
  · have := ha w hw
    rw [slack4_raise]
    omega
  · rw [slack4_raise]
    omega

theorem isBigO_mono {X : Type*} {L : Filter X} {y : X → ℂ}
    (hL : Tendsto y L (𝓝 4)) (hne : ∀ᶠ d in L, y d ≠ 4)
    {a b : ℕ} (hab : a ≤ b) :
    (fun d : X => ((y d - 4)⁻¹) ^ a) =O[L] fun d => ((y d - 4)⁻¹) ^ b := by
  have h0 : Tendsto (fun d : X => y d - 4) L (𝓝 0) := by
    simpa using hL.sub_const (4 : ℂ)
  have h1 : (fun d : X => (y d - 4) ^ (b - a)) =O[L] fun _ => (1 : ℂ) :=
    (h0.pow (b - a)).isBigO_one ℂ
  refine (h1.mul (isBigO_refl (fun d : X => ((y d - 4)⁻¹) ^ b) L)).congr' ?_ (by simp)
  filter_upwards [hne] with d hd
  have hd' : y d - 4 ≠ 0 := sub_ne_zero.2 hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left, pow_add, inv_pow, inv_pow]
  field_simp

theorem isBigO_list_sum {X β : Type*} {L : Filter X} {g : X → ℂ} {f : β → X → ℂ} (B : List β)
    (h : ∀ a ∈ B, f a =O[L] g) : (fun d => (B.map fun a => f a d).sum) =O[L] g := by
  induction B with
  | nil => simpa using isBigO_zero g L
  | cons a B ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- The slack `e + c (d - 4) / 2` can be divided out at the cost of one power if `e = 0`. -/
theorem isBigO_of_slack {X : Type*} {L : Filter X} {y : X → ℂ}
    (hL : Tendsto y L (𝓝 4)) (hne : ∀ᶠ d in L, y d ≠ 4)
    {f g : X → ℂ} {e c : ℤ} {p q : ℕ} (hc : e ≠ 0 ∨ c ≠ 0)
    (hp : q + (if e = 0 then 1 else 0) ≤ p)
    (h : ∀ᶠ d in L, ((e : ℂ) + c * ((y d - 4) / 2)) * f d = g d)
    (hg : g =O[L] fun d => ((y d - 4)⁻¹) ^ q) : f =O[L] fun d => ((y d - 4)⁻¹) ^ p := by
  have h0 : Tendsto (fun d : X => y d - 4) L (𝓝 0) := by
    simpa using hL.sub_const (4 : ℂ)
  by_cases he : e = 0
  · subst he
    have hc' : (c : ℂ) ≠ 0 := by
      have := hc.resolve_left (by simp)
      exact_mod_cast this
    simp only [ite_true] at hp
    refine IsBigO.trans ?_ (isBigO_mono hL hne hp)
    refine ((hg.const_mul_left (2 / (c : ℂ))).mul
      (isBigO_refl (fun d : X => (y d - 4)⁻¹) L)).congr' ?_ (by simp [pow_succ])
    filter_upwards [h, hne] with d hd hd4
    have hd' : y d - 4 ≠ 0 := sub_ne_zero.2 hd4
    rw [← hd]
    push_cast
    field_simp
    ring
  · simp only [he, ite_false, add_zero] at hp
    refine IsBigO.trans ?_ (isBigO_mono hL hne hp)
    have hs : Tendsto (fun d : X => (e : ℂ) + c * ((y d - 4) / 2)) L (𝓝 (e : ℂ)) := by
      simpa using ((h0.div_const 2).const_mul (c : ℂ)).const_add (e : ℂ)
    have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he
    refine (((hs.inv₀ he').isBigO_one ℂ).mul hg).congr' ?_ (by simp)
    filter_upwards [h, hs.eventually_ne he'] with d hd hd0
    rw [← hd, inv_mul_cancel_left₀ hd0]

/-- If the slacks of all rows that are not free are positive at `d = 4`, then `K n j` is bounded:
the relations of the free rows need no division. -/
theorem isBigO_of_free {X : Type*} {L : Filter X} {y : X → ℂ}
    {U : List (List ℤ)} {D : List ℤ → Bool} {A : List (List ℕ)}
    (hUA : ∀ u ∈ U, ∀ a ∈ A, 0 ≤ rowNat N u a)
    {K : (Fin N → ℤ) → ℕ → X → ℂ}
    (hbase : ∀ n j, (∀ i, 1 ≤ n i) → (∀ u ∈ U, 1 ≤ slack4 N u n j) →
      K n j =O[L] fun _ => (1 : ℂ))
    (hrel : ∀ u ∈ U, ∀ n j, (∀ i, 1 ≤ n i) → ∃ T : List (List ℕ × (X → ℂ)),
      (∀ t ∈ T, t.1 ∈ A ∧ t.2 =O[L] fun _ => (1 : ℂ)) ∧
      ∀ᶠ d in L, (if D u then 1 else
          (slack4 N u n j : ℂ) + (u.getD N 0 : ℤ) * ((y d - 4) / 2)) * K n j d =
        (T.map fun t => (rowNat N u t.1 : ℂ) * t.2 d * K (raise n t.1) (j + 1) d).sum)
    {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {j : ℕ}
    (h : ∀ u ∈ U, D u = true ∨ 1 ≤ slack4 N u n j) : K n j =O[L] fun _ => (1 : ℂ) := by
  induction hm : defect U n j using Nat.strong_induction_on generalizing n j with
  | _ m ih =>
  by_cases hall : ∀ u ∈ U, 1 ≤ slack4 N u n j
  · exact hbase n j hn hall
  push Not at hall
  obtain ⟨u, hu, hlt⟩ := hall
  have hD : D u = true := (h u hu).resolve_right (by omega)
  obtain ⟨T, hT, hr⟩ := hrel u hu n j hn
  simp only [hD, ite_true, one_mul] at hr
  suffices hsum : (fun d => (T.map fun t => (rowNat N u t.1 : ℂ) * t.2 d *
      K (raise n t.1) (j + 1) d).sum) =O[L] fun _ => (1 : ℂ) from
    hsum.congr' (hr.mono fun _ h => h.symm) EventuallyEq.rfl
  refine isBigO_list_sum T fun t ht => ?_
  obtain ⟨ha, hb⟩ := hT t ht
  by_cases hz : rowNat N u t.1 = 0
  · simp only [hz, Int.cast_zero, zero_mul]
    exact isBigO_zero _ L
  have h2 := hUA u hu _ ha
  have hK := ih _ (hm ▸ defect_lt (fun w hw => hUA w hw _ ha) hu (by omega) (by omega))
    (n := raise n t.1) (j := j + 1) (fun i => by
      have := hn i
      simp only [raise]
      omega) (fun w hw => (h w hw).imp id fun h3 => by
        have := hUA w hw _ ha
        rw [slack4_raise]
        omega) rfl
  have h3 := (hb.const_mul_left (rowNat N u t.1 : ℂ)).mul hK
  simpa only [one_mul] using h3

/-- **The bound for the poles from a table.** The functions may depend on further parameters: `y` is
the dimension as a function on the space `X` of all parameters. `hbase`: `K n j` is bounded near
`d = 4` if all slacks at `d = 4` are positive. `hrel`: the facet relations, with coefficients
`t.2`. `hP`: every entry of the table passes the check. -/
theorem isBigO_of_table {X : Type*} {L : Filter X} {y : X → ℂ}
    (hL : Tendsto y L (𝓝 4)) (hne : ∀ᶠ d in L, y d ≠ 4)
    {U : List (List ℤ)} {D : List ℤ → Bool} {A : List (List ℕ)}
    (hUA : ∀ u ∈ U, ∀ a ∈ A, 0 ≤ rowNat N u a)
    {K : (Fin N → ℤ) → ℕ → X → ℂ}
    (hbase : ∀ n j, (∀ i, 1 ≤ n i) → (∀ u ∈ U, 1 ≤ slack4 N u n j) →
      K n j =O[L] fun _ => (1 : ℂ))
    (hrel : ∀ u ∈ U, ∀ n j, (∀ i, 1 ≤ n i) → ∃ T : List (List ℕ × (X → ℂ)),
      (∀ t ∈ T, t.1 ∈ A ∧ t.2 =O[L] fun _ => (1 : ℂ)) ∧
      ∀ᶠ d in L, (if D u then 1 else
          (slack4 N u n j : ℂ) + (u.getD N 0 : ℤ) * ((y d - 4) / 2)) * K n j d =
        (T.map fun t => (rowNat N u t.1 : ℂ) * t.2 d * K (raise n t.1) (j + 1) d).sum)
    {P : List ℤ → Option (ℕ × ℕ)}
    (hP : ∀ v p k, P v = some (p, k) → stepOk N U D A P v p k = true)
    {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {j p k : ℕ} (h : P (state U n j) = some (p, k)) :
    K n j =O[L] fun d => ((y d - 4)⁻¹) ^ p := by
  induction hm : defect U n j using Nat.strong_induction_on generalizing n j p k with
  | _ m ih =>
  have hs := hP _ _ _ h
  rw [stepOk, Bool.or_eq_true] at hs
  rcases hs with hs | hs
  · have hb := isBigO_of_free (y := y) hUA hbase hrel hn (j := j) fun u hu => by
      rw [state, List.zipWith_map_right, List.zipWith_self] at hs
      have := List.all_eq_true.1 hs _ (List.mem_map_of_mem hu)
      simp only [id, Bool.or_eq_true, decide_eq_true_eq] at this
      refine this.imp_right fun h => ?_
      omega
    refine IsBigO.trans ?_ (isBigO_mono hL hne (Nat.zero_le p))
    simpa using hb
  · split at hs
    · rename_i u e hu he
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hu
      have hmem : U[k] ∈ U := List.getElem_mem hk
      have he' : min 1 (slack4 N U[k] n j) = e := by
        simpa [state, List.getElem?_map, hu] using he
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨h0, hc⟩, hp⟩, hA⟩ := hs
      have hslack : slack4 N U[k] n j = e := by omega
      obtain ⟨T, hT, hr⟩ := hrel _ hmem n j hn
      rw [hslack] at hr
      have hsum : (fun d => (T.map fun t => (rowNat N U[k] t.1 : ℂ) * t.2 d *
          K (raise n t.1) (j + 1) d).sum) =O[L]
          fun d => ((y d - 4)⁻¹) ^ (p - cost (D U[k]) e) := by
        refine isBigO_list_sum T fun t ht => ?_
        obtain ⟨ha, hb⟩ := hT t ht
        obtain ⟨a, b⟩ := t
        dsimp only at ha hb ⊢
        have hAa := List.all_eq_true.1 hA a ha
        rw [Bool.or_eq_true, decide_eq_true_eq] at hAa
        rcases hAa with h1 | h1
        · simpa [h1] using isBigO_zero _ L
        · split at h1
          · rename_i q hq
            rw [decide_eq_true_eq] at h1
            rw [next_state (fun w hw => hUA w hw a ha)] at hq
            have hn' : ∀ i, 1 ≤ raise n a i := fun i => by
              have := hn i
              simp only [raise]
              omega
            by_cases hz : rowNat N U[k] a = 0
            · simpa [hz] using isBigO_zero _ L
            · have h2 := hUA _ hmem a ha
              have hK := ih _ (hm ▸ defect_lt (fun w hw => hUA w hw a ha) hmem (by omega)
                (by omega)) hn' (p := q.1) (k := q.2) hq rfl
              have h3 := (hb.const_mul_left (rowNat N U[k] a : ℂ)).mul hK
              simp only [one_mul] at h3
              exact h3.trans (isBigO_mono hL hne (by omega))
          · simp at h1
      cases hD : D U[k] with
      | true =>
        simp only [hD, ite_true, one_mul] at hr
        simp only [hD, cost, Bool.true_eq_false, false_and, ite_false, tsub_zero] at hsum
        exact hsum.congr' (hr.mono fun _ h => h.symm) EventuallyEq.rfl
      | false =>
        simp only [hD, Bool.false_eq_true, ite_false, false_or] at hr hc
        simp only [hD, cost, true_and] at hsum hp
        refine isBigO_of_slack hL hne (e := e) (c := U[k].getD N 0) hc ?_ hr hsum
        omega
    · simp at hs

end QED.DimReg.LineCont.FacetPole
