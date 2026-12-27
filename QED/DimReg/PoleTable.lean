/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetPoleVal
public import QED.DimReg.PackSlack
public import Mathlib.Data.List.GetD

/-!
# The table for the orders of the poles, packed for the kernel

A state (the slacks, cut off at `1`) is the number with the digits `1 - v_k`, four bits each; the
row of the total degree is free and has the digit `0`. The
table is a search tree with the states as keys; an entry `p + 8 k` holds the order `p` and the
position `k` of the row. `stepP` is the check of one entry, with the raises of the exponents as
packed numbers `As`. `table_ok`: if all entries pass, the table passes `FacetPole.stepOk`.
-/

@[expose] public section

open QED.DimReg.LineCont.FacetPole

namespace QED.DimReg.LineCont.Pack

/-- Search trees with a number at each key. -/
inductive Tab : Type
  | leaf : Tab
  | node (l : Tab) (key val : ℕ) (r : Tab) : Tab

/-- The value at a key. -/
noncomputable def Tab.get (t : Tab) : ℕ → Option ℕ :=
  Tab.rec (fun _ => none) (fun _ c v _ gl gr x =>
    bif Nat.blt x c then gl x else bif Nat.blt c x then gr x else some v) t

/-- A check of all entries. -/
noncomputable def Tab.all (f : ℕ → ℕ → Bool) (t : Tab) : Bool :=
  Tab.rec true (fun _ c v _ al ar => f c v && (al && ar)) t

theorem Tab.of_get {f : ℕ → ℕ → Bool} {t : Tab} (h : t.all f = true) {x v : ℕ}
    (hx : t.get x = some v) : f x v = true := by
  induction t with
  | leaf => simp [Tab.get] at hx
  | node l c w r hl hr =>
    have h' : f c w = true ∧ l.all f = true ∧ r.all f = true := by
      simpa only [Tab.all, Bool.and_eq_true] using h
    have hx' : (bif Nat.blt x c then l.get x else bif Nat.blt c x then r.get x else some w) =
      some v := hx
    cases h1 : Nat.blt x c with
    | true => rw [h1, Bool.cond_true] at hx'; exact hl h'.2.1 hx'
    | false =>
      rw [h1, Bool.cond_false] at hx'
      cases h2 : Nat.blt c x with
      | true => rw [h2, Bool.cond_true] at hx'; exact hr h'.2.2 hx'
      | false =>
        rw [h2, Bool.cond_false, Option.some.injEq] at hx'
        have h3 : ¬ x < c := fun h => by
          rw [← Nat.blt_eq, h1] at h; exact Bool.false_ne_true h
        have h4 : ¬ c < x := fun h => by
          rw [← Nat.blt_eq, h2] at h; exact Bool.false_ne_true h
        obtain rfl : x = c := by omega
        exact hx' ▸ h'.1

/-- **The check of one entry**: `c` is the state, `v = p + 8 k` the entry, `nz` has the bits of the
rows whose slack depends on `d`. -/
noncomputable def stepP (H nz : ℕ) (As : List ℕ) (t : Tab) (c v : ℕ) : Bool :=
  c == 0 || (let p := v % 8
    let k := v / 8
    let s := 4 * k
    let d := (c >>> s) % 16
    let q := bif d == 1 then 1 else 0
    Nat.ble 1 d && (Nat.ble q p && ((!(d == 1) || (nz >>> k) % 2 == 1) &&
      As.all fun a => (a >>> s) % 16 == 0 ||
        ((t.get (satS H c a)).elim false fun w => Nat.ble (w % 8 + q) p))))

/-- The digit `x` of the row `u`; it is `0` for the row of the total degree. -/
def dig (N Lp : ℕ) (u : List ℤ) (x : ℤ) : ℕ := bif FacetFamily.isDeg N Lp u then 0 else x.toNat

/-- The packed state. -/
def encV (N Lp : ℕ) (U : List (List ℤ)) (v : List ℤ) : ℕ :=
  enc (List.zipWith (fun u e => dig N Lp u (1 - e)) U v)

/-- The packed raise of an exponent. -/
def encR (N Lp : ℕ) (U : List (List ℤ)) (a : List ℕ) : ℕ :=
  enc (U.map fun u => dig N Lp u (rowNat N u a))

/-- The conditions on the rows and exponents that do not concern the table. -/
def rowsOk (N Lp : ℕ) (U : List (List ℤ)) (A : List (List ℕ)) (nz : ℕ) (As : List ℕ) : Bool :=
  (A.all fun a => (U.all fun u => decide (0 ≤ rowNat N u a) && decide (rowNat N u a < 8)) &&
    As.contains (encR N Lp U a)) &&
  (List.range U.length).all fun k =>
    !((nz >>> k) % 2 == 1) || decide ((U.getD k []).getD N 0 ≠ 0)

/-- The table as a function on states. -/
noncomputable def tabP (N Lp : ℕ) (U : List (List ℤ)) (t : Tab) (v : List ℤ) : Option (ℕ × ℕ) :=
  if v.length = U.length ∧ ∀ d ∈ List.zipWith (fun u e => dig N Lp u (1 - e)) U v, d < 8 then
    (t.get (encV N Lp U v)).map fun w => (w % 8, w / 8) else none

theorem dig_next {N Lp : ℕ} {u : List ℤ} {e a : ℤ} (ha : 0 ≤ a) :
    dig N Lp u (1 - min 1 (e + a)) = dig N Lp u (1 - e) - dig N Lp u a := by
  unfold dig
  cases FacetFamily.isDeg N Lp u with
  | true => rfl
  | false => simp only [Bool.cond_false]; omega

theorem digs_next {N Lp : ℕ} {U : List (List ℤ)} {a : List ℕ} {v : List ℤ}
    (hl : v.length = U.length) (ha : ∀ u ∈ U, 0 ≤ rowNat N u a) :
    List.zipWith (fun u e => dig N Lp u (1 - e)) U (next N U a v) =
      List.zipWith (· - ·) (List.zipWith (fun u e => dig N Lp u (1 - e)) U v)
        (U.map fun u => dig N Lp u (rowNat N u a)) := by
  refine List.ext_getElem (by simp [next, hl]) fun i h1 h2 => ?_
  have hi : i < U.length := by simp [next, hl] at h1; omega
  simp only [next, List.getElem_map, List.getElem_zipWith]
  exact dig_next (ha _ (List.getElem_mem hi))

theorem encV_next {N Lp : ℕ} {U : List (List ℤ)} {a : List ℕ} {v : List ℤ}
    (hl : v.length = U.length)
    (hv : ∀ d ∈ List.zipWith (fun u e => dig N Lp u (1 - e)) U v, d < 8)
    (ha : ∀ u ∈ U, 0 ≤ rowNat N u a ∧ rowNat N u a < 8) :
    encV N Lp U (next N U a v) = satS (rep 8 U.length) (encV N Lp U v) (encR N Lp U a) := by
  have h := satS_enc _ (U.map fun u => dig N Lp u (rowNat N u a)) (by simp [hl]) hv
    (fun d hd => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hd
      have := ha u hu
      unfold dig
      cases FacetFamily.isDeg N Lp u <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega)
  rw [List.length_zipWith, hl, min_self] at h
  rw [encV, encV, encR, h, digs_next hl fun u hu => (ha u hu).1]

/-- **Soundness of the packed check.** -/
theorem table_ok {N Lp : ℕ} {U : List (List ℤ)} {A : List (List ℕ)} {nz : ℕ} {As : List ℕ}
    {t : Tab} (hr : rowsOk N Lp U A nz As = true)
    (ht : t.all (stepP (rep 8 U.length) nz As t) = true) (v : List ℤ) (p k : ℕ)
    (h : tabP N Lp U t v = some (p, k)) :
    stepOk N U (FacetFamily.isDeg N Lp) A (tabP N Lp U t) v p k = true := by
  rw [tabP] at h
  split_ifs at h with hv
  obtain ⟨hl, hv⟩ := hv
  obtain ⟨w, hw, hpk⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpk
  have hs := Tab.of_get ht hw
  simp only [rowsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hr
  obtain ⟨hA, hU⟩ := hr
  rw [stepOk, Bool.or_eq_true]
  rw [stepP, Bool.or_eq_true] at hs
  rcases hs with hs | hs
  · left
    have h0 := enc_eq_zero _ (beq_iff_eq.1 hs : encV N Lp U v = 0)
    refine List.all_eq_true.2 fun b hb => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have h1 := h0 _ (List.getElem_mem (by simpa using hi :
      i < (List.zipWith (fun u e => dig N Lp u (1 - e)) U v).length))
    simp only [List.getElem_zipWith, dig] at h1 ⊢
    cases hD : FacetFamily.isDeg N Lp (U[i]'(by simp at hi; omega)) with
    | true => rfl
    | false =>
      rw [hD, Bool.cond_false] at h1
      simp only [id, Bool.false_or, decide_eq_true_eq]
      omega
  right
  simp only [Bool.and_eq_true, Nat.ble_eq] at hs
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hdig : (encV N Lp U v >>> (4 * (w / 8))) % 16 =
      (List.zipWith (fun u e => dig N Lp u (1 - e)) U v).getD (w / 8) 0 :=
    enc_digit _ _ fun d hd => (hv d hd).trans (by norm_num)
  rw [hdig] at h1 h2 h3 h4
  have hkU : w / 8 < U.length := by
    by_contra hk
    rw [List.getD_eq_default _ _ (by simpa [hl] using hk)] at h1
    omega
  have hk : w / 8 < v.length := hl ▸ hkU
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkU]
  have hd : (List.zipWith (fun u e => dig N Lp u (1 - e)) U v).getD (w / 8) 0 =
      dig N Lp U[w / 8] (1 - v[w / 8]) := by
    rw [List.getD_eq_getElem _ _ (by simp [hk, hkU]), List.getElem_zipWith]
  rw [hd] at h1 h2 h3 h4
  have hUk := hU _ (List.mem_range.2 hkU)
  rw [List.getD_eq_getElem _ _ hkU] at hUk
  have hD : FacetFamily.isDeg N Lp U[w / 8] = false := by
    by_contra h'
    rw [Bool.not_eq_false] at h'
    simp [dig, h'] at h1
  simp only [dig, hD, Bool.cond_false] at h1 h2 h3 h4
  dsimp only
  rw [hD]
  generalize v[w / 8] = e at *
  have hq : cost false e = (bif (1 - e).toNat == 1 then 1 else 0) := by
    unfold cost
    by_cases h0 : e = 0
    · subst h0; rfl
    · have h5 : ((1 - e).toNat == 1) = false := beq_eq_false_iff_ne.2 (by omega)
      rw [h5, Bool.cond_false, ite_eq_right fun h => h0 h.2]
  rw [← hq] at h2 h4
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by omega, ?_⟩, h2⟩, List.all_eq_true.2 fun a ha => ?_⟩
  · rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h3 hUk
    rcases h3 with h3 | h3
    · left; right; omega
    · exact Or.inr (of_decide_eq_true (hUk.resolve_left (by omega)))
  · obtain ⟨hrow, hmem⟩ := hA a ha
    have h5 := List.all_eq_true.1 h4 _ (List.contains_iff_mem.1 hmem)
    rw [Bool.or_eq_true] at h5 ⊢
    have hrk := hrow _ (List.getElem_mem hkU)
    refine h5.imp (fun h5 => ?_) fun h5 => ?_
    · rw [encR, enc_digit _ _ (fun d hd => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hd
        have := hrow u hu
        unfold dig
        cases FacetFamily.isDeg N Lp u <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega),
        List.getD_eq_getElem _ _ (by simpa using hkU), List.getElem_map, dig, hD,
        Bool.cond_false] at h5
      rw [decide_eq_true_eq]
      have : (rowNat N U[w / 8] a).toNat = 0 := by simpa using h5
      omega
    · rw [← encV_next hl hv hrow] at h5
      have hnl : (next N U a v).length = U.length := by simp [next, hl]
      have hnv : ∀ d ∈ List.zipWith (fun u e => dig N Lp u (1 - e)) U (next N U a v), d < 8 := by
        rw [digs_next hl fun u hu => (hrow u hu).1]
        intro d hd
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
        rw [List.getElem_zipWith]
        exact (Nat.sub_le _ _).trans_lt (hv _ (List.getElem_mem _))
      rw [tabP, ite_eq_left ⟨hnl, hnv⟩]
      cases hg : t.get (encV N Lp U (next N U a v)) with
      | none => simp [hg] at h5
      | some z =>
        simp only [hg, Option.elim_some, Nat.ble_eq] at h5
        simp only [Option.map_some, decide_eq_true_eq]
        omega

end QED.DimReg.LineCont.Pack
