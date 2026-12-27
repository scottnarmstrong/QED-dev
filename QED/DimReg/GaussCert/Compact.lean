/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Reduction
public import QED.DimReg.GaussCert.Perm
public import QED.DimReg.GaussCert.Run

/-!
# Compact certificates for the values of a sector

A compact certificate (`QED.Algebra.CompactCert.Reduction`) holds for every function on index
vectors which satisfies the relations of its rows and vanishes in its sectors of zeros
(`Solves`). Here the function is `secVal`: the value of the label in a sector with nine variables,
with the sign `(-1) ^ (n₀ + ... + n₈)`, and `0` if the power of a numerator is positive.

`solves_sector` proves the hypotheses from finite checks: every template is the relation of a move
(`relOk`), every row which equates two labels belongs to a checked symmetry (`symOk`), and every
listed sector of zeros belongs to a checked set of vanishing labels (`zeroOk`).
-/

@[expose] public section

open QED.Algebra.CompactCert Set QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussCert

variable {P : Prob} {d t : ℝ} {k : ℕ}

/-- The value of an index vector of the sector `k`, with the sign of the sum of the powers. -/
noncomputable def secVal (P : Prob) (d t : ℝ) (k : ℕ) (n : Fin 9 → ℤ) : ℂ :=
  if ∀ j : Fin 9, (P.sec k).N ≤ j → n j ≤ 0 then
    (-1) ^ (∑ j, n j) * P.val d t k (fun j => if h : (j : ℕ) < 9 then n ⟨j, h⟩ else 0) else 0

theorem secVal_idx (h9 : (P.sec k).N + (P.sec k).M = 9) {κ : ℕ} (hκ : κ / 16 ^ 9 = k)
    (h : ∀ j : Fin 9, (P.sec k).N ≤ j → idx 9 κ j ≤ 0) :
    secVal P d t k (idx 9 κ) = (-1) ^ (∑ j, idx 9 κ j) * P.value d t κ := by
  rw [secVal, ite_eq_left h, P.value_eq hκ]
  congr 2
  funext j
  rw [dite_eq_left (j.2.trans_eq h9)]
  rfl

/-! ### Relations as lists of terms -/

section Terms

variable {K : Type*} [CommRing K]

/-- The sum of the terms of a relation. -/
def tsum (ts : List Term) (I : (Fin 9 → ℤ) → K) (x y z : K) (n : Fin 9 → ℤ) : K :=
  (ts.map fun u => u.coeff x y z n * I (n + vec 9 u.sh)).sum

theorem tsum_append (a b : List Term) (I : (Fin 9 → ℤ) → K) (x y z : K) (n : Fin 9 → ℤ) :
    tsum (a ++ b) I x y z n = tsum a I x y z n + tsum b I x y z n := by simp [tsum]

/-- The monomials of the coefficients, with the shifts. -/
def flat (s : ℤ) (ts : List Term) : List ((List ℤ × ℕ × ℕ) × ℤ) :=
  ts.flatMap fun u => u.lin.map fun w => ((u.sh, w.1, w.2.1), s * w.2.2)

theorem flat_sum (s : ℤ) (I : (Fin 9 → ℤ) → K) (x y z : K) (n : Fin 9 → ℤ) : ∀ ts : List Term,
    ((flat s ts).map fun e => (e.2 : K) * (comp n e.1.2.2 * var x y z e.1.2.1 *
      I (n + vec 9 e.1.1))).sum = s * tsum ts I x y z n
  | [] => by simp [flat, tsum]
  | u :: ts => by
    have h1 := flat_sum s I x y z n ts
    have h2 : flat s (u :: ts) = (u.lin.map fun w => ((u.sh, w.1, w.2.1), s * w.2.2)) ++
        flat s ts := rfl
    have h3 : ((u.lin.map fun w => ((u.sh, w.1, w.2.1), s * w.2.2)).map fun e => (e.2 : K) *
        (comp n e.1.2.2 * var x y z e.1.2.1 * I (n + vec 9 e.1.1))).sum =
          s * (u.coeff x y z n * I (n + vec 9 u.sh)) := by
      rw [Term.coeff, List.map_map, ← mul_assoc, ← List.sum_map_mul_left,
        ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
      simp only [Function.comp_apply]
      push_cast
      ring
    rw [h2, List.map_append, List.sum_append, h1, h3, tsum, tsum, List.map_cons, List.sum_cons,
      mul_add]

/-- For each key the coefficients sum to zero. The first argument bounds the length. -/
def netZero {α : Type} [DecidableEq α] : ℕ → List (α × ℤ) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, u :: l => decide (u.2 + ((l.filter fun v => v.1 = u.1).map Prod.snd).sum = 0) &&
      netZero n (l.filter fun v => v.1 ≠ u.1)

theorem netZero_sound {α : Type} [DecidableEq α] (F : α → K) : ∀ (n : ℕ) (l : List (α × ℤ)),
    netZero n l = true → (l.map fun u => (u.2 : K) * F u.1).sum = 0
  | _, [], _ => by simp
  | 0, _ :: _, h => absurd h Bool.false_ne_true
  | n + 1, u :: l, h => by
    rw [netZero, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := netZero_sound F n _ h.2
    have h2 (l : List (α × ℤ)) : (l.map fun u => (u.2 : K) * F u.1).sum =
        ((l.filter fun v => v.1 = u.1).map Prod.snd).sum * F u.1 +
          ((l.filter fun v => v.1 ≠ u.1).map fun u => (u.2 : K) * F u.1).sum := by
      induction l with
      | nil => simp
      | cons v l ih =>
        rw [List.map_cons, List.sum_cons, ih]
        by_cases hv : v.1 = u.1
        · simp [hv]; ring
        · simp [hv]; ring
    have h3 := congrArg (Int.cast (R := K)) h.1
    push_cast at h3
    rw [List.map_cons, List.sum_cons, h2, h1, add_zero, ← add_mul]
    push_cast
    rw [h3, zero_mul]

end Terms

/-! ### The relation of a move -/

/-- The shift `e_h`. -/
def shUp (h : ℕ) : List ℤ := (List.range 9).map fun j => if j = h then 1 else 0

/-- The shift `e_h - e_u`. -/
def shMove (h u : ℕ) : List ℤ :=
  (List.range 9).map fun j => (if j = h then 1 else 0) - if j = u then 1 else 0

theorem vec_shUp (h : Fin 9) : vec 9 (shUp h) = Pi.single h 1 := by
  funext j
  simp [vec, shUp, List.getD_eq_getElem?_getD, Pi.single_apply, Fin.ext_iff]

theorem vec_shMove (h u : Fin 9) : vec 9 (shMove h u) = Pi.single h 1 - Pi.single u 1 := by
  funext j
  simp [vec, shMove, List.getD_eq_getElem?_getD, Pi.single_apply, Fin.ext_iff]

/-- The terms which belong to the change `ℓ` of the variable `h`. -/
def lineTerms (P : Prob) (h : ℕ) (ℓ : Lin) : List Term :=
  ⟨0, shUp h, [(0, h, -ℓ.c₀ P), (2, h, -ℓ.c₁ P)]⟩ ::
    ℓ.cs.map fun u => ⟨0, shMove h u.1, [(0, h, u.2)]⟩

/-- The terms which belong to the variables from the number `h` on. -/
def rowTerms (P : Prob) : List Lin → ℕ → List Term
  | [], _ => []
  | ℓ :: ls, h => lineTerms P h ℓ ++ rowTerms P ls (h + 1)

/-- The relation of a move, with the signs of `secVal`. -/
def Mov.terms (m : Mov) (P : Prob) : List Term :=
  (if m.i = m.j then [⟨0, List.replicate 9 0, [(1, 9, -1)]⟩] else []) ++ rowTerms P m.ls 0

/-- The digits of a row of a certificate: a label of the sector `k` which may be shifted. -/
structure RowLab (P : Prob) (k κ : ℕ) : Prop where
  sec : κ / 16 ^ 9 = k
  lo : ∀ j < 9, 1 ≤ dgt κ j
  hi : ∀ j < 9, dgt κ j ≤ 13
  off : ∀ j < 9, (P.sec k).N ≤ j → dgt κ j ≤ 6

theorem neg_one_zpow_add_one (s : ℤ) : (-1 : ℂ) ^ (s + 1) = -(-1) ^ s := by
  rw [zpow_add₀ (by norm_num)]; simp

theorem lineTerms_sum (h9 : (P.sec k).N + (P.sec k).M = 9) {κ : ℕ} (hκ : RowLab P k κ) (h : Fin 9)
    {ℓ : Lin} (hℓ : ∀ u ∈ ℓ.cs, u.1 < 9) (z : ℂ) :
    tsum (lineTerms P h ℓ) (secVal P d t k) (d : ℂ) (t : ℂ) z (idx 9 κ) =
      (-1) ^ (∑ j, idx 9 κ j) * (((dgt κ h : ℤ) - 6 : ℤ) * linV P d t ℓ (κ + 16 ^ (h : ℕ))) := by
  have hc : (comp (idx 9 κ) h : ℤ) = (dgt κ h : ℤ) - 6 := by simp [comp, idx]
  by_cases h6 : dgt κ h = 6
  · have h1 : ∀ u ∈ lineTerms P h ℓ, u.coeff (d : ℂ) (t : ℂ) z (idx 9 κ) = 0 := by
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · simp [Term.coeff, hc, h6]
      · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hu
        simp [Term.coeff, hc, h6]
    rw [tsum, List.map_congr_left fun u hu => by rw [h1 u hu, zero_mul]]
    simp [h6]
  · have h14 : dgt κ h ≤ 14 := (hκ.hi h h.2).trans (by norm_num)
    have e1 := idx_add h14 h.2
    have hsec := (sec_add h14 h.2).trans hκ.sec
    have hoff (j : Fin 9) (hj : (P.sec k).N ≤ j) : idx 9 (κ + 16 ^ (h : ℕ)) j ≤ 0 := by
      have h2 := hκ.off j j.2 hj
      rw [idx, dgt_add h14]
      split_ifs with h3
      · have h4 := congrArg (dgt κ) h3
        omega
      · push_cast; omega
    have hsum : ∑ j, idx 9 (κ + 16 ^ (h : ℕ)) j = ∑ j, idx 9 κ j + 1 := by
      rw [e1]; simp [Finset.sum_add_distrib]
    have a1 : secVal P d t k (idx 9 κ + vec 9 (shUp h)) =
        -(-1) ^ (∑ j, idx 9 κ j) * P.value d t (κ + 16 ^ (h : ℕ)) := by
      rw [vec_shUp, ← e1, secVal_idx h9 hsec hoff, hsum, neg_one_zpow_add_one]
    have a2 (u : ℕ × ℤ) (hu : u ∈ ℓ.cs) : secVal P d t k (idx 9 κ + vec 9 (shMove h u.1)) =
        (-1) ^ (∑ j, idx 9 κ j) * P.value d t (κ + 16 ^ (h : ℕ) - 16 ^ u.1) := by
      have hu9 := hℓ u hu
      have h1 : 1 ≤ dgt (κ + 16 ^ (h : ℕ)) u.1 := by
        rw [dgt_add h14]; exact (hκ.lo _ hu9).trans (Nat.le_add_right _ _)
      have e2 := idx_sub h1 hu9
      have e3 : idx 9 κ + vec 9 (shMove h u.1) = idx 9 (κ + 16 ^ (h : ℕ) - 16 ^ u.1) := by
        rw [e2, e1, vec_shMove h ⟨u.1, hu9⟩, add_sub_assoc]
      rw [e3, secVal_idx h9 ((sec_sub h1 hu9).trans hsec) fun j hj => ?_, e2]
      · congr 2
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum]
        simp
      · have h3 := hoff j hj
        have h4 : (0 : ℤ) ≤ (Pi.single (⟨u.1, hu9⟩ : Fin 9) (1 : ℤ) : Fin 9 → ℤ) j := by
          rw [Pi.single_apply]; split_ifs <;> norm_num
        rw [e2, Pi.sub_apply]
        omega
    have h5 : tsum (ℓ.cs.map fun u => (⟨0, shMove h u.1, [(0, (h : ℕ), u.2)]⟩ : Term))
        (secVal P d t k) (d : ℂ) (t : ℂ) z (idx 9 κ) =
          (-1) ^ (∑ j, idx 9 κ j) * (((dgt κ h : ℤ) - 6 : ℤ) *
            (ℓ.cs.map fun u => (u.2 : ℂ) * P.value d t (κ + 16 ^ (h : ℕ) - 16 ^ u.1)).sum) := by
      rw [tsum, List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
      simp only [Function.comp_apply, Term.coeff, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, a2 u hu, hc, var]
      ring
    have h6 : tsum (lineTerms P h ℓ) (secVal P d t k) (d : ℂ) (t : ℂ) z (idx 9 κ) =
        (⟨0, shUp h, [(0, (h : ℕ), -ℓ.c₀ P), (2, h, -ℓ.c₁ P)]⟩ : Term).coeff (d : ℂ) (t : ℂ) z
          (idx 9 κ) * secVal P d t k (idx 9 κ + vec 9 (shUp h)) + _ := congrArg (_ + ·) h5
    rw [h6, a1, linV]
    simp only [Term.coeff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hc, var]
    push_cast
    ring

theorem rowTerms_sum (h9 : (P.sec k).N + (P.sec k).M = 9) {κ : ℕ} (hκ : RowLab P k κ) (z : ℂ) :
    ∀ (ls : List Lin) (h : ℕ), h + ls.length ≤ 9 → (∀ ℓ ∈ ls, ∀ u ∈ ℓ.cs, u.1 < 9) →
      tsum (rowTerms P ls h) (secVal P d t k) (d : ℂ) (t : ℂ) z (idx 9 κ) =
        (-1) ^ (∑ j, idx 9 κ j) * rowV P d t ls h κ
  | [], _, _, _ => by simp [rowTerms, rowV, tsum]
  | ℓ :: ls, h, hh, hℓ => by
    rw [List.length_cons] at hh
    rw [rowTerms, tsum_append, rowTerms_sum h9 hκ z ls (h + 1) (by omega)
      fun ℓ' h' => hℓ ℓ' (List.mem_cons_of_mem _ h'), rowV, mul_add]
    exact congrArg (· + _) (lineTerms_sum h9 hκ ⟨h, by omega⟩ (hℓ ℓ List.mem_cons_self) z)

theorem rowDom_of {κ : ℕ} (hκ : RowLab P k κ) : ∀ (ls : List Lin) (h : ℕ), h + ls.length ≤ 9 →
    (∀ ℓ ∈ ls, ∀ u ∈ ℓ.cs, u.1 < 9) → RowDom ls h κ
  | [], _, _, _ => trivial
  | ℓ :: ls, h, hh, hℓ => by
    rw [List.length_cons] at hh
    have h14 : dgt κ h ≤ 14 := (hκ.hi h (by omega)).trans (by norm_num)
    refine ⟨fun _ => ⟨h14, fun u hu => ?_⟩, rowDom_of hκ ls (h + 1) (by omega)
      fun ℓ' h' => hℓ ℓ' (List.mem_cons_of_mem _ h')⟩
    rw [dgt_add h14]
    exact (hκ.lo _ (hℓ ℓ List.mem_cons_self u hu)).trans (Nat.le_add_right _ _)

/-- **The terms of a move are a relation** between the values of the sector. -/
theorem Mov.terms_sum {m : Mov} (h : m.ok P = true) (hF : P.Fine d t m.k)
    (h9 : (P.sec m.k).N + (P.sec m.k).M = 9) {κ : ℕ} (hκ : RowLab P m.k κ) (z : ℂ) :
    tsum (m.terms P) (secVal P d t m.k) (d : ℂ) (t : ℂ) z (idx 9 κ) = 0 := by
  have h' := h
  simp only [Mov.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h'
  obtain ⟨-, -, -, -, hlen, hh⟩ := h'
  have hℓ : ∀ ℓ ∈ m.ls, ∀ u ∈ ℓ.cs, u.1 < 9 := by
    intro ℓ hℓ u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hℓ
    have h1 := (hh i (hi.trans_eq hlen)).1 u (by
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
    exact h1.trans_eq h9
  have hL : 0 + m.ls.length ≤ 9 := by omega
  have hoff : ∀ j : Fin 9, (P.sec m.k).N ≤ j → idx 9 κ j ≤ 0 := fun j hj => by
    have := hκ.off j j.2 hj
    simp only [idx]; omega
  have h1 := Mov.relation h hF ⟨hκ.sec, fun i hi => hκ.off _ (by omega) (Nat.le_add_right _ _)⟩
    (rowDom_of hκ m.ls 0 hL hℓ)
  rw [Mov.terms, tsum_append, rowTerms_sum h9 hκ z m.ls 0 hL hℓ, ← h1]
  have h2 : vec 9 (List.replicate 9 0) = 0 := vec_replicate 9
  split_ifs with hij
  · have h3 : tsum [⟨0, List.replicate 9 0, [(1, 9, -1)]⟩] (secVal P d t m.k) (d : ℂ) (t : ℂ) z
        (idx 9 κ) = -(d : ℂ) * secVal P d t m.k (idx 9 κ) := by
      rw [tsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, add_zero, add_zero]
      simp [Term.coeff, comp, var]
    rw [h3, secVal_idx h9 hκ.sec hoff]
    ring
  · simp [tsum]

/-! ### The checks -/

/-- The label of the sector `k` with the index vector of a row. -/
def relab (k w : ℕ) : ℕ := k * 16 ^ 9 + w % 16 ^ 9

theorem dgt_relab (k w : ℕ) {j : ℕ} (hj : j < 9) : dgt (relab k w) j = dgt w j := by
  rw [relab, dgt_add_mul k 9 _ j hj]
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hj
  unfold dgt
  rw [hc, show 16 ^ (j + c + 1) = 16 ^ j * (16 * 16 ^ c) by ring, Nat.mod_mul_right_div_self,
    Nat.mod_mul_right_mod]

theorem idx_relab (k w : ℕ) : idx 9 (relab k w) = idx 9 w := by
  funext j
  rw [idx, idx, dgt_relab k w j.2]

theorem relab_sec (k w : ℕ) : relab k w / 16 ^ 9 = k := by
  rw [relab, add_comm, Nat.add_mul_div_right _ _ (by norm_num),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by norm_num)), zero_add]

/-- The templates with the number `e.1` are `e.2.1` times the relation of the move `e.2.2`. -/
def relOk (P : Prob) (k : ℕ) (rels : List Term) (e : ℕ × ℤ × Mov) : Bool :=
  decide (e.2.2.k = k) && (e.2.2.ok P &&
    let l := flat 1 (rels.filter fun u => u.op = e.1) ++ flat (-e.2.1) (e.2.2.terms P)
    netZero l.length l)

/-- The difference of two labels. -/
def shDiff (κ κ' : ℕ) : List ℤ := (List.range 9).map fun j => (dgt κ' j : ℤ) - dgt κ j

theorem vec_shDiff (κ κ' : ℕ) (j : Fin 9) :
    vec 9 (shDiff κ κ') j = (dgt κ' j : ℤ) - dgt κ j := by
  simp [vec, shDiff, List.getD_eq_getElem?_getD]

/-- The row `u.1` says that its label and the label `u.2` have the same value. -/
def pairOk (P : Prob) (k : ℕ) (rels : List Term) (r : Perm) (u : ℕ × ℕ) : Bool :=
  r.fits P (relab k u.1) u.2 && (decide (u.2 / 16 ^ 9 = k) &&
    ((List.range 9).all (fun j => decide (j < (P.sec k).N) || decide (dgt u.2 j ≤ 6)) &&
    (decide ((shDiff (relab k u.1) u.2).sum = 0) &&
    let l := flat 1 (rels.filter fun v => v.op = opOf 9 u.1) ++
      [((List.replicate 9 0, 0, 9), -1), ((shDiff (relab k u.1) u.2, 0, 9), 1)]
    netZero l.length l)))

/-- A symmetry, and rows which follow from it. -/
def symOk (P : Prob) (k : ℕ) (rels : List Term) (e : Perm × List (ℕ × ℕ)) : Bool :=
  decide (e.1.k = k ∧ e.1.k' = k) && (e.1.ok P && e.2.all (pairOk P k rels e.1))

/-- A row: the powers of the numerators from the number `N` on are not positive, and the relation is
one of the lists. -/
def rowOk (N : ℕ) (mv : List (ℕ × ℤ × Mov)) (sy : List (Perm × List (ℕ × ℕ)))
    (w : ℕ) : Bool :=
  ((List.range 9).all fun j => decide (j < N) || decide (dgt w j ≤ 6)) &&
    (decide (opOf 9 w < 2) || ((mv.any fun e => decide (e.1 = opOf 9 w)) ||
      sy.any fun e => e.2.any fun u => decide (u.1 = w)))

/-- Every listed sector of zeros belongs to a set of vanishing labels. The powers of the numerators
need not be listed, since they are at most `0` in the sector. -/
def zeroOk (P : Prob) (k : ℕ) (zr : List Zer) (zs : List ℕ) : Bool :=
  zs.all fun z => zr.any fun w => decide (w.k = k) && (w.ok P &&
    w.rest.all fun h => decide (h < 9) && (decide ((P.sec k).N ≤ h) || z.testBit (4 * h + 3)))

/-- The relations of the certificate, in the notation of the sums above. -/
theorem rowSum_eq {rels : List Term} {w : ℕ} (hw : 2 ≤ opOf 9 w) (I : (Fin 9 → ℤ) → ℂ)
    (x y z : ℂ) (n : Fin 9 → ℤ) : rowSum (units 9 ++ rels) (opOf 9 w) I x y z n =
      tsum (rels.filter fun u => u.op = opOf 9 w) I x y z n := by
  rw [rowSum, List.filter_append, show ((units 9).filter fun t => t.op = opOf 9 w) = [] by
    simp [units, show (0 : ℕ) ≠ opOf 9 w by omega, show (1 : ℕ) ≠ opOf 9 w by omega],
    List.nil_append]
  rfl

theorem relOk_sound {rels : List Term} {e : ℕ × ℤ × Mov} (h : relOk P k rels e = true)
    (hF : P.Fine d t k) (h9 : (P.sec k).N + (P.sec k).M = 9) {κ : ℕ} (hκ : RowLab P k κ) (z : ℂ) :
    tsum (rels.filter fun u => u.op = e.1) (secVal P d t k) (d : ℂ) (t : ℂ) z (idx 9 κ) = 0 := by
  simp only [relOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h1, h2⟩ := h
  have h3 := netZero_sound (K := ℂ) (fun u => comp (idx 9 κ) u.2.2 *
    var (d : ℂ) (t : ℂ) z u.2.1 * secVal P d t e.2.2.k (idx 9 κ + vec 9 u.1)) _ _ h2
  rw [List.map_append, List.sum_append, flat_sum, flat_sum, Mov.terms_sum h1 hF h9 hκ] at h3
  simpa using h3

theorem symOk_sound {rels : List Term} {e : Perm × List (ℕ × ℕ)} (h : symOk P k rels e = true)
    (hd : 0 < d) (ht : 0 ≤ t) (hF : P.Fine d t k) (h9 : (P.sec k).N + (P.sec k).M = 9)
    {u : ℕ × ℕ} (hu : u ∈ e.2) (hκ : RowLab P k (relab k u.1)) (z : ℂ) :
    tsum (rels.filter fun v => v.op = opOf 9 u.1) (secVal P d t k) (d : ℂ) (t : ℂ) z
      (idx 9 u.1) = 0 := by
  simp only [symOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := e.2)] at h
  obtain ⟨⟨hk, hk'⟩, h1, h2⟩ := h
  have h3 := h2 u hu
  simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h3
  obtain ⟨g1, g2, g3, g4, g5⟩ := h3
  have h6 := Perm.value_eq h1 hd ht (hk ▸ hF) (hk' ▸ hF) ((relab_sec k u.1).trans hk.symm)
    (g2.trans hk'.symm) g1
  have hv : idx 9 u.1 + vec 9 (shDiff (relab k u.1) u.2) = idx 9 u.2 := by
    funext j
    rw [Pi.add_apply, vec_shDiff, dgt_relab k u.1 j.2, idx, idx]
    ring
  have hsum : ∑ j, idx 9 u.2 j = ∑ j, idx 9 (relab k u.1) j := by
    have h7 : (shDiff (relab k u.1) u.2).sum =
        ∑ j : Fin 9, ((dgt u.2 j : ℤ) - dgt (relab k u.1) j) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (dgt u.2 j : ℤ) - dgt (relab k u.1) j)]
      rfl
    rw [h7, Finset.sum_sub_distrib, sub_eq_zero] at g4
    simp only [idx, Finset.sum_sub_distrib, g4]
  have hoff : ∀ j : Fin 9, (P.sec k).N ≤ j → idx 9 u.2 j ≤ 0 := fun j hj => by
    have h8 := (g3 j j.2).resolve_left (not_lt.2 hj)
    simp only [idx]; omega
  have h7 := netZero_sound (K := ℂ) (fun v => comp (idx 9 u.1) v.2.2 *
    var (d : ℂ) (t : ℂ) z v.2.1 * secVal P d t k (idx 9 u.1 + vec 9 v.1)) _ _ g5
  have h0 : vec 9 (List.replicate 9 0) = 0 := vec_replicate 9
  rw [List.map_append, List.sum_append, flat_sum] at h7
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, add_zero, hv] at h7
  have h8 : secVal P d t k (idx 9 u.2) = secVal P d t k (idx 9 (relab k u.1)) := by
    rw [secVal_idx h9 g2 hoff, secVal_idx h9 (relab_sec k u.1) fun j hj => ?_, hsum, h6]
    have := hκ.off j j.2 hj
    simp only [idx]; omega
  rw [idx_relab] at h8
  rw [h8] at h7
  simpa [comp, var] using h7

theorem zeroOk_sound {zr : List Zer} {zs : List ℕ} (h : zeroOk P k zr zs = true) (hd : 0 < d)
    (hd' : Irr d) (ht : 0 ≤ t) (hF : P.Fine d t k) (h9 : (P.sec k).N + (P.sec k).M = 9) {κ : ℕ}
    (hκ : κ / 16 ^ 9 = k) (hz : ZeroAt zs (idx 9 κ)) : secVal P d t k (idx 9 κ) = 0 := by
  obtain ⟨z, hz, h1⟩ := hz
  simp only [zeroOk, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨w, -, rfl, h2, h3⟩ := h z hz
  by_cases hoff : ∀ j : Fin 9, (P.sec w.k).N ≤ j → idx 9 κ j ≤ 0
  · rw [secVal_idx h9 hκ hoff, Zer.relation h2 hd hd' ht hF hκ fun j hj => ?_, mul_zero]
    have h4 := (h3 j hj).2.elim (hoff ⟨j, (h3 j hj).1⟩) (h1 ⟨j, (h3 j hj).1⟩)
    simp only [idx] at h4
    omega
  · rw [secVal, ite_eq_right hoff]

/-- **The values of a sector may be used in a compact certificate**, if the finite checks pass. The
number `m ≥ 1` bounds the shifts of the templates. -/
theorem solves_sector (hd : 0 < d) (hd' : Irr d) (ht : 0 ≤ t) (hF : P.Fine d t k)
    (h9 : (P.sec k).N + (P.sec k).M = 9) {Bx : Box} {rels : List Term} {codes rows : Tree}
    {q : Poly3} {a b c T M R m : ℕ} (hm0 : 1 ≤ m)
    (hs : smallOk Bx m 9 rels codes rows q a b c T M R = true)
    {mv : List (ℕ × ℤ × Mov)} (hm : mv.all (relOk P k rels) = true)
    {sy : List (Perm × List (ℕ × ℕ))} (hy : sy.all (symOk P k rels) = true)
    (hr : rows.all (rowOk (P.sec k).N mv sy) = true) {zr : List Zer} {zs : List ℕ}
    (hz : zeroOk P k zr zs = true) (z : ℂ) :
    Solves rels zs rows (T + M) R (secVal P d t k) (d : ℂ) (t : ℂ) z := by
  simp only [smallOk, Bool.and_eq_true, Nat.ble_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hm1⟩, hts⟩, -⟩, -⟩, hrows⟩, -⟩, -⟩, hlen⟩, -⟩, hrel⟩ := hs
  rw [List.all_eq_true] at hm hy
  have hrow (i : ℕ) : RowLab P k (relab k (keysOf rows i)) ∧
      (rowOk (P.sec k).N mv sy (keysOf rows i) = true) ∧
        ∀ j < 9, m ≤ dgt (keysOf rows i) j ∧ dgt (keysOf rows i) j + m ≤ 14 := by
    obtain ⟨w, hw, e⟩ := rows.get_of_all hrows i
    obtain ⟨w', hw', e'⟩ := rows.get_of_all hr i
    have h1 : keysOf rows i = w := e _
    have h2 : keysOf rows i = w' := e' _
    have h3 := inner_sound m 9 _ hw
    rw [← h1] at h3
    rw [← h2] at hw'
    have h4 := hw'
    simp only [rowOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq] at h4
    refine ⟨⟨relab_sec _ _, fun j hj => ?_, fun j hj => ?_, fun j hj hN => ?_⟩, hw', h3⟩
    · rw [dgt_relab _ _ hj]; exact hm0.trans (h3 j hj).1
    · rw [dgt_relab _ _ hj]; have := (h3 j hj).2; omega
    · rw [dgt_relab _ _ hj]; exact (h4.1 j hj).resolve_left (by omega)
  refine ⟨fun i hi hj => ?_, fun i _ u hu _ h0 => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hrow i
    have h3 := relRows_sound _ hrel (i - (T + M)) (by omega)
    rw [Nat.add_sub_cancel' hj] at h3
    have h3' : 2 ≤ opOf 9 (keysOf rows i) := h3
    rw [rowSum_eq h3']
    simp only [rowOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h2
    rcases h2.2 with h4 | ⟨e, he, h4⟩ | ⟨e, he, u, hu, h4⟩
    · omega
    · have h5 := relOk_sound (hm e he) hF h9 h1 z
      rwa [h4, idx_relab] at h5
    · rw [← h4] at h1 ⊢
      exact symOk_sound (hy e he) hd ht hF h9 hu h1 z
  · obtain ⟨-, -, h3⟩ := hrow i
    have hsh := (Term.ok_iff ((termsOk_sound hts).1 u hu)).1
    obtain ⟨l, -, -, h4⟩ := shift_exists hm1 9 u.sh (keysOf rows i) hsh h3
    have h5 : idx 9 (keysOf rows i) + vec 9 u.sh = idx 9 (relab k l) := by
      funext j
      rw [idx_relab, idx, (h4 j j.2).1, Pi.add_apply, idx, vec]
      ring
    rw [h5] at h0 ⊢
    exact zeroOk_sound hz hd hd' ht hF h9 (relab_sec _ _) h0

end QED.DimReg.GaussCert

end
