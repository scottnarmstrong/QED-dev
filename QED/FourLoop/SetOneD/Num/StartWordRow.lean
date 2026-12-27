/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartOldRows
public import QED.FourLoop.SetOneD.Num.WordRel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The loops with two photons from the reductions of the eight words

The combination of a word is its part at the momentum `s` minus a polynomial of degree one in `s`
with the values at rest as coefficients (`WordData.comb_val`). If the parts at the momentum `s` are
reduced to values of labels (`TopReduced`) and the finite check `wordsK` passes, then the sum of the
loops with two photons satisfies the relation `word_relation` for all `s > 0`, and
`WordEquationAll` holds (`wordEquationAll_of`).
-/

@[expose] public section

open Filter Topology QED.DimReg.GaussCert QED.Algebra.CompactCert
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.ThreeLoopE.ThmR QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

open Red

/-! ### The part at rest -/

/-- Minus the function of the word at `s = 0`. -/
noncomputable def WordData.restA (W : WordData) (d : ℝ) : ℝ :=
  (W.H₀.map fun t => -W.restCoef t d * (⟨W.restLabel t, true⟩ : Point).val d 0).sum

/-- Minus the derivative of the function of the word at `s = 0`. -/
noncomputable def WordData.restB (W : WordData) (d : ℝ) : ℝ :=
  (W.H₁.map fun t => -(W.restCoef t d / (2 * d)) * (⟨W.restLabel t, true⟩ : Point).val d 0).sum

/-- **The combination of a word** is its part at the momentum `s` and a polynomial of degree one. -/
theorem WordData.comb_val (W : WordData) (d s : ℝ) :
    W.comb.val d s = W.top.val d s + W.restA d + W.restB d * s := by
  have h (l : Label) : (⟨l, true⟩ : Point).val d s = (⟨l, true⟩ : Point).val d 0 := rfl
  rw [Comb.val, WordData.comb, List.map_append, List.map_append, List.sum_append, List.sum_append,
    WordData.restA, WordData.restB, ← List.sum_map_mul_right, List.map_map, List.map_map,
    List.map_map, Comb.val, WordData.top, List.map_map]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply, h]
  ring

/-! ### The sum of the words -/

/-- A reduction of the part of a word at the momentum `s`, as a certificate gives it. -/
def TopReduced (W : WordData) (q : List (ℕ × ℕ × ℤ)) (E : Row) : Prop :=
  ∀ d ∈ Dims, ∀ s, 0 < s → 16 * evL q d s * W.top.val d s = (Rel.combOf Rel.sectors false E).val d s

/-- The data of a reduced word: the denominator, `16` times it in factored form, and the
combination. -/
structure RedWord where
  /-- The denominator. -/
  q : List (ℕ × ℕ × ℤ)
  /-- The integer factor. -/
  con : ℤ
  /-- The powers of the factors. -/
  x : List ℕ
  /-- The combination. -/
  E : Row

/-- The check that `con` and `x` give `16 q`. -/
noncomputable def RedWord.ok (r : RedWord) : Bool :=
  linK 118 24 (.lf 0 0 0) fac₂
    [(⟨16, r.q, [[1]], []⟩, [(0, [(0, 0, 1)])]), (⟨-r.con, [(0, 0, 1)], [[1]], r.x⟩,
      [(0, [(0, 0, 1)])])]

theorem RedWord.ok_iff {r : RedWord} (h : r.ok = true) (d s : ℝ) :
    16 * evL r.q d s = r.con * mon fac₂ r.x (d - 4) s := by
  have h1 := linK_ok h d s fun _ => 1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Mt.val, Row.val, evL_cons,
    evL_nil, pv_cons, pv_nil, ev_cons, ev_nil, mon_nil] at h1
  push_cast at h1
  linear_combination h1

/-- The multipliers for the sum of the words, with the common denominator `c`, `x`. -/
noncomputable def wordItems (c : ℤ) (x : List ℕ) (r : Fin 8 → RedWord) : List (Mt × Row) :=
  (List.finRange 8).flatMap fun i =>
    epsItems 22 (classCount i * (c / (r i).con)) (subE x (r i).x) (r i).E 3 wordDen

/-- **The check** of the sum of the words against the relation between the tables. -/
noncomputable def wordsK (W D : ℕ) (T : T) (c : ℤ) (x : List ℕ) (r : Fin 8 → RedWord) : Bool :=
  ((List.finRange 8).all fun i => (r i).ok && decide ((r i).con ∣ c) && leE x (r i).x) &&
    (decide (c ≠ 0) && Nat.beq (x.getD 15 0) 0 && Nat.ble x.length 19) &&
      (shortK 22 wordDen && wordRow.all fun e => shortK 22 e.2.2) &&
        linK W D T fac₂ (wordItems c x r ++ sideItems 22 (-c) x wordRow)

theorem itemsVal_flatMap {ι : Type} (f : ι → List (Mt × Row)) (l : List ι) (d s : ℝ) (V : ℕ → ℝ) :
    itemsVal (l.flatMap f) d s V = (l.map fun i => itemsVal (f i) d s V).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, itemsVal_append, ih, List.map_cons, List.sum_cons]

/-- The values of packed labels, with the factors of the numerators. -/
noncomputable def dval (d s : ℝ) (κ : ℕ) : ℝ :=
  2 ^ Rel.deg (Rel.unpack Rel.sectors κ) * pval d s κ

theorem combOf_dval (E : Row) (d s : ℝ) :
    (Rel.combOf Rel.sectors false E).val d s = E.val d s (dval d s) := by
  rw [Row.val, Comb.val, Rel.combOf, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  simp only [Function.comp_apply, dval, pval]
  ring

theorem dval_master {a : ℕ} (ha : a < 36) (d s : ℝ) :
    dval d s (masterKey a) = (masterPoint a).val d s := by
  rw [dval, (masterKey_ok a ha).2.1, pow_zero, one_mul]
  rfl

/-- The version of `sideItems_ok` for `dval`. -/
theorem sideItems_dval {n : ℕ} (c : ℤ) (x : List ℕ) (d s : ℝ) :
    ∀ L : List (ℕ × ℕ × List (List ℤ)), (∀ e ∈ L, e.1 < 36) →
      (L.all fun e => shortK n e.2.2) = true → itemsVal (sideItems n c x L) d s (dval d s) =
        2 ^ n * masterSum L d s * (c * mon fac₂ x (d - 4) s)
  | [], _, _ => by simp [sideItems, itemsVal, masterSum]
  | e :: L, hL, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have h1 := sideItems_dval c x d s L (fun e he => hL e (List.mem_cons_of_mem _ he)) h.2
    have h2 := epsItems_ok c x [(masterKey e.1, [(0, 0, 1)])] d s (dval d s) e.2.2 e.2.1 h.1
    have h3 : Row.val [(masterKey e.1, [(0, 0, 1)])] d s (dval d s) =
        (masterPoint e.1).val d s := by
      rw [← dval_master (hL e List.mem_cons_self)]
      simp [Row.val]
    have h4 : masterSum (e :: L) d s = s ^ e.2.1 * pv e.2.2 s (epsAt d) *
        (masterPoint e.1).val d s + masterSum L d s := rfl
    rw [sideItems, List.flatMap_cons, itemsVal_append, h2, ← sideItems, h1, h3, h4]
    ring

/-- **The sum of the loops with two photons** in terms of the masters, for all `s > 0`. -/
def WordEquationAll : Prop := ∀ᶠ d in toFour, ∃ A B : ℝ, ∀ s, 0 < s →
  s ^ 3 * pv wordDen s (epsAt d) * (48 * (s * photonTwo (only · 0) d s + A + B * s)) =
    masterSum wordRow d s

theorem WordEquationAll.near (h : WordEquationAll) : WordEquation :=
  h.mono fun _ ⟨A, B, h⟩ => ⟨A, B, by filter_upwards [self_mem_nhdsWithin] with s hs using h s hs⟩

section Sum

variable {W : Fin 8 → WordData} {r : Fin 8 → RedWord} {B D : ℕ} {T : T} {c : ℤ} {x : List ℕ}

/-- The constant term in the relation of the words. -/
noncomputable def wordA (W : Fin 8 → WordData) (d : ℝ) : ℝ :=
  -(∑ i, (classCount i : ℝ) * (W i).restA d) / 48

/-- The coefficient of `s` in the relation of the words. -/
noncomputable def wordB (W : Fin 8 → WordData) (d : ℝ) : ℝ :=
  -(∑ i, (classCount i : ℝ) * (W i).restB d) / 48

/-- **The relation for the loops with two photons**, for all `s > 0`. -/
theorem word_relation (hW : ∀ i, WordTwo i (W i).comb) (hr : ∀ i, TopReduced (W i) (r i).q (r i).E)
    (hc : wordsK B D T c x r = true) {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) :
    s ^ 3 * pv wordDen s (epsAt d) *
      (48 * (s * photonTwo (only · 0) d s + wordA W d + wordB W d * s)) =
        masterSum wordRow d s := by
  simp only [wordsK, Bool.and_eq_true, List.all_eq_true (l := List.finRange 8),
    decide_eq_true_eq, Nat.beq_eq, Nat.ble_eq] at hc
  obtain ⟨⟨⟨h1, ⟨h2, h3⟩, -⟩, h4, h5⟩, h6⟩ := hc
  have hx : mon fac₂ x (d - 4) s ≠ 0 := mon_ne_of fun i hi h0 =>
    fac₂_ne hd hs i hi fun h15 => h0 (h15 ▸ h3)
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast h2
  have key : 48 * (s * photonTwo (only · 0) d s + wordA W d + wordB W d * s) =
      ∑ i, (classCount i : ℝ) * (W i).top.val d s := by
    have e (i : Fin 8) : (W i).top.val d s =
        s * tableInt 8 (only (classTable i) 0) d s / loopGamma d ^ 3 - (W i).restA d -
          (W i).restB d * s := by
      rw [show s * tableInt 8 (only (classTable i) 0) d s / loopGamma d ^ 3 = (W i).comb.val d s
        from hW i d hd s hs, WordData.comb_val]
      ring
    simp only [e, mul_sub, Finset.sum_sub_distrib, wordA, wordB, photonTwo]
    have e1 : ∑ i, (classCount i : ℝ) *
        (s * tableInt 8 (only (classTable i) 0) d s / loopGamma d ^ 3) =
        s * (∑ i, (classCount i : ℝ) * tableInt 8 (only (classTable i) 0) d s) /
          loopGamma d ^ 3 := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (classCount i : ℝ) * ((W i).restB d * s) =
        (∑ i, (classCount i : ℝ) * (W i).restB d) * s := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]
    ring
  rw [key]
  have h7 : itemsVal _ d s (dval d s) = 0 := linK_ok h6 d s (dval d s)
  rw [itemsVal_append, sideItems_dval _ _ d s _ (fun e he => (wordRow_order e he).1) h5, wordItems,
    itemsVal_flatMap] at h7
  have h8 (i : Fin 8) : itemsVal (epsItems 22 (classCount i * (c / (r i).con)) (subE x (r i).x)
      (r i).E 3 wordDen) d s (dval d s) = 2 ^ 22 * (s ^ 3 * pv wordDen s (epsAt d)) *
        (c * mon fac₂ x (d - 4) s) * ((classCount i : ℝ) * (W i).top.val d s) := by
    obtain ⟨⟨a1, a2⟩, a3⟩ := h1 i (List.mem_finRange i)
    have a4 := RedWord.ok_iff a1 d s
    have a5 := hr i d hd s hs
    have a6 : ((c / (r i).con : ℤ) : ℝ) * (r i).con = c := by exact_mod_cast Int.ediv_mul_cancel a2
    have a7 := mon_sub (d - 4) s fac₂ x (r i).x a3
    rw [epsItems_ok _ _ _ _ _ _ _ _ h4, ← combOf_dval, ← a5, a4, ← a6, ← a7]
    push_cast
    ring
  simp only [h8, ← List.ofFn_eq_map, List.sum_ofFn] at h7
  rw [← Finset.mul_sum] at h7
  have h2n : (2 : ℝ) ^ 22 ≠ 0 := by norm_num
  refine mul_left_cancel₀ (mul_ne_zero h2n (mul_ne_zero hc' hx)) ?_
  push_cast at h7
  linear_combination h7

/-- **The relation `WordEquationAll`** from the reductions of the words. -/
theorem wordEquationAll_of (hW : ∀ i, WordTwo i (W i).comb)
    (hr : ∀ i, TopReduced (W i) (r i).q (r i).E) (hc : wordsK B D T c x r = true) :
    WordEquationAll :=
  toFour_dims.mono fun d hd =>
    ⟨wordA W d, wordB W d, fun _ hs => word_relation hW hr hc hd hs⟩

end Sum

end QED.FourLoop.QuenchedLoop.Num

end
