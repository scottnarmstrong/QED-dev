/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.KernelState
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The products of the program

Each product of the program is the operation of `QED.FourLoop.LineTrace.Steps` with the same name,
followed by `cutS`.

* `Lists`: a list of indices of the program and the set of these indices;
* `staV_vecm`, `staV_openm`, `staV_closem`: the products with a vector and with an index;
* `staV_diag`, `staV_cutG`, `staV_mapE`, `staV_subk`, `staV_ren`: the other operations.
-/

@[expose] public section

open Finset QED.FourLoop.LineTrace
open QED.FourLoop.TraceKernel (Pol El Dot force two bit step)
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace.Kernel

noncomputable section

variable {M : ℕ}

/-! ### Linear extensions -/

section Lift

variable {C : Type*} [CommRing C]

/-- The linear extension of a sum of operations is the sum of the extensions. -/
theorem lift_add (T U : ℕ → State C) (S : State C) :
    lift (fun c => T c + U c) S = lift T S + lift U S := by
  induction S using Finsupp.induction_linear with
  | zero => simp only [map_zero, add_zero]
  | add S S' h h' => simp only [map_add, h, h']; abel
  | single c x => simp only [lift_single, smul_add]

/-- The linear extension of the zero operation is zero. -/
theorem lift_zero (S : State C) : lift (fun _ => 0) S = 0 := by
  induction S using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add S S' h h' => rw [map_add, h, h', add_zero]
  | single c x => rw [lift_single, smul_zero]

/-- The linear extension of a finite sum of operations is the sum of the extensions. -/
theorem lift_sum {κ : Type*} (s : Finset κ) (T : κ → ℕ → State C) (S : State C) :
    lift (fun c => ∑ i ∈ s, T i c) S = ∑ i ∈ s, lift (T i) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, lift_zero]
  | insert i s hi ih => simp only [sum_insert hi, lift_add, ih]

/-- The linear extension of a sum over a list of operations is the sum of the extensions. -/
theorem lift_list {κ : Type*} (l : List κ) (T : κ → ℕ → State C) (S : State C) :
    lift (fun c => (l.map fun i => T i c).sum) S = (l.map fun i => lift (T i) S).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, lift_zero]
  | cons i l ih => simp only [List.map_cons, List.sum_cons, lift_add, ih]

/-- The composition of two linear extensions is the linear extension of the composition. -/
theorem lift_lift (T U : ℕ → State C) (S : State C) :
    lift T (lift U S) = lift (fun c => lift T (U c)) S := by
  induction S using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add S S' h h' => simp only [map_add, h, h']
  | single c x => rw [lift_single, lift_single, map_smul]

/-- Two operations that agree on the codes with the open indices `O`. -/
theorem lift_congr {O : Finset ℕ} {S : State C} (hS : S ∈ Open C O) {T U : ℕ → State C}
    (h : ∀ c, Good O c → T c = U c) : lift T S = lift U S :=
  eq_of_codes hS fun c hc => by rw [lift_single, lift_single, h c hc]

/-- The restriction to at most `g` factors commutes with finite sums. -/
theorem cut_sum {κ : Type*} (g : ℕ) (s : Finset κ) (T : κ → State C) :
    cutS g (∑ i ∈ s, T i) = ∑ i ∈ s, cutS g (T i) := map_sum _ _ _

/-- The restriction to at most `g` factors commutes with sums over lists. -/
theorem cut_list {κ : Type*} (g : ℕ) (l : List κ) (T : κ → State C) :
    cutS g (l.map T).sum = (l.map fun i => cutS g (T i)).sum := by
  rw [map_list_sum, List.map_map]
  rfl

end Lift

/-! ### Lists of indices -/

variable {O : Finset ℕ} {l : ℕ} {a : El}

/-- The list `op` contains each index of the set `O` once, and all are below `6`. -/
structure Lists (op : Comp) (O : Finset ℕ) : Prop where
  nodup : (op.list.map Prod.fst).Nodup
  mem : ∀ q, q ∈ O ↔ q ∈ op.list.map Prod.fst
  lt : ∀ q ∈ O, q < 6

/-- A sum over the entries of a list of indices is the sum over the set of the indices. -/
theorem Lists.sum {N : Type*} [AddCommMonoid N] {op : Comp} (h : Lists op O) (f : ℕ → N) :
    (op.list.map fun e => f e.1).sum = ∑ q ∈ O, f q := by
  have h1 : O = (op.list.map Prod.fst).toFinset := by
    ext q
    rw [List.mem_toFinset]
    exact h.mem q
  rw [h1, List.sum_toFinset _ h.nodup, List.map_map]
  rfl

/-- Only the open indices contribute to a sum over all indices. -/
theorem sum_tag (h : ∀ q ∈ O, q < 6) (s : Bool) (x : ℕ → ℕ) {c : ℕ} (hc : Good O c) :
    ∑ q ∈ range 6, (tagT s (5 + q) (x q) c : State (Lau M)) =
      ∑ q ∈ O, tagT s (5 + q) (x q) c := by
  refine (sum_subset (fun q hq => mem_range.mpr (h q hq)) fun q hq h0 => ?_).symm
  obtain ⟨b, t, hf, rfl⟩ := hc
  have hq := mem_range.mp hq
  rw [tagT, testBit_enc hf.lt (by omega), (hf.of_notMem hq h0).1, ite_eq_right Bool.false_ne_true]

/-! ### Vectors -/

/-- The components of a vector in the program. -/
def compOf : List (ℕ × ℤ) → Comp
  | [] => .nil
  | e :: v => .cons e.1 (if e.2 < 0 then 1 else 0) (compOf v)

/-- The components are `1` or `-1`, in the five generators. -/
def UnitVec (v : List (ℕ × ℤ)) : Prop := ∀ e ∈ v, e.1 < 5 ∧ (e.2 = 1 ∨ e.2 = -1)

/-- The sum with signs over the components of a unit vector is the sum with its coefficients over
its entries. -/
theorem sum_compOf {N : Type*} [AddCommGroup N] [Module (Lau M) N] {v : List (ℕ × ℤ)}
    (hv : UnitVec v) (f : ℕ → N) :
    ((compOf v).list.map fun e => (-1 : Lau M) ^ e.2 • f e.1).sum =
      (v.map fun e => (e.2 : Lau M) • f e.1).sum := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    rw [compOf, Comp.list, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      ih fun e he => hv e (List.mem_cons_of_mem _ he)]
    congr 2
    rcases (hv e List.mem_cons_self).2 with h | h <;> rw [h] <;> simp

/-- The components of a unit vector have indices below `5` and signs below `2`. -/
theorem mem_compOf {v : List (ℕ × ℤ)} (hv : UnitVec v) :
    ∀ e ∈ (compOf v).list, e.1 < 5 ∧ e.2 < 2 := by
  induction v with
  | nil => exact fun e he => absurd he List.not_mem_nil
  | cons e v ih =>
    intro e' he
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨(hv e List.mem_cons_self).1, ?_⟩
      change (if e.2 < 0 then 1 else 0) < 2
      split_ifs <;> omega
    · exact ih (fun e he => hv e (List.mem_cons_of_mem _ he)) e' he

/-- The entries of a list of scalar products. -/
def Dots.list : Dots → List (ℕ × Dot)
  | .nil => []
  | .cons j d t => (j, d) :: t.list

/-- The scalar product with the generator `j`. -/
def dotsV (M : ℕ) (d : Dots) (j : ℕ) : Lau M :=
  (d.list.map fun e => if e.1 = j then dotV M e.2 else 0).sum

/-- The entries belong to generators, and their signs are `0` or `1`. -/
def OkDots (d : Dots) : Prop := ∀ e ∈ d.list, e.1 < 5 ∧ OkD e.2

/-- The part of a product with a vector that uses the scalar products. -/
def dotE (M s g : ℕ) (a : El) (d : Dots) : El :=
  Dots.rec (motive := fun _ => El) .nil (fun j d _ ih => dotK M d fun f0 f1 => mergeE
    (opE bitTable gradeTable parityTable s j 1 (Nat.succ g) 0 0 (two j) f0 f1 a) ih) d

/-- The part with the scalar products, for a first entry, is the sum of the contraction with this
generator and the part for the rest. -/
theorem dotE_cons (s g : ℕ) (j : ℕ) (d : Dot) (t : Dots) :
    dotE M s g a (.cons j d t) = mergeE (opE bitTable gradeTable parityTable s j 1 (Nat.succ g) 0 0
      (two j) (dotF M 0 d) (dotF M 1 d) a) (dotE M s g a t) := by
  have e : dotE M s g a (.cons j d t) = dotK M d fun f0 f1 => mergeE
    (opE bitTable gradeTable parityTable s j 1 (Nat.succ g) 0 0 (two j) f0 f1 a)
      (dotE M s g a t) := rfl
  rw [e, dotK_eq]

/-- The contraction is additive in its factor. -/
theorem cutT_add (s : Bool) (j : ℕ) (x y : Lau M) (c : ℕ) :
    cutT s j (x + y) c = cutT s j x c + cutT s j y c := by
  rw [cutT, cutT, cutT]
  split_ifs
  · rw [mul_add, Finsupp.single_add]
  · rw [add_zero]

/-- The contraction with the factor zero is zero. -/
theorem cutT_zero (s : Bool) (j c : ℕ) : cutT s j (0 : Lau M) c = 0 := by
  rw [cutT, mul_zero, Finsupp.single_zero, ite_self]

/-- The value of the part with the scalar products is the sum of the contractions with the five
generators, restricted to at most `g` factors. -/
theorem staV_dotE {s g : ℕ} (hs : s < 2) (hg : g < 15) {d : Dots} (hd : OkDots d)
    (ha : OkE O (· ≤ M) l a) : staV M (dotE M s g a d) =
      cutS g (lift (fun c => ∑ j ∈ range 5, cutT (s == 1) j (dotsV M d j) c) (staV M a)) := by
  induction d with
  | nil =>
    have e : (fun c => ∑ j ∈ range 5, cutT (s == 1) j (dotsV M .nil j) c) = fun _ => 0 := by
      funext c
      exact sum_eq_zero fun j _ => cutT_zero _ j c
    rw [e, lift_zero, map_zero]
    rfl
  | cons j d t ih =>
    obtain ⟨hj, hd1⟩ := hd (j, d) List.mem_cons_self
    have e : (fun c => ∑ i ∈ range 5, cutT (s == 1) i (dotsV M (.cons j d t) i) c) = fun c =>
        cutT (s == 1) j (dotV M d) c + ∑ i ∈ range 5, cutT (s == 1) i (dotsV M t i) c := by
      funext c
      have e1 (i : ℕ) : dotsV M (.cons j d t) i = (if j = i then dotV M d else 0) +
          dotsV M t i := by
        rw [dotsV, Dots.list, List.map_cons, List.sum_cons]
        rfl
      simp only [e1, cutT_add, sum_add_distrib]
      congr 1
      rw [sum_eq_single_of_mem j (mem_range.mpr hj) fun i _ hi => by
        rw [ite_eq_right (Ne.symm hi), cutT_zero], ite_eq_left rfl]
    rw [dotE_cons, staV_mergeE, ih fun e he => hd e (List.mem_cons_of_mem _ he),
      staV_cutE hs hj hg hd1 ha, e, lift_add, map_add]

/-- The part with the scalar products keeps the open indices. -/
theorem okE_dotE {s g : ℕ} (hs : s < 2) (hg : g < 15) {d : Dots} (hd : OkDots d)
    (ha : OkE O (· ≤ M) l a) : OkE O (fun _ => True) l (dotE M s g a d) := by
  induction d with
  | nil => trivial
  | cons j d t ih =>
    rw [dotE_cons]
    exact okE_mergeE (fun _ => trivial) (okE_cutE hs (hd (j, d) List.mem_cons_self).1 hg d ha)
      (ih fun e he => hd e (List.mem_cons_of_mem _ he))

/-- The three parts of the product with a vector. -/
theorem vecm_eq (s g : ℕ) (c : Comp) (d : Dots) (op : Comp) :
    vecm M bitTable gradeTable parityTable s g (.mk c d) op a = mergeE (mergeE
      (Bool.rec (motive := fun _ => El) (sumC (fun i n =>
        opS M bitTable gradeTable parityTable s i 0
        (Nat.pred g) n (two i) 0 a) c) .nil (Nat.beq g 0)) (dotE M s g a d))
      (sumC (fun q _ => sumC (fun i n => opS M bitTable gradeTable parityTable s (5 + q) 1
        (Nat.succ g) n (Nat.shiftLeft (Nat.succ i) (11 + 4 * q)) (two (5 + q)) a) c) op) := rfl

/-- A shift to the left by `h` bits is the multiplication with `2 ^ h`. -/
theorem shift_eq (x h : ℕ) : Nat.shiftLeft x h = x * 2 ^ h := Nat.shiftLeft_eq x h

/-- **The product with a slashed vector.** -/
theorem staV_vecm {s g : ℕ} (hs : s < 2) (hg : g < 15) {v : List (ℕ × ℤ)} (hv : UnitVec v)
    {d : Dots} (hd : OkDots d) {op : Comp} (hop : Lists op O) (ha : OkE O (· ≤ M) l a) :
    staV M (vecm M bitTable gradeTable parityTable s g (.mk (compOf v) d) op a) =
      cutS g (lift (vecT (s == 1) v (dotsV M d)) (staV M a)) := by
  have h1 : staV M (Bool.rec (motive := fun _ => El) (sumC (fun i n =>
      opS M bitTable gradeTable parityTable s i 0 (Nat.pred g) n (two i) 0 a) (compOf v)) .nil
        (Nat.beq g 0)) = cutS g (lift (fun c => (v.map fun e =>
          (e.2 : Lau M) • (newT (s == 1) e.1 c : State (Lau M))).sum) (staV M a)) := by
    have e (c : ℕ) := sum_compOf (M := M) hv fun i => (newT (s == 1) i c : State (Lau M))
    simp only [← e]
    rw [lift_list, cut_list]
    have e2 : (Bool.rec (motive := fun _ => El) (sumC (fun i n =>
        opS M bitTable gradeTable parityTable s i 0 (Nat.pred g) n (two i) 0 a) (compOf v)) .nil
          (Nat.beq g 0) : El) = if g = 0 then .nil else sumC (fun i n =>
            opS M bitTable gradeTable parityTable s i 0 (Nat.pred g) n (two i) 0 a) (compOf v) :=
      cif_beq _ _ _ _
    have e3 : ∀ e ∈ (compOf v).list, staV M (if g = 0 then .nil else
        opS M bitTable gradeTable parityTable s e.1 0 (Nat.pred g) e.2 (two e.1) 0 a) =
        cutS g (lift (fun c => (-1 : Lau M) ^ e.2 • (newT (s == 1) e.1 c : State (Lau M)))
          (staV M a)) := fun e he => by
      obtain ⟨h1, h2⟩ := mem_compOf hv e he
      rw [← staV_newS hs (by omega) hg h2 (fun c hc hb => (hc.new h1 hb).2) ha, cif_beq]
    rw [e2]
    split_ifs with h0
    · rw [staV]
      refine (List.sum_eq_zero fun x hx => ?_).symm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      rw [← e3 e he, ite_eq_left h0, staV]
    · rw [staV_sumC]
      exact congrArg _ (List.map_congr_left fun e he => by
        rw [← e3 e he, ite_eq_right h0])
  have h2 : staV M (sumC (fun q _ => sumC (fun i n => opS M bitTable gradeTable parityTable s
      (5 + q) 1 (Nat.succ g) n (Nat.shiftLeft (Nat.succ i) (11 + 4 * q)) (two (5 + q)) a)
        (compOf v)) op) = cutS g (lift (fun c => ∑ q ∈ range 6, (v.map fun e => (e.2 : Lau M) •
          (tagT (s == 1) (5 + q) ((e.1 + 1) * 2 ^ (11 + 4 * q)) c : State (Lau M))).sum)
            (staV M a)) := by
    have e4 : lift (fun c => ∑ q ∈ range 6, (v.map fun e => (e.2 : Lau M) •
        (tagT (s == 1) (5 + q) ((e.1 + 1) * 2 ^ (11 + 4 * q)) c : State (Lau M))).sum)
          (staV M a) = lift (fun c => ∑ q ∈ O, (v.map fun e => (e.2 : Lau M) •
        (tagT (s == 1) (5 + q) ((e.1 + 1) * 2 ^ (11 + 4 * q)) c : State (Lau M))).sum)
          (staV M a) := by
      refine lift_congr ha.mem fun c hc => ?_
      refine (sum_subset (fun q hq => mem_range.mpr (hop.lt q hq)) fun q hq h0 => ?_).symm
      obtain ⟨b, t, hf, rfl⟩ := hc
      have hq := mem_range.mp hq
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      rw [tagT, testBit_enc hf.lt (by omega), (hf.of_notMem hq h0).1,
        ite_eq_right Bool.false_ne_true, smul_zero]
    rw [e4, staV_sumC, lift_sum, cut_sum, ← hop.sum]
    refine congrArg _ (List.map_congr_left fun e he => ?_)
    have hq : e.1 < 6 := hop.lt e.1 ((hop.mem e.1).mpr (List.mem_map_of_mem he))
    have e (c : ℕ) := sum_compOf (M := M) hv fun i =>
      (tagT (s == 1) (5 + e.1) ((i + 1) * 2 ^ (11 + 4 * e.1)) c : State (Lau M))
    simp only [← e]
    rw [staV_sumC, lift_list, cut_list]
    refine congrArg _ (List.map_congr_left fun e' he' => ?_)
    obtain ⟨h1, h2⟩ := mem_compOf hv e' he'
    rw [shift_eq, Nat.succ_eq_add_one e'.1]
    exact staV_tagS hs (by omega) hg h2 _ (fun c hc hb => (hc.tag hq h1 hb).2) ha
  have h3 : lift (vecT (s == 1) v (dotsV M d)) (staV M a) = lift (fun c => (v.map fun e =>
        (e.2 : Lau M) • (newT (s == 1) e.1 c : State (Lau M))).sum) (staV M a) +
      lift (fun c => ∑ j ∈ range 5, cutT (s == 1) j (dotsV M d j) c) (staV M a) +
      lift (fun c => ∑ q ∈ range 6, (v.map fun e => (e.2 : Lau M) •
        (tagT (s == 1) (5 + q) ((e.1 + 1) * 2 ^ (11 + 4 * q)) c : State (Lau M))).sum)
          (staV M a) := by
    rw [← lift_add, ← lift_add]
    rfl
  rw [vecm_eq, staV_mergeE, staV_mergeE, h1, h2, staV_dotE hs hg hd ha, h3, map_add, map_add]

/-- The product with a unit vector keeps the open indices. -/
theorem okE_vecm {s g : ℕ} (hs : s < 2) (hg : g < 15) {v : List (ℕ × ℤ)} (hv : UnitVec v)
    {d : Dots} (hd : OkDots d) {op : Comp} (hop : Lists op O) (ha : OkE O (· ≤ M) l a) :
    OkE O (fun _ => True) l
      (vecm M bitTable gradeTable parityTable s g (.mk (compOf v) d) op a) := by
  rw [vecm_eq, cif_beq]
  refine okE_mergeE (fun _ => trivial) (okE_mergeE (fun _ => trivial) ?_ (okE_dotE hs hg hd ha))
    (okE_sumC (fun _ => trivial) fun e he => okE_sumC (fun _ => trivial) fun e' he' => ?_)
  · split_ifs with h0
    · trivial
    · refine okE_sumC (fun _ => trivial) fun e he => ?_
      obtain ⟨h1, _⟩ := mem_compOf hv e he
      have h2 := okE_newS (n := e.2) hs (by omega : e.1 < 11) hg
        (fun c hc hb => (hc.new h1 hb).1) ha
      rwa [cif_beq, ite_eq_right h0] at h2
  · obtain ⟨h1, _⟩ := mem_compOf hv e' he'
    have hq : e.1 < 6 := hop.lt e.1 ((hop.mem e.1).mpr (List.mem_map_of_mem he))
    rw [shift_eq, Nat.succ_eq_add_one e'.1]
    exact okE_tagS hs (by omega) hg _ (fun c hc hb => (hc.tag hq h1 hb).1) ha

/-! ### A new index -/

/-- The three parts of the product with the matrix of a new index. -/
theorem openm_eq (s g q : ℕ) (op : Comp) :
    openm M bitTable gradeTable parityTable s g q op a = mergeE (mergeE
      (Bool.rec (motive := fun _ => El) (opS M bitTable gradeTable parityTable s (5 + q) 0
        (Nat.pred g) 0 (two (5 + q)) 0 a) .nil (Nat.beq g 0))
      (sum5 fun i => opS M bitTable gradeTable parityTable s i 1 (Nat.succ g) 0
        (Nat.shiftLeft (Nat.succ i) (11 + 4 * q)) (two i) a))
      (sumC (fun r _ => opS M bitTable gradeTable parityTable s (5 + r) 1 (Nat.succ g) 0
        (Nat.shiftLeft (8 + r) (11 + 4 * q) + Nat.shiftLeft (8 + q) (11 + 4 * r)) (two (5 + r)) a)
        op) := rfl

/-- **The product with the matrix of a new index.** -/
theorem staV_openm {s g q : ℕ} (hs : s < 2) (hg : g < 15) (hq : q < 6) (h0 : q ∉ O) {op : Comp}
    (hop : Lists op O) (ha : OkE O (· ≤ M) l a) :
    staV M (openm M bitTable gradeTable parityTable s g q op a) =
      cutS g (lift (openT (s == 1) q) (staV M a)) := by
  have h3 : lift (openT (s == 1) q) (staV M a) =
      lift (fun c => (-1 : Lau M) ^ 0 • (newT (s == 1) (5 + q) c : State (Lau M))) (staV M a) +
      ∑ i ∈ range 5, lift (fun c => (-1 : Lau M) ^ 0 •
        (tagT (s == 1) i ((i + 1) * 2 ^ (11 + 4 * q)) c : State (Lau M))) (staV M a) +
      ∑ r ∈ O, lift (fun c => (-1 : Lau M) ^ 0 • (tagT (s == 1) (5 + r)
        ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r)) c : State (Lau M)))
          (staV M a) := by
    rw [← lift_sum, ← lift_sum, ← lift_add, ← lift_add]
    refine lift_congr ha.mem fun c hc => ?_
    simp only [pow_zero, one_smul]
    rw [openT, sum_tag hop.lt (s == 1)
      (fun r => (8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r)) hc]
  rw [openm_eq, staV_mergeE, staV_mergeE, h3, map_add, map_add, cut_sum, cut_sum,
    staV_newS hs (by omega) hg (by omega) (fun c hc _ => (hc.opened hq h0).2.2) ha, staV_sum5,
    staV_sumC, ← hop.sum fun r => cutS g (lift (fun c => (-1 : Lau M) ^ 0 • (tagT (s == 1) (5 + r)
        ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r)) c : State (Lau M))) (staV M a))]
  congr 1
  · congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [shift_eq, Nat.succ_eq_add_one i]
    exact staV_tagS hs (by omega) hg (by omega) _ (fun c hc hb => (hc.genTag hq hi h0 hb).2) ha
  · refine congrArg _ (List.map_congr_left fun e he => ?_)
    have hr : e.1 < 6 := hop.lt e.1 ((hop.mem e.1).mpr (List.mem_map_of_mem he))
    rw [shift_eq, shift_eq]
    exact staV_tagS hs (by omega) hg (by omega) _ (fun c hc hb => (hc.pairTag hq hr h0 hb).2) ha

/-- The product with the matrix of a new index adds this index to the open indices of all codes. -/
theorem okE_openm {s g q : ℕ} (hs : s < 2) (hg : g < 15) (hq : q < 6) (h0 : q ∉ O) {op : Comp}
    (hop : Lists op O) (ha : OkE O (· ≤ M) l a) : OkE (insert q O) (fun _ => True) l
      (openm M bitTable gradeTable parityTable s g q op a) := by
  rw [openm_eq]
  refine okE_mergeE (fun _ => trivial) (okE_mergeE (fun _ => trivial)
    (okE_newS hs (by omega) hg (fun c hc _ => (hc.opened hq h0).2.1) ha)
    (okE_sum5 (fun _ => trivial) fun i hi => ?_)) (okE_sumC (fun _ => trivial) fun e he => ?_)
  · rw [shift_eq, Nat.succ_eq_add_one i]
    exact okE_tagS hs (by omega) hg _ (fun c hc hb => (hc.genTag hq hi h0 hb).1) ha
  · have hr : e.1 < 6 := hop.lt e.1 ((hop.mem e.1).mpr (List.mem_map_of_mem he))
    rw [shift_eq, shift_eq]
    exact okE_tagS hs (by omega) hg _ (fun c hc hb => (hc.pairTag hq hr h0 hb).1) ha

end

end QED.FourLoop.LineTrace.Kernel

end
