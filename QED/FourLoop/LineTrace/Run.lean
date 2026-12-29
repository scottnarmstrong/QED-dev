/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Words

/-!
# Programs for traces along an open line

A program is a list of instructions. Each instruction computes one state from earlier states. The
same program runs on words: there the result is a sum of words, and nothing is multiplied out.

* `Ins`, `exec`, `step`, `run`: the instructions, on states over any commutative ring;
* `Term`, `Reg`, `wexec`, `wstep`, `wrun`: the same instructions on sums of words, with the open
  indices, the number of letters that may still follow, and all side conditions;
* `Holds`: a state has the value of a sum of words, up to matrices that do not contribute;
* `holds_run`: **every program keeps this property**, whatever its order is.
-/

@[expose] public section

open Finset QED.FourLoop.TraceBlade QED.FourLoop.TraceBlade.Code
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace

/-! ### Programs on states -/

/-- The dimension, the scalar products of the generators, and the inverses of the lines. -/
structure Data (C : Type*) where
  /-- The dimension. -/
  dim : C
  /-- The scalar products of the generators. -/
  gram : ℕ → ℕ → C
  /-- The inverses of the denominators of the lines. -/
  inv : ℕ → C

/-- The instructions. The numbers `i`, `j` are the places of the states that are used, counted from
the last one. The side is `true` for the left, and blades with more than `g` factors are left
out. -/
inductive Ins
  /-- The product with `1 + v`. -/
  | vec (i : ℕ) (s : Bool) (g : ℕ) (v : List (ℕ × ℤ))
  /-- The product with the matrix of the new index `q`. -/
  | opn (i : ℕ) (s : Bool) (g q : ℕ)
  /-- The product with the matrix of the open index `q`, summed. -/
  | cls (i : ℕ) (s : Bool) (g q : ℕ)
  /-- The sum over the index `q` around the state. -/
  | dia (i g q : ℕ)
  /-- The product with a polynomial in the dimension. -/
  | lin (i : ℕ) (c : List ℤ)
  /-- A sum. -/
  | add (i j : ℕ)
  /-- The division by the line `j`. -/
  | div (i j : ℕ)
  /-- The index `p` gets the name `q`. -/
  | ren (i p q : ℕ)
  /-- The state is not needed any more. -/
  | drop (i : ℕ)
  deriving DecidableEq

/-- The value of a polynomial from its coefficients. -/
def polyAt {C : Type*} [CommRing C] (c : List ℤ) (x : C) : C :=
  c.foldr (fun (a : ℤ) (r : C) => (a : C) + x * r) 0

section Model

variable {C : Type*} [CommRing C] (Δ : Data C)

/-- The scalar products of a vector with the generators. -/
def Data.dots (v : List (ℕ × ℤ)) (j : ℕ) : C := (v.map fun e => (e.2 : C) * Δ.gram e.1 j).sum

/-- The state of an instruction. -/
noncomputable def exec (r : List (State C)) : Ins → State C
  | .vec i s g v => cutS g (r.getD i 0 + lift (vecT s v (Δ.dots v)) (r.getD i 0))
  | .opn i s g q => cutS g (lift (openT s q) (r.getD i 0))
  | .cls i s g q => cutS g (lift (closeT Δ.dim Δ.gram s q) (r.getD i 0))
  | .dia i g _ => cutS g (lift (aroundT Δ.dim) (r.getD i 0))
  | .lin i c => polyAt c Δ.dim • r.getD i 0
  | .add i j => r.getD i 0 + r.getD j 0
  | .div i j => Δ.inv j • r.getD i 0
  | .ren i p q => lift (moveT p q) (r.getD i 0)
  | .drop _ => 0

/-- One instruction on a list of states. -/
noncomputable def step (r : List (State C)) : Ins → List (State C)
  | .drop i => r.set i 0
  | a => exec Δ r a :: r

/-- **A program on states.** -/
noncomputable def run (l : List Ins) (r : List (State C)) : List (State C) := l.foldl (step Δ) r

end Model

/-! ### Programs on words -/

/-- A word with a coefficient: a product of polynomials in the dimension and of inverse lines. -/
structure Term where
  /-- The polynomials in the dimension. -/
  c : List (List ℤ)
  /-- The inverse lines. -/
  d : List ℕ
  /-- The indices that are summed. -/
  q : List ℕ
  /-- The letters. -/
  w : List Item
  deriving DecidableEq

/-- A sum of words with the same open indices. -/
structure Reg where
  /-- The open indices. -/
  o : List ℕ
  /-- The number of vectors that may still follow. -/
  lev : ℕ
  /-- The words. -/
  ws : List Term
  deriving DecidableEq

/-- The register of the state zero. -/
def Reg.zero : Reg := ⟨[], 0, []⟩

/-- The number of vectors that may follow after the blades with more than `g` factors are left
out. -/
def lim (g l : ℕ) : ℕ := if 11 ≤ g then l else min g l

/-- The name of an index in a word after its summation. The names below `4` are used once. The two
names of the open indices of the vertex factor are used again, so the sums get other names. -/
def Term.fresh (t : Term) (q : ℕ) : ℕ := if q < 4 then q else if 6 ∈ t.q then 7 else 6

/-- One instruction on sums of words, if its conditions are satisfied. -/
def wexec (r : List Reg) : Ins → Option Reg
  | .vec i s g v =>
    let a := r.getD i .zero
    if a.lev ≠ 0 ∧ (∀ e ∈ v, e.1 < 5) then
      some ⟨a.o, lim g (a.lev - 1), a.ws.map fun t => { t with w := push s (.line v) t.w }⟩
    else none
  | .opn i s g q =>
    let a := r.getD i .zero
    if a.lev ≠ 0 ∧ q < 6 ∧ q ∉ a.o ∧ ∀ t ∈ a.ws, q ∉ t.q then
      some ⟨q :: a.o, lim g (a.lev - 1), a.ws.map fun t => { t with w := push s (.idx q) t.w }⟩
    else none
  | .cls i s g q =>
    let a := r.getD i .zero
    if a.lev ≠ 0 ∧ q < 6 ∧ q ∈ a.o ∧ ∀ t ∈ a.ws, q ∉ t.q ∧ (t.fresh q = q ∨
        t.fresh q ∉ t.q ∧ t.fresh q ∉ indices (push s (.idx q) t.w)) then
      some ⟨a.o.filter (· ≠ q), lim g (a.lev - 1),
        a.ws.map fun t => { t with q := t.fresh q :: t.q
                                   w := (push s (.idx q) t.w).map (Item.rename q (t.fresh q)) }⟩
    else none
  | .dia i g q =>
    let a := r.getD i .zero
    if ∀ t ∈ a.ws, q ∉ t.q ∧ q ∉ indices t.w then
      some ⟨a.o, lim g a.lev, a.ws.map fun t =>
        { t with q := q :: t.q, w := push true (.idx q) (push false (.idx q) t.w) }⟩
    else none
  | .lin i c =>
    let a := r.getD i .zero
    some ⟨a.o, a.lev, a.ws.map fun t => { t with c := c :: t.c }⟩
  | .add i j =>
    let a := r.getD i .zero
    let b := r.getD j .zero
    if (∀ q ∈ a.o, q ∈ b.o) ∧ ∀ q ∈ b.o, q ∈ a.o then
      some ⟨a.o, min a.lev b.lev, a.ws ++ b.ws⟩
    else none
  | .div i j =>
    let a := r.getD i .zero
    some ⟨a.o, a.lev, a.ws.map fun t => { t with d := j :: t.d }⟩
  | .ren i p q =>
    let a := r.getD i .zero
    if ((p = 4 ∧ q = 5) ∨ (p = 5 ∧ q = 4)) ∧ p ∈ a.o ∧ q ∉ a.o ∧
        ∀ t ∈ a.ws, p ∉ t.q ∧ q ∉ t.q then
      some ⟨q :: a.o.filter (· ≠ p), a.lev,
        a.ws.map fun t => { t with w := t.w.map (Item.rename p q) }⟩
    else none
  | .drop _ => some .zero

/-- One instruction on a list of registers. -/
def wstep (r : List Reg) : Ins → Option (List Reg)
  | .drop i => some (r.set i .zero)
  | a => (wexec r a).map (· :: r)

/-- **A program on sums of words.** -/
def wrun : List Ins → List Reg → Option (List Reg)
  | [], r => some r
  | a :: l, r => (wstep r a).bind (wrun l)

/-! ### The states have the values of the words -/

section Holds

variable {R : Type*} [CommRing R] {D : ℕ} {A : Type*} [Ring A] [Algebra R A] (G : Gammas R A D)
  (ι : R) (P : ℕ → Fin D → R) (τ : A →ₗ[R] R)

/-- The coefficient of a term. -/
def Term.coeff {C : Type*} [CommRing C] (Δ : Data C) (t : Term) : C :=
  (t.c.map fun c => polyAt c Δ.dim).prod * (t.d.map Δ.inv).prod

/-- The matrix of a term. -/
def Term.val (Δ : Data R) (β : ℕ → Fin D) (t : Term) : A :=
  t.coeff Δ • sumOver t.q (wordVal G ι P t.w) β

variable [Invertible (2 : R)]

/-- A state has the value of the sum of words of a register. -/
structure Holds (Δ : Data R) (a : Reg) (S : State R) : Prop where
  mem : S ∈ Open R a.o.toFinset
  near : ∀ β, stateVal G ι P β S - (a.ws.map (Term.val G ι P Δ β)).sum ∈ Null G τ a.lev

variable {G ι P τ} {Δ : Data R}

/-- The state zero has the value of the register zero. -/
theorem holds_zero : Holds G ι P τ Δ .zero 0 :=
  ⟨zero_mem _, fun β => by simp only [Reg.zero, map_zero, List.map_nil, List.sum_nil, sub_zero,
    zero_mem]⟩

/-- A list of registers and a list of states. -/
abbrev AllHold (G : Gammas R A D) (ι : R) (P : ℕ → Fin D → R) (τ : A →ₗ[R] R) (Δ : Data R) :
    List Reg → List (State R) → Prop := List.Forall₂ (Holds G ι P τ Δ)

/-- If the registers and the states correspond, then so do those at any place `i`, with the register
zero and the state zero beyond the end. -/
theorem AllHold.getD {r : List Reg} {S : List (State R)} (h : AllHold G ι P τ Δ r S) (i : ℕ) :
    Holds G ι P τ Δ (r.getD i .zero) (S.getD i 0) := by
  induction h generalizing i with
  | nil => exact holds_zero
  | cons h _ ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih i

/-- Replacing the register and the state at one place by zero keeps the correspondence. -/
theorem AllHold.set {r : List Reg} {S : List (State R)} (h : AllHold G ι P τ Δ r S) (i : ℕ) :
    AllHold G ι P τ Δ (r.set i .zero) (S.set i 0) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h h' ih =>
    cases i with
    | zero => exact .cons holds_zero h'
    | succ i => exact .cons h (ih i)

/-- What is known about the matrices: an even number of directions, a cyclic trace, and the data
are the dimension and the scalar products. -/
structure Geometry (G : Gammas R A D) (ι : R) (P : ℕ → Fin D → R) (τ : A →ₗ[R] R) (Δ : Data R) :
    Prop where
  even : Even D
  cyc : ∀ x y, τ (x * y) = τ (y * x)
  unit : ι * ι = -1
  dim : Δ.dim = D
  gram : Δ.gram = fun i j => form R D (P i) (P j)

omit [Invertible (2 : R)] in
/-- The scalar products of a vector. -/
theorem Geometry.dots (h : Geometry G ι P τ Δ) (v : List (ℕ × ℤ)) (j : ℕ) :
    Δ.dots v j = form R D (vector P v) (P j) := by
  rw [Data.dots, h.gram]
  induction v with
  | nil => rw [List.map_nil, List.sum_nil, vector_nil, map_zero, LinearMap.zero_apply]
  | cons e v ih =>
    rw [List.map_cons, List.sum_cons, ih, vector_cons, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]

variable [IsDomain R] [CharZero R]

/-- Blades with more than `g` factors are left out. -/
theorem near_lim (h : Geometry G ι P τ Δ) (g : ℕ) {l : ℕ} {S : State R} {β : ℕ → Fin D} {x : A}
    (hS : stateVal G ι P β S - x ∈ Null G τ l) :
    stateVal G ι P β (cutS g S) - x ∈ Null G τ (lim g l) := by
  rw [lim]
  split_ifs with hg
  · rwa [cutS_of_le hg]
  · rw [← sub_add_sub_cancel _ (stateVal G ι P β S)]
    exact add_mem (null_mono (min_le_left _ _) (near_cutS h.even h.cyc g S))
      (null_mono (min_le_right _ _) hS)

/-- The product from one side is compatible with differences. -/
theorem sideMul_sub (s : Bool) (x y z : A) : sideMul s (x - y) z =
    sideMul s x z - sideMul s y z := by
  cases s
  · exact sub_mul x y z
  · exact mul_sub z x y

/-- The sum of the terms after the same operation on each word. -/
theorem sum_side_terms (s : Bool) (y : A) (ws : List Term) (f g : Term → A)
    (h : ∀ t ∈ ws, g t = sideMul s (f t) y) : (ws.map g).sum = sideMul s (ws.map f).sum y := by
  induction ws with
  | nil => cases s <;> simp [sideMul]
  | cons t ws ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, h t List.mem_cons_self,
      ih fun t ht => h t (List.mem_cons_of_mem _ ht)]
    cases s
    · exact (add_mul _ _ _).symm
    · exact (mul_add _ _ _).symm

/-- **One instruction.** -/
theorem holds_exec (h : Geometry G ι P τ Δ) {r : List Reg} {S : List (State R)}
    (hr : AllHold G ι P τ Δ r S) (a : Ins) {b : Reg} (hb : wexec r a = some b) :
    Holds G ι P τ Δ b (exec Δ S a) := by
  cases a with
  | vec i s g v =>
    obtain ⟨h1, h2⟩ := hr.getD i
    simp only [wexec] at hb
    split_ifs at hb with hc
    obtain ⟨hl, hv⟩ := hc
    obtain rfl := Option.some.inj hb
    refine ⟨fin_cut (add_mem h1 (fin_vec h1 s hv _)) g, fun β => near_lim h g ?_⟩
    have h3 := h2 β
    rw [show (r.getD i .zero).lev = (r.getD i .zero).lev - 1 + 1 by omega] at h3
    have h4 := add_mem (null_mono (Nat.le_succ _) h3) (null_side h.cyc s h3 (vector P v))
    rw [map_add, val_vec h1 s hv fun j _ => h.dots v j, List.map_map,
      sum_side_terms s (1 + G.slash (vector P v)) _ (Term.val G ι P Δ β)]
    · rw [sideMul_sub] at h4
      convert h4 using 1
      rw [sideMul_add]
      have h5 : ∀ x : A, sideMul s x 1 = x := fun x => by cases s <;> simp [sideMul]
      rw [h5]
      abel
    · intro t _
      rw [Function.comp_apply, Term.val, Term.val, sumOver_line, sideMul_smul]
      rfl
  | opn i s g q =>
    obtain ⟨h1, h2⟩ := hr.getD i
    simp only [wexec] at hb
    split_ifs at hb with hc
    obtain ⟨hl, hq, ho, hw⟩ := hc
    obtain rfl := Option.some.inj hb
    have ho : q ∉ (r.getD i .zero).o.toFinset := fun e => ho (List.mem_toFinset.mp e)
    refine ⟨?_, fun β => near_lim h g ?_⟩
    · rw [List.toFinset_cons]
      exact fin_cut (fin_open h1 s hq ho) g
    have h3 := h2 β
    rw [show (r.getD i .zero).lev = (r.getD i .zero).lev - 1 + 1 by omega] at h3
    have h4 := null_side h.cyc s h3 (unitV ι (β q))
    rw [val_open h.unit h1 s hq ho, List.map_map,
      sum_side_terms s (G.slash (unitV ι (β q))) _ (Term.val G ι P Δ β)]
    · rwa [sideMul_sub] at h4
    · intro t ht
      rw [Function.comp_apply, Term.val, Term.val, sumOver_idx s (hw t ht), sideMul_smul]
      rfl
  | cls i s g q =>
    obtain ⟨h1, h2⟩ := hr.getD i
    simp only [wexec] at hb
    split_ifs at hb with hc
    obtain ⟨hl, hq, ho, hw⟩ := hc
    obtain rfl := Option.some.inj hb
    have ho := List.mem_toFinset.mpr ho
    have he : ((r.getD i .zero).o.filter (· ≠ q)).toFinset =
        (r.getD i .zero).o.toFinset.erase q := by
      ext p
      simp [and_comm]
    refine ⟨?_, fun β => near_lim h g ?_⟩
    · rw [he]
      exact fin_cut (fin_close h1 _ _ s hq ho) g
    have h4 : ∑ a, sideMul s (stateVal G ι P (Function.update β q a) (S.getD i 0) -
        ((r.getD i .zero).ws.map (Term.val G ι P Δ (Function.update β q a))).sum)
          (G.slash (unitV ι a)) ∈ Null G τ ((r.getD i .zero).lev - 1) := by
      refine sum_mem fun a _ => null_side h.cyc s ?_ _
      rw [show (r.getD i .zero).lev - 1 + 1 = (r.getD i .zero).lev by omega]
      exact h2 _
    rw [h.dim, val_close h.unit h1 h.gram s hq ho, List.map_map]
    convert h4 using 1
    simp only [sideMul_sub, sum_sub_distrib]
    congr 1
    clear h4 h2
    revert hw
    induction (r.getD i .zero).ws with
    | nil => intro _; cases s <;> simp [sideMul]
    | cons t ws ih =>
      intro hw
      have e (x y z : A) : sideMul s (x + y) z = sideMul s x z + sideMul s y z := by
        cases s
        · exact add_mul x y z
        · exact mul_add z x y
      rw [List.map_cons, List.sum_cons, ih fun t ht => hw t (List.mem_cons_of_mem _ ht)]
      simp only [List.map_cons, List.sum_cons, e, sum_add_distrib]
      congr 1
      rw [Function.comp_apply, Term.val]
      simp only [Term.val, sideMul_smul]
      rw [sumOver_fresh (hw t List.mem_cons_self).1 (hw t List.mem_cons_self).2,
        sumOver_close s (hw t List.mem_cons_self).1, smul_sum]
      rfl
  | dia i g q =>
    obtain ⟨h1, h2⟩ := hr.getD i
    simp only [wexec] at hb
    split_ifs at hb with hw
    obtain rfl := Option.some.inj hb
    refine ⟨fin_cut (fin_around h1 _) g, fun β => near_lim h g ?_⟩
    have h4 := null_aroundV (ι := ι) h.cyc (h2 β)
    rw [h.dim, val_around h.unit, List.map_map]
    convert h4 using 1
    simp only [mul_sub, sub_mul, sum_sub_distrib]
    congr 1
    clear h4 h2
    revert hw
    induction (r.getD i .zero).ws with
    | nil => simp
    | cons t ws ih =>
      intro hw
      rw [List.map_cons, List.sum_cons, ih fun t ht => hw t (List.mem_cons_of_mem _ ht)]
      simp only [List.map_cons, List.sum_cons, mul_add, add_mul, sum_add_distrib]
      congr 1
      rw [Function.comp_apply, Term.val]
      simp only [Term.val, mul_smul_comm, smul_mul_assoc]
      rw [sumOver_around (hw t List.mem_cons_self).1 (hw t List.mem_cons_self).2, smul_sum]
      rfl
  | lin i c =>
    obtain ⟨h1, h2⟩ := hr.getD i
    obtain rfl := Option.some.inj hb
    refine ⟨Submodule.smul_mem _ _ h1, fun β => ?_⟩
    have h4 := (Null G τ (r.getD i .zero).lev).smul_mem (polyAt c Δ.dim) (h2 β)
    rw [exec, map_smul, List.map_map]
    rw [smul_sub, List.smul_sum, List.map_map] at h4
    convert h4 using 3
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, Term.val, Term.coeff, List.map_cons, List.prod_cons, smul_smul,
      mul_assoc]
  | add i j =>
    obtain ⟨h1, h2⟩ := hr.getD i
    obtain ⟨k1, k2⟩ := hr.getD j
    simp only [wexec] at hb
    split_ifs at hb with hc
    obtain rfl := Option.some.inj hb
    have he : (r.getD j .zero).o.toFinset = (r.getD i .zero).o.toFinset := by
      ext p
      simp only [List.mem_toFinset]
      exact ⟨hc.2 p, hc.1 p⟩
    refine ⟨add_mem h1 (he ▸ k1), fun β => ?_⟩
    rw [exec, map_add, List.map_append, List.sum_append, add_sub_add_comm]
    exact add_mem (null_mono (min_le_left _ _) (h2 β)) (null_mono (min_le_right _ _) (k2 β))
  | div i j =>
    obtain ⟨h1, h2⟩ := hr.getD i
    obtain rfl := Option.some.inj hb
    refine ⟨Submodule.smul_mem _ _ h1, fun β => ?_⟩
    have h4 := (Null G τ (r.getD i .zero).lev).smul_mem (Δ.inv j) (h2 β)
    rw [exec, map_smul, List.map_map]
    rw [smul_sub, List.smul_sum, List.map_map] at h4
    convert h4 using 3
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, Term.val, Term.coeff, List.map_cons, List.prod_cons, smul_smul]
    congr 1
    ring
  | ren i p q =>
    obtain ⟨h1, h2⟩ := hr.getD i
    simp only [wexec] at hb
    split_ifs at hb with hc
    obtain ⟨hpq, hp, hq, hw⟩ := hc
    obtain rfl := Option.some.inj hb
    have hp := List.mem_toFinset.mpr hp
    have hq : q ∉ (r.getD i .zero).o.toFinset := fun e => hq (List.mem_toFinset.mp e)
    have he : (q :: (r.getD i .zero).o.filter (· ≠ p)).toFinset =
        insert q ((r.getD i .zero).o.toFinset.erase p) := by
      ext x
      simp [and_comm]
    refine ⟨?_, fun β => ?_⟩
    · rw [he]
      exact fin_move h1 hpq hp hq
    · rw [exec, val_move h1 hpq hp hq, List.map_map]
      convert h2 (Function.update β p (β q)) using 3
      refine List.map_congr_left fun t ht => ?_
      simp only [Function.comp_apply, Term.val, Term.coeff,
        sumOver_rename (hw t ht).1 (hw t ht).2]
  | drop i =>
    obtain rfl := Option.some.inj hb
    exact holds_zero

/-- **Every program keeps the property**, whatever its order is. -/
theorem holds_run (h : Geometry G ι P τ Δ) (l : List Ins) {r r' : List Reg} {S : List (State R)}
    (hr : AllHold G ι P τ Δ r S) (hw : wrun l r = some r') :
    AllHold G ι P τ Δ r' (run Δ l S) := by
  induction l generalizing r S with
  | nil =>
    obtain rfl := Option.some.inj hw
    exact hr
  | cons a l ih =>
    rw [wrun] at hw
    obtain ⟨r1, h1, h2⟩ := Option.bind_eq_some_iff.mp hw
    refine ih (S := step Δ S a) ?_ h2
    have key (h1 : (wexec r a).map (· :: r) = some r1) :
        AllHold G ι P τ Δ r1 (exec Δ S a :: S) := by
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h1
      exact .cons (holds_exec h hr a hb) hr
    cases a with
    | drop i =>
      obtain rfl := Option.some.inj h1
      exact hr.set i
    | _ => exact key h1

end Holds

end QED.FourLoop.LineTrace

end
