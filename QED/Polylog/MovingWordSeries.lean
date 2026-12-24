/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordValue

/-!
# Series of words with the shuffle product

A series assigns a real coefficient to every word. The shuffle product makes the series a
commutative ring, and removing a first letter is a derivation. A series is determined by its
constant term and its derivatives. `Evals Y a r` says that `a` is a finite sum of words whose
value under the evaluation `Y` is `r`; this value depends on `a` only.
-/

@[expose] public section

open QED.Polylog.HPL

namespace QED.Polylog

/-- Series of words. -/
def WordSeries := List ℕ → ℝ

namespace WordSeries

/-- The shuffle product, by the derivation rule. -/
noncomputable def shuf : List ℕ → WordSeries → WordSeries → ℝ
  | [], a, b => a [] * b []
  | k :: v, a, b => shuf v (fun w => a (k :: w)) b + shuf v a fun w => b (k :: w)

noncomputable instance : AddCommGroup WordSeries := inferInstanceAs (AddCommGroup (List ℕ → ℝ))

noncomputable instance : Mul WordSeries := ⟨fun a b v => shuf v a b⟩

noncomputable instance : One WordSeries := ⟨fun v => if v = [] then 1 else 0⟩

/-- Removal of the first letter `k`. -/
def der (k : ℕ) (a : WordSeries) : WordSeries := fun v => a (k :: v)

@[ext] theorem ext {a b : WordSeries} (h : ∀ v, a v = b v) : a = b := funext h

theorem ext_der {a b : WordSeries} (h0 : a [] = b []) (h : ∀ k, der k a = der k b) : a = b := by
  ext v
  cases v with
  | nil => exact h0
  | cons k v => exact congrFun (h k) v

@[simp] theorem add_apply (a b : WordSeries) (v : List ℕ) : (a + b) v = a v + b v := rfl
@[simp] theorem zero_apply (v : List ℕ) : (0 : WordSeries) v = 0 := rfl
@[simp] theorem neg_apply (a : WordSeries) (v : List ℕ) : (-a) v = -a v := rfl
@[simp] theorem mul_nil (a b : WordSeries) : (a * b) [] = a [] * b [] := rfl
@[simp] theorem one_nil : (1 : WordSeries) [] = 1 := by
  change (if ([] : List ℕ) = [] then (1 : ℝ) else 0) = 1
  simp
@[simp] theorem der_add (k : ℕ) (a b : WordSeries) : der k (a + b) = der k a + der k b := rfl
@[simp] theorem der_zero (k : ℕ) : der k 0 = 0 := rfl
@[simp] theorem der_neg (k : ℕ) (a : WordSeries) : der k (-a) = -der k a := rfl
@[simp] theorem der_mul (k : ℕ) (a b : WordSeries) :
    der k (a * b) = der k a * b + a * der k b := rfl
@[simp] theorem der_one (k : ℕ) : der k 1 = 0 := by
  ext v
  change (if k :: v = [] then (1 : ℝ) else 0) = 0
  simp

theorem mul_cons (k : ℕ) (v : List ℕ) (a b : WordSeries) :
    (a * b) (k :: v) = (der k a * b) v + (a * der k b) v := rfl

theorem zero_mul_apply (v : List ℕ) : ∀ a : WordSeries, (0 * a) v = 0 := by
  induction v with
  | nil => simp
  | cons k v ih => intro a; rw [mul_cons, der_zero, ih, ih, add_zero]

theorem comm_apply (v : List ℕ) : ∀ a b : WordSeries, (a * b) v = (b * a) v := by
  induction v with
  | nil => intro a b; exact mul_comm _ _
  | cons k v ih => intro a b; rw [mul_cons, mul_cons, ih, ih a, add_comm]

theorem add_mul_apply (v : List ℕ) :
    ∀ a b c : WordSeries, ((a + b) * c) v = (a * c) v + (b * c) v := by
  induction v with
  | nil => intro a b c; exact add_mul _ _ _
  | cons k v ih => intro a b c; rw [mul_cons, der_add, ih, ih, mul_cons, mul_cons]; ring

theorem one_mul_apply (v : List ℕ) : ∀ a : WordSeries, (1 * a) v = a v := by
  induction v with
  | nil => simp
  | cons k v ih => intro a; rw [mul_cons, der_one, zero_mul_apply, ih, zero_add]; rfl

theorem assoc_apply (v : List ℕ) :
    ∀ a b c : WordSeries, (a * b * c) v = (a * (b * c)) v := by
  induction v with
  | nil => intro a b c; exact mul_assoc _ _ _
  | cons k v ih =>
    intro a b c
    rw [mul_cons, der_mul, add_mul_apply, mul_cons, der_mul, comm_apply v a (_ + _),
      add_mul_apply, comm_apply v _ a, comm_apply v _ a, ih, ih, ih]
    ring

noncomputable instance : CommRing WordSeries :=
  { (inferInstance : AddCommGroup WordSeries) with
    mul := (· * ·)
    one := 1
    zero_mul := fun a => ext fun v => zero_mul_apply v a
    mul_zero := fun a => ext fun v => by rw [comm_apply, zero_mul_apply]; rfl
    one_mul := fun a => ext fun v => one_mul_apply v a
    mul_one := fun a => ext fun v => by rw [comm_apply, one_mul_apply]
    mul_comm := fun a b => ext fun v => comm_apply v a b
    mul_assoc := fun a b c => ext fun v => assoc_apply v a b c
    right_distrib := fun a b c => ext fun v => add_mul_apply v a b c
    left_distrib := fun a b c => ext fun v => by
      rw [comm_apply, add_mul_apply, comm_apply v b, comm_apply v c]; rfl }

/-- Constant series. -/
noncomputable def const (r : ℝ) : WordSeries := fun v => if v = [] then r else 0

@[simp] theorem const_nil (r : ℝ) : const r [] = r := by simp [const]
@[simp] theorem der_const (k : ℕ) (r : ℝ) : der k (const r) = 0 := by ext v; simp [der, const]

theorem const_mul_apply (r : ℝ) (a : WordSeries) (v : List ℕ) : (const r * a) v = r * a v := by
  induction v generalizing a with
  | nil => simp
  | cons k v ih =>
    have := ih (der k a)
    rw [show (const r * a) (k :: v) = (der k (const r) * a) v + (const r * der k a) v from rfl,
      der_const, zero_mul, this]
    simp [der]

theorem const_one : const 1 = 1 := rfl
theorem const_zero : const 0 = 0 := by ext v; simp [const]
theorem const_add (r t : ℝ) : const (r + t) = const r + const t := by
  ext v; by_cases h : v = [] <;> simp [const, h]
theorem const_mul (r t : ℝ) : const (r * t) = const r * const t := by
  ext v; rw [const_mul_apply]; by_cases h : v = [] <;> simp [const, h]

/-- A word as a series. -/
noncomputable def word (u : List ℕ) : WordSeries := fun v => if v = u then 1 else 0

theorem word_nil : word [] = 1 := rfl
@[simp] theorem word_cons_nil (k : ℕ) (u : List ℕ) : word (k :: u) [] = 0 := by simp [word]
theorem der_word_cons (j k : ℕ) (u : List ℕ) :
    der j (word (k :: u)) = if j = k then word u else 0 := by
  ext v
  by_cases h : j = k <;> simp [der, word, h]

theorem word_mul (u v : List ℕ) : word u * word v = ((shuffle u v).map word).sum := by
  have hs (L : List (List ℕ)) (k j : ℕ) : der j ((L.map (k :: ·)).map word).sum =
      if j = k then (L.map word).sum else 0 := by
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons, List.sum_cons, der_add, ih, der_word_cons]
                     split_ifs <;> simp
  have h0 (L : List (List ℕ)) (k : ℕ) : ((L.map (k :: ·)).map word).sum [] = 0 := by
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons, List.sum_cons, add_apply, ih, word_cons_nil,
                       add_zero]
  induction u generalizing v with
  | nil => simp [word_nil]
  | cons a u ihu =>
    induction v with
    | nil => simp [word_nil]
    | cons b v ihv =>
      rw [shuffle_cons_cons, List.map_append, List.sum_append]
      refine ext_der (by rw [add_apply, h0, h0, mul_nil, word_cons_nil, zero_mul, add_zero])
        fun k => ?_
      rw [der_add, hs, hs, der_mul, der_word_cons, der_word_cons, ← ihu, ← ihv]
      split_ifs <;> simp

/-- `a` is a finite sum of words with value `r` under `Y`. -/
def Evals (Y : List ℕ → ℝ) (a : WordSeries) (r : ℝ) : Prop :=
  ∃ L : List (ℝ × List ℕ), a = (L.map fun p => const p.1 * word p.2).sum ∧
    r = (L.map fun p => p.1 * Y p.2).sum

/-- A letter in front of all words. -/
def pre (k : ℕ) (a : WordSeries) : WordSeries
  | [] => 0
  | j :: v => if j = k then a v else 0

@[simp] theorem pre_nil (k : ℕ) (a : WordSeries) : pre k a [] = 0 := rfl

theorem der_pre (j k : ℕ) (a : WordSeries) : der j (pre k a) = if j = k then a else 0 := by
  ext v; by_cases h : j = k <;> simp [der, pre, h]

theorem pre_add (k : ℕ) (a b : WordSeries) : pre k (a + b) = pre k a + pre k b := by
  refine ext_der (by simp) fun j => ?_
  simp only [der_add, der_pre]; split_ifs <;> simp

theorem pre_word (k : ℕ) (c : ℝ) (u : List ℕ) :
    pre k (const c * word u) = const c * word (k :: u) := by
  refine ext_der (by simp) fun j => ?_
  simp only [der_mul, der_pre, der_const, der_word_cons]; split_ifs <;> simp

variable {Y : List ℕ → ℝ} {a b : WordSeries} {r t : ℝ}

theorem Evals.unique (h : Evals Y a r) (h' : Evals Y a t) : r = t := by
  obtain ⟨L, rfl, rfl⟩ := h
  obtain ⟨M, e, rfl⟩ := h'
  have key (L : List (ℝ × List ℕ)) : ∃ f : List ℕ →₀ ℝ,
      (∀ v, (L.map fun p => const p.1 * word p.2).sum v = f v) ∧
      (L.map fun p => p.1 * Y p.2).sum = f.sum fun u c => c * Y u := by
    induction L with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons p L ih =>
      obtain ⟨f, h1, h2⟩ := ih
      refine ⟨Finsupp.single p.2 p.1 + f, fun v => ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, add_apply, h1, const_mul_apply, Finsupp.add_apply,
          Finsupp.single_apply]
        by_cases h : v = p.2 <;> simp [word, h, eq_comm]
      · rw [List.map_cons, List.sum_cons, h2, Finsupp.sum_add_index' (by simp)
          (fun _ _ _ => add_mul _ _ _), Finsupp.sum_single_index (by simp)]
  obtain ⟨f, h1, h2⟩ := key L
  obtain ⟨g, h3, h4⟩ := key M
  rw [h2, h4, show f = g from Finsupp.ext fun v => by rw [← h1, ← h3, e]]

theorem Evals.zero : Evals Y 0 0 := ⟨[], by simp, by simp⟩

theorem Evals.add (h : Evals Y a r) (h' : Evals Y b t) : Evals Y (a + b) (r + t) := by
  obtain ⟨L, rfl, rfl⟩ := h
  obtain ⟨M, rfl, rfl⟩ := h'
  exact ⟨L ++ M, by simp, by simp⟩

theorem Evals.word (u : List ℕ) : Evals Y (word u) (Y u) :=
  ⟨[(1, u)], by simp [const_one], by simp⟩

theorem Evals.const_mul (c : ℝ) (h : Evals Y a r) : Evals Y (const c * a) (c * r) := by
  obtain ⟨L, rfl, rfl⟩ := h
  refine ⟨L.map fun p => (c * p.1, p.2), ?_, ?_⟩ <;> rw [← List.sum_map_mul_left] <;>
    simp [Function.comp_def, WordSeries.const_mul, mul_assoc]

theorem Evals.sum {ι : Type*} {f : ι → WordSeries} {g : ι → ℝ} (L : List ι)
    (h : ∀ i ∈ L, Evals Y (f i) (g i)) : Evals Y (L.map f).sum (L.map g).sum := by
  induction L with
  | nil => exact .zero
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem Evals.const (hY : Y [] = 1) (c : ℝ) : Evals Y (const c) c :=
  ⟨[(c, [])], by simp [word_nil], by simp [hY]⟩

theorem Evals.pre (k : ℕ) (h : Evals (fun u => Y (k :: u)) a r) : Evals Y (pre k a) r := by
  obtain ⟨L, rfl, rfl⟩ := h
  refine ⟨L.map fun p => (p.1, k :: p.2), ?_, by simp [Function.comp_def]⟩
  induction L with
  | nil => exact ext_der rfl fun j => by simp [der_pre]
  | cons p L ih => simp only [List.map_cons, List.sum_cons, pre_add, pre_word, ih]

theorem Evals.one (hY : MwordSum.Mult Y) : Evals Y 1 1 := by
  simpa [word_nil, hY.one] using Evals.word (Y := Y) []

theorem Evals.mul (hY : MwordSum.Mult Y) (h : Evals Y a r) (h' : Evals Y b t) :
    Evals Y (a * b) (r * t) := by
  have h1 (u : List ℕ) (h' : Evals Y b t) : Evals Y (WordSeries.word u * b) (Y u * t) := by
    obtain ⟨M, rfl, rfl⟩ := h'
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine .sum M fun p _ => ?_
    rw [mul_left_comm, mul_left_comm (Y u)]
    refine .const_mul _ ?_
    rw [word_mul, hY.mul]
    exact .sum _ fun w _ => .word w
  obtain ⟨L, rfl, rfl⟩ := h
  rw [← List.sum_map_mul_right, ← List.sum_map_mul_right]
  refine .sum L fun p _ => ?_
  rw [mul_assoc, mul_assoc]
  exact .const_mul _ (h1 _ h')

end WordSeries

end QED.Polylog

end
