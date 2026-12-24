/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordContinuation
public import QED.ThreeLoopE.SetEI1H8Value
import Mathlib.Analysis.Analytic.Constructions

/-!
# Analyticity of the two sides of `H8.ValueGt` and `H8.ValueLt`: the common part

* `inVal_analyticAt`: the sum over the inputs of the units along an analytic path, if the letters
  are analytic letters (`AnLetter`) and the words in `s` are analytic.
* `anSep_inVal`: that sum is analytic in `s` and in `g`, for a family of kernels that belongs to
  letters `S g a`. The words of the inputs may only have the numbers of these kernels (`usOk`).
* `anSep_tabSum`: a sum `i1TabSum` is analytic in `s` and in `g`.
-/

@[expose] public section

open Filter Topology Set Real QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE.H8

theorem analyticAt_list_sum {α : Type*} {f : α → ℝ → ℝ} {y₀ : ℝ} (l : List α)
    (h : ∀ i ∈ l, AnalyticAt ℝ (f i) y₀) :
    AnalyticAt ℝ (fun y => (l.map fun i => f i y).sum) y₀ := by
  induction l with
  | nil => exact analyticAt_const
  | cons i l ih =>
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem analyticAt_list_prod {α : Type*} {f : α → ℝ → ℝ} {y₀ : ℝ} (l : List α)
    (h : ∀ i ∈ l, AnalyticAt ℝ (f i) y₀) :
    AnalyticAt ℝ (fun y => (l.map fun i => f i y).prod) y₀ := by
  induction l with
  | nil => exact analyticAt_const
  | cons i l ih =>
    exact (h i List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-! ### The letters of the words in the inputs -/

/-- The digits of a packed word are in the list. The first argument bounds their number. -/
def digitsIn (A : List ℕ) : ℕ → ℕ → Bool
  | 0, y => Nat.beq y 0
  | n + 1, y => Nat.beq y 0 || A.any (Nat.beq (y % 64)) && digitsIn A n (y / 64)

theorem digitsIn_mem {A : List ℕ} {n y : ℕ} (h : digitsIn A n y = true) :
    ∀ k ∈ keyWord y, k ∈ A := by
  induction n generalizing y with
  | zero => rw [Nat.eq_of_beq_eq_true h]; simp [keyWord]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [keyWord]
    · have h0 : Nat.beq y 0 = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; exact hy.ne'
      rw [digitsIn, h0, Bool.false_or, Bool.and_eq_true] at h
      rw [keyWord, Nat.digits_def' (by norm_num) hy]
      refine List.forall_mem_cons.2 ⟨?_, ih h.2⟩
      obtain ⟨a, ha, h1⟩ := List.any_eq_true.1 h.1
      exact Nat.eq_of_beq_eq_true h1 ▸ ha

/-- The words of the sum have letters in the list. -/
def sumOk (A : List ℕ) : MwordPacked.Sum → Bool
  | .nil => true
  | .cons key _ _ t => digitsIn A 4 (key % 16777216) && sumOk A t

/-- The words of all inputs have letters in the list. -/
def usOk (A : List ℕ) (us : UList) : Prop := ∀ u ∈ us, ∀ e ∈ u.2, sumOk A e.2.E = true

/-! ### The inputs -/

variable {W : Table} {y₀ : ℝ} {A : List ℕ}

theorem eval_analyticAt {Z : ℝ → List ℕ → ℝ} {R : ℝ → ℕ → ℝ}
    (hZ : ∀ v, (∀ k ∈ v, k ∈ A) → AnalyticAt ℝ (fun y => Z y v) y₀)
    (hR : ∀ i, AnalyticAt ℝ (fun y => R y i) y₀) (E : MwordPacked.Sum) (h : sumOk A E = true) :
    AnalyticAt ℝ (fun y => E.eval (keyVal (Z y) (R y))) y₀ := by
  induction E with
  | nil => exact analyticAt_const
  | cons key a b t ih =>
    rw [sumOk, Bool.and_eq_true] at h
    refine AnalyticAt.add (analyticAt_const.mul ((hZ _ (digitsIn_mem h.1)).mul ?_)) (ih h.2)
    exact analyticAt_list_prod _ fun i _ => hR i

/-- **The sum over the inputs along an analytic path.** -/
theorem inVal_analyticAt {us : UList} {σ γ : ℝ → ℝ} {Λ : ℝ → ℕ → ℝ} {Y : ℝ → List ℕ → ℝ}
    (hp : ∀ u ∈ us, AnalyticAt ℝ (fun y => u.1 (σ y) (γ y)) y₀)
    (hΛ : ∀ n, AnLetter (fun y => Λ y n) y₀)
    (hY : ∀ v, (∀ k ∈ v, k ∈ A) → AnalyticAt ℝ (fun y => Y y v) y₀) (hE : usOk A us) :
    AnalyticAt ℝ (fun y => inVal W us (Λ y) (Y y) (σ y) (γ y)) y₀ := by
  refine analyticAt_list_sum _ fun u hu => (hp u hu).mul ?_
  simp only [esVal, List.map_map]
  refine analyticAt_list_sum _ fun e he => analyticAt_const.mul ?_
  exact eval_analyticAt hY (fun i => mwordInf_analyticAt (c := fun n y => Λ y n) fun n _ => hΛ n) _
    (hE u hu e he)

/-- A family of letters `S g a` that are nonnegative analytic letters in `g`. -/
def LetOk (S : ℝ → ℕ → ℝ) : Prop := ∀ g > 0, ∀ a, 0 ≤ S g a ∧ AnLetter (S · a) g

/-- Every prefactor is analytic in each variable. -/
def PreOk (us : UList) : Prop := ∀ u ∈ us, AnSep u.1

/-- **The sum over the inputs is analytic in each variable.** The kernel with the number `ker a`
belongs to the letter `S g a`. -/
theorem anSep_inVal {us : UList} {c : ℕ → ℝ → ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ} {S : ℝ → ℕ → ℝ}
    {ker : ℕ → ℕ} {n : ℕ} (hp : PreOk us)
    (hc : ∀ s > 0, ∀ g > 0, ∀ i, AnLetter (c i · g) s ∧ AnLetter (c i s) g) (hS : LetOk S)
    (h0 : ∀ g > 0, ∀ a, (ker a).pred = 0 ↔ S g a = 0)
    (hK : ∀ g > 0, ∀ a t, K g (ker a).pred t = (t + S g a)⁻¹)
    (hE : usOk ((List.range n).map ker) us) :
    AnSep fun s g => inVal W us (fun i => c i s g) (kWord (K g) s) s g := by
  have key (v : List ℕ) (hv : ∀ k ∈ v, k ∈ (List.range n).map ker) :
      ∃ u : List ℕ, ∀ g > 0, ∀ s, kWord (K g) s v = mword (u.map (S g)) s := by
    have : ∃ u : List ℕ, u.map ker = v := by
      induction v with
      | nil => exact ⟨[], rfl⟩
      | cons k v ih =>
        obtain ⟨u, hu⟩ := ih fun j hj => hv j (List.mem_cons_of_mem _ hj)
        obtain ⟨a, -, ha⟩ := List.mem_map.1 (hv k List.mem_cons_self)
        exact ⟨a :: u, by rw [List.map_cons, hu, ha]⟩
    obtain ⟨u, rfl⟩ := this
    exact ⟨u, fun g hg s => WB2Conv.words_of_kernels (h0 g hg) (hK g hg) s u⟩
  refine ⟨fun s hs g hg => ?_, fun s hs g hg => ?_⟩
  · refine inVal_analyticAt (σ := id) (γ := fun _ => g) (fun u hu => (hp u hu).1 s hs g hg)
      (fun i => (hc s hs g hg i).1) (fun v hv => ?_) hE
    obtain ⟨u, hu⟩ := key v hv
    simp only [hu g hg]
    exact mword_analyticAt (List.forall_mem_map.2 fun a _ => (hS g hg a).1) hs
  · refine inVal_analyticAt (σ := fun _ => s) (γ := id) (fun u hu => (hp u hu).2 s hs g hg)
      (fun i => (hc s hs g hg i).2) (fun v hv => ?_) hE
    obtain ⟨u, hu⟩ := key v hv
    have h1 := mword_param_analyticAt (L := u.map fun a g => S g a) (t := fun _ => s)
      (List.forall_mem_map.2 fun a _ => (hS g hg a).2) analyticAt_const hs
    refine h1.congr ?_
    filter_upwards [lt_mem_nhds hg] with x hx
    simp [hu x hx, Function.comp_def]

/-! ### The tables -/

/-- **A sum `i1TabSum` is analytic in each variable.** -/
theorem anSep_tabSum {S : ℝ → ℕ → ℝ} {G : ℕ → ℝ} (hS : LetOk S) (hG : ∀ a, 0 ≤ G a)
    (T : List I1TabTerm) : AnSep fun s g => i1TabSum (S g) G T s g := by
  refine ⟨fun s hs g hg => ?_, fun s hs g hg => ?_⟩
  · refine analyticAt_list_sum _ fun c _ => (analyticAt_const.mul ?_).mul analyticAt_const
    exact mword_analyticAt (List.forall_mem_map.2 fun a _ => (hS g hg a).1) hs
  · refine analyticAt_list_sum _ fun c _ => (analyticAt_const.mul ?_).mul
      (mword_analyticAt (List.forall_mem_map.2 fun a _ => hG a) hg)
    have h1 := mword_param_analyticAt (L := c.2.2.2.1.map fun a g => S g a) (t := fun _ => s)
      (List.forall_mem_map.2 fun a _ => (hS g hg a).2) analyticAt_const hs
    simpa [Function.comp_def] using h1

variable {F G : ℝ → ℝ → ℝ}

theorem AnSep.mul (hF : AnSep F) (hG : AnSep G) : AnSep fun s g => F s g * G s g :=
  ⟨fun s hs g hg => (hF.1 s hs g hg).mul (hG.1 s hs g hg),
    fun s hs g hg => (hF.2 s hs g hg).mul (hG.2 s hs g hg)⟩

theorem AnSep.add (hF : AnSep F) (hG : AnSep G) : AnSep fun s g => F s g + G s g :=
  ⟨fun s hs g hg => (hF.1 s hs g hg).add (hG.1 s hs g hg),
    fun s hs g hg => (hF.2 s hs g hg).add (hG.2 s hs g hg)⟩

/-- A rational function with positive denominator is analytic in each variable. -/
macro "anSep_ratio" : tactic =>
  `(tactic| (refine ⟨fun s hs g hg => ?_, fun s hs g hg => ?_⟩ <;>
      fun_prop (disch := positivity)))

end QED.ThreeLoopE.H8

end
