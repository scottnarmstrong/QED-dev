/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monomials with integer exponent vectors

Family-independent bookkeeping for majorants. A monomial `ovMon e L` is `exp (∑ eᵢ Lᵢ)`, where `L`
is a list of (scaled) logarithms of positive quantities. A gate is an exponent vector `g` with
`ovDot g L` bounded below; multiplying by a nonnegative combination of gates loses a constant
only. `OvLe S L f P` says that `f` is bounded on `S`, up to a constant, by the sum of the
monomials in the list `P`.
-/

public section

namespace QED.ThreeLoopE.SetEOv

/-- Sum of two exponent vectors; the shorter one is filled up with zeros. -/
@[expose] def ovAdd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => Int.add a b :: ovAdd as bs

/-- Multiple of an exponent vector. -/
@[expose] def ovSmul (n : ℤ) (a : List ℤ) : List ℤ := a.map (Int.mul n)

/-- The pairing with a list of real numbers. -/
@[expose] noncomputable def ovDot : List ℤ → List ℝ → ℝ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, l :: ls => a * l + ovDot as ls

/-- The monomial with exponent vector `e` in the exponentials of `L`. -/
@[expose] noncomputable def ovMon (e : List ℤ) (L : List ℝ) : ℝ := Real.exp (ovDot e L)

/-- The combination of the gates `G` with the coefficients `t`. -/
@[expose] def ovComb : List (List ℤ) → List ℕ → List ℤ
  | g :: G, t :: ts => bif Nat.beq t 0 then ovComb G ts
      else ovAdd (ovSmul (Int.ofNat t) g) (ovComb G ts)
  | _, _ => []

/-- Evaluate the entries of an exponent vector before it is used; this only helps the kernel. -/
@[expose] def ovForce {β : Type*} : List ℤ → (List ℤ → β) → β
  | [], k => k []
  | Int.ofNat 0 :: as, k => ovForce as fun r => k (0 :: r)
  | Int.ofNat (n + 1) :: as, k => ovForce as fun r => k (Int.ofNat (n + 1) :: r)
  | Int.negSucc 0 :: as, k => ovForce as fun r => k (Int.negSucc 0 :: r)
  | Int.negSucc (n + 1) :: as, k => ovForce as fun r => k (Int.negSucc (n + 1) :: r)

theorem ovForce_eq {β : Type*} : ∀ (l : List ℤ) (k : List ℤ → β), ovForce l k = k l
  | [], _ => rfl
  | Int.ofNat 0 :: as, _ => ovForce_eq as _
  | Int.ofNat (_ + 1) :: as, _ => ovForce_eq as _
  | Int.negSucc 0 :: as, _ => ovForce_eq as _
  | Int.negSucc (_ + 1) :: as, _ => ovForce_eq as _

/-- Evaluate a list of exponent vectors before it is used. -/
@[expose] def ovForceL {β : Type*} : List (List ℤ) → (List (List ℤ) → β) → β
  | [], k => k []
  | a :: as, k => ovForce a fun a' => ovForceL as fun r => k (a' :: r)

theorem ovForceL_eq {β : Type*} : ∀ (l : List (List ℤ)) (k : List (List ℤ) → β),
    ovForceL l k = k l
  | [], _ => rfl
  | a :: as, k => by rw [ovForceL, ovForce_eq, ovForceL_eq as]

theorem ovDot_add : ∀ (a b : List ℤ) (L : List ℝ), ovDot (ovAdd a b) L = ovDot a L + ovDot b L
  | [], b, L => by simp [ovAdd, ovDot]
  | a :: as, [], L => by simp [ovAdd, ovDot]
  | a :: as, b :: bs, [] => by simp [ovAdd, ovDot]
  | a :: as, b :: bs, l :: L => by
    have e : Int.add a b = a + b := rfl
    simp only [ovAdd, ovDot, ovDot_add as bs L, e]
    push_cast; ring

theorem ovDot_smul (n : ℤ) : ∀ (a : List ℤ) (L : List ℝ), ovDot (ovSmul n a) L = n * ovDot a L
  | [], L => by simp [ovSmul, ovDot]
  | a :: as, [] => by simp [ovSmul, ovDot]
  | a :: as, l :: L => by
    have h := ovDot_smul n as L
    have e : Int.mul n a = n * a := rfl
    simp only [ovSmul] at h
    simp only [ovSmul, List.map_cons, ovDot, h, e]
    push_cast; ring

theorem ovMon_pos (e : List ℤ) (L : List ℝ) : 0 < ovMon e L := Real.exp_pos _

theorem ovMon_add (a b : List ℤ) (L : List ℝ) : ovMon (ovAdd a b) L = ovMon a L * ovMon b L := by
  rw [ovMon, ovDot_add, Real.exp_add]; rfl

theorem ovDot_comb_ge {c : ℝ} (hc : 0 ≤ c) {L : List ℝ} : ∀ (G : List (List ℤ)) (t : List ℕ),
    (∀ g ∈ G, -c ≤ ovDot g L) → -(c * t.sum) ≤ ovDot (ovComb G t) L
  | [], t, _ => by
    have : (0 : ℝ) ≤ c * t.sum := by positivity
    simpa [ovComb, ovDot] using this
  | g :: G, [], _ => by simp [ovComb, ovDot]
  | g :: G, t :: ts, h => by
    have ih := ovDot_comb_ge hc G ts fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    have h1 := h g List.mem_cons_self
    have ht : (0 : ℝ) ≤ t := t.cast_nonneg
    rw [ovComb]
    cases hb : Nat.beq t 0 with
    | true =>
      have h0 : t = 0 := Nat.eq_of_beq_eq_true hb
      simpa [h0] using ih
    | false =>
      have e : ((Int.ofNat t : ℤ) : ℝ) = t := by simp
      simp only [Bool.cond_false, ovDot_add, ovDot_smul, e, List.sum_cons, Nat.cast_add]
      nlinarith [mul_le_mul_of_nonneg_left h1 ht]

/-- **Gates lose only a constant.** -/
theorem ovMon_le_comb {c : ℝ} (hc : 0 ≤ c) {L : List ℝ} {G : List (List ℤ)} (t : List ℕ)
    (h : ∀ g ∈ G, -c ≤ ovDot g L) (e : List ℤ) :
    ovMon e L ≤ Real.exp (c * t.sum) * ovMon (ovAdd e (ovComb G t)) L := by
  rw [ovMon, ovMon, ovDot_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [ovDot_comb_ge hc G t h])

/-! ### Bounds by a list of monomials -/

/-- The sum of the monomials of a list. -/
@[expose] noncomputable def ovSum (P : List (List ℤ)) (L : List ℝ) : ℝ :=
  (P.map fun e => ovMon e L).sum

theorem ovSum_nonneg (P : List (List ℤ)) (L : List ℝ) : 0 ≤ ovSum P L :=
  List.sum_nonneg fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    exact (ovMon_pos e L).le

theorem ovMon_le_sum {P : List (List ℤ)} {e : List ℤ} (h : e ∈ P) (L : List ℝ) :
    ovMon e L ≤ ovSum P L :=
  List.single_le_sum (fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    exact (ovMon_pos e L).le) _ (List.mem_map_of_mem h)

@[simp] theorem ovSum_cons (e : List ℤ) (P : List (List ℤ)) (L : List ℝ) :
    ovSum (e :: P) L = ovMon e L + ovSum P L := by simp [ovSum]

@[simp] theorem ovSum_nil (L : List ℝ) : ovSum [] L = 0 := by simp [ovSum]

variable {ι : Type*} {S : Set ι} {L : ι → List ℝ} {f f' : ι → ℝ} {P Q : List (List ℤ)}

/-- `f` is bounded on `S` by a constant times the sum of the monomials of `P`. -/
@[expose] def OvLe (S : Set ι) (L : ι → List ℝ) (f : ι → ℝ) (P : List (List ℤ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ S, f i ≤ C * ovSum P (L i)

theorem OvLe.mono (h : OvLe S L f P) (hf : ∀ i ∈ S, f' i ≤ f i) : OvLe S L f' P := by
  obtain ⟨C, hC, b⟩ := h
  exact ⟨C, hC, fun i hi => (hf i hi).trans (b i hi)⟩

theorem OvLe.const_mul (h : OvLe S L f P) {K : ℝ} (hK : 0 ≤ K) (hf : ∀ i ∈ S, f' i ≤ K * f i) :
    OvLe S L f' P := by
  obtain ⟨C, hC, b⟩ := h
  refine ⟨K * C, mul_nonneg hK hC, fun i hi => (hf i hi).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (b i hi) hK

theorem OvLe.add (h : OvLe S L f P) (h' : OvLe S L f' P) : OvLe S L (fun i => f i + f' i) P := by
  obtain ⟨C, hC, b⟩ := h
  obtain ⟨D, hD, b'⟩ := h'
  refine ⟨C + D, add_nonneg hC hD, fun i hi => ?_⟩
  rw [add_mul]
  exact add_le_add (b i hi) (b' i hi)

theorem OvLe.zero : OvLe S L (fun _ => 0) P := ⟨0, le_rfl, fun i _ => by simp⟩

/-- A finite sum of bounded terms is bounded. -/
theorem OvLe.sum {κ : Type*} (s : Finset κ) {F : κ → ι → ℝ} (h : ∀ k ∈ s, OvLe S L (F k) P) :
    OvLe S L (fun i => ∑ k ∈ s, F k i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OvLe.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- Each monomial of a list may be replaced. -/
theorem OvLe.trans (h : OvLe S L f P) (hP : ∀ e ∈ P, OvLe S L (fun i => ovMon e (L i)) Q) :
    OvLe S L f Q := by
  have key : OvLe S L (fun i => ovSum P (L i)) Q := by
    clear h
    induction P with
    | nil => simpa using OvLe.zero
    | cons e P ih =>
      simp only [ovSum_cons]
      exact (hP e List.mem_cons_self).add (ih fun e' h' => hP e' (List.mem_cons_of_mem _ h'))
  obtain ⟨C, hC, b⟩ := h
  exact key.const_mul hC b

/-- A monomial is bounded after multiplication by a combination of gates. -/
theorem OvLe.gate {c : ℝ} (hc : 0 ≤ c) {G : List (List ℤ)}
    (h : ∀ i ∈ S, ∀ g ∈ G, -c ≤ ovDot g (L i)) (t : List ℕ) {e : List ℤ}
    (hm : ovAdd e (ovComb G t) ∈ P) : OvLe S L (fun i => ovMon e (L i)) P :=
  ⟨Real.exp (c * t.sum), (Real.exp_pos _).le, fun i hi =>
    (ovMon_le_comb hc t (h i hi) e).trans
      (mul_le_mul_of_nonneg_left (ovMon_le_sum hm _) (Real.exp_pos _).le)⟩

end QED.ThreeLoopE.SetEOv
