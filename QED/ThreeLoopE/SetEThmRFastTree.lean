/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRChk
import Mathlib.Data.List.GetD

/-!
# A fast check of the tree

`treeF` is a version of `treeOK` in which forms and rays are single integers (bases `2 ^ 32` and
`2 ^ 256`) and cones are bit masks in a binary tree. A leaf is then one equation between integers.
`treeOK_of_treeF`: if the fast check succeeds, then so does `treeOK`.
The definitions use recursors, so that the kernel evaluates them quickly.
-/

@[expose] public section

namespace QED.ThreeLoopE.ThmR.Fast

/-! ### Definitions -/

/-- Apply `f` to an evaluated number. -/
noncomputable def ns {β : Type} (n : ℕ) (f : ℕ → β) : β :=
  Nat.rec (motive := fun _ => β) (f 0) (fun k _ => f (Nat.succ k)) n

/-- Apply `f` to an evaluated integer. -/
noncomputable def is {β : Type} (c : ℤ) (f : ℤ → β) : β :=
  Int.rec (motive := fun _ => β) (fun n => ns n fun n => f (.ofNat n))
    (fun n => ns n fun n => f (.negSucc n)) c

/-- A lookup table; the bits of the index are read from the lowest. -/
inductive LT (α : Type) where
  | nil
  | nd (a : α) (l r : LT α)
deriving DecidableEq

/-- The entries at even places. -/
def evens {α : Type} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: evens l

/-- The table of a list, with fuel. -/
def LT.ofN {α : Type} : ℕ → List α → LT α
  | f + 1, a :: l => .nd a (LT.ofN f (evens l)) (LT.ofN f (evens l.tail))
  | _, _ => .nil

/-- The table of a list. -/
def LT.of {α : Type} (l : List α) : LT α := LT.ofN l.length l

/-- The entry at a place, or `d`. -/
noncomputable def LT.get {α : Type} (d : α) (t : LT α) : ℕ → α :=
  LT.rec (motive := fun _ => ℕ → α) (fun _ => d) (fun a _ _ il ir n =>
    Nat.rec (motive := fun _ => α) a (fun m _ => Bool.rec (ir (Nat.div m 2)) (il (Nat.div m 2))
      (Nat.beq (Nat.mod m 2) 0)) n) t

/-- A list of digits as one integer. -/
def pk (B : ℤ) (l : List ℤ) : ℤ := l.foldr (fun a s => a + B * s) 0

/-- A set of numbers as a bit mask. -/
def mask (l : List ℕ) : ℕ := l.foldr (fun i s => s ||| 2 ^ i) 0

/-- All numbers of a list are in a mask. -/
noncomputable def inM (M : ℕ) (sx : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun i _ b => Bool.rec false b (Nat.beq (Nat.land (Nat.shiftRight M i) 1) 1)) sx

/-- A form in base `2 ^ 32`. -/
noncomputable def pf (h : List ℤ) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0 (fun a _ s => Int.add a (Int.mul 4294967296 s)) h

/-- Entries at most `256`. -/
noncomputable def small (h : List ℤ) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun a _ b => Bool.rec false b (Nat.ble (Int.natAbs a) 256)) h

/-- The packed form is at most `2 ^ 240`. -/
noncomputable def lowF (h : ℤ) : Bool := Nat.ble (Int.natAbs h) (2 ^ 240)

/-- The sum of the coefficients is at most `256`. -/
noncomputable def cs8 (c : List (ℕ × ℕ)) : Bool :=
  Nat.ble (List.rec (motive := fun _ => ℕ) 0 (fun p _ s => Nat.add p.2 s) c) 256

/-- A combination of packed forms. -/
noncomputable def cmb (path : List ℤ) (l : List (ℕ × ℕ)) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0
    (fun p _ s => Int.add (Int.mul (Int.ofNat p.2) (path.getD p.1 0)) s) l

/-- The packed matrix `∑ v ⊗ D`, added to `s`. -/
noncomputable def sumV (R : LT ℤ) (path : List ℤ) (sx : List ℕ) :
    List (List (ℕ × ℕ)) → ℤ → ℤ :=
  List.rec (motive := fun _ => List (List (ℕ × ℕ)) → ℤ → ℤ) (fun _ s => s) (fun i _ ih co s =>
    List.rec (motive := fun _ => ℤ) 0 (fun c co' _ => is (cmb path c) fun d =>
      is (Int.add (Int.mul (LT.get 0 R i) d) s) fun s => ih co' s) co) sx

/-- The packed identity matrix with `n` rows; the first one has its entry at the place `i`. -/
def idP : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, i => 4294967296 ^ i + 2 ^ 256 * idP n (i + 1)

/-- **The fast check of the tree.** -/
noncomputable def treeF (n : ℕ) (R : LT ℤ) (C : LT ℕ) (I : ℤ) (t : Tree) : List ℤ → Bool :=
  Tree.rec (motive := fun _ => List ℤ → Bool) (fun c sx De co path =>
      Nat.ble 1 De && Nat.ble De 2147483648 && Nat.beq sx.length n && Nat.beq co.length n &&
        co.all cs8 && inM (LT.get 0 C c) sx &&
        is (sumV R path sx co 0) fun s => decide (s = Int.mul (Int.ofNat De) I))
    (fun h _ _ a b path => small h && is (pf h) fun h =>
      lowF h && a (h :: path) && is (Int.neg h) fun g => b (g :: path)) t

/-- The conditions that do not depend on the tree. -/
def sideF (n : ℕ) (vs : List (List ℤ)) (I : ℤ) : Bool :=
  decide (1 ≤ n) && decide (n ≤ 8) && decide (I = idP n 0) &&
    vs.all fun v => decide (v.length ≤ n) && v.all fun a => decide (|a| ≤ 8)

/-! ### Lookup -/

theorem ns_eq {β : Type} (n : ℕ) (f : ℕ → β) : ns n f = f n := by cases n <;> rfl

theorem is_eq {β : Type} (c : ℤ) (f : ℤ → β) : is c f = f c := by
  cases c with
  | ofNat n => exact ns_eq n fun n => f (.ofNat n)
  | negSucc n => exact ns_eq n fun n => f (.negSucc n)

theorem rec_and (a b : Bool) : Bool.rec (motive := fun _ => Bool) false b a = (a && b) := by
  cases a <;> rfl

theorem getD_evens {α : Type} (d : α) : ∀ (l : List α) (i : ℕ),
    (evens l).getD i d = l.getD (2 * i) d
  | [], i => by simp [evens]
  | [a], 0 => rfl
  | [a], i + 1 => by simp [evens, Nat.mul_succ]
  | a :: b :: l, 0 => rfl
  | a :: b :: l, i + 1 => by
    simpa [evens, Nat.mul_succ] using getD_evens d l i

theorem length_evens {α : Type} : ∀ l : List α, (evens l).length ≤ l.length
  | [] => le_rfl
  | [a] => le_rfl
  | a :: b :: l => by have := length_evens l; simp only [evens, List.length_cons]; omega

theorem LT.get_ofN {α : Type} (d : α) : ∀ (f : ℕ) (l : List α) (i : ℕ), l.length ≤ f →
    LT.get d (LT.ofN f l) i = l.getD i d
  | 0, l, i, h => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; rfl
  | f + 1, [], i, _ => rfl
  | f + 1, a :: l, 0, _ => rfl
  | f + 1, a :: l, i + 1, h => by
    have h1 : l.length ≤ f := by simpa using h
    have e : LT.get d (LT.ofN (f + 1) (a :: l)) (i + 1) = bif Nat.beq (i % 2) 0 then
        LT.get d (LT.ofN f (evens l)) (i / 2) else LT.get d (LT.ofN f (evens l.tail)) (i / 2) := by
      change Bool.rec (motive := fun _ => α) _ _ (Nat.beq (i % 2) 0) = _
      cases Nat.beq (i % 2) 0 <;> rfl
    rw [e, LT.get_ofN d f _ _ ((length_evens l).trans h1),
      LT.get_ofN d f _ _ ((length_evens _).trans (by simp; omega)), getD_evens, getD_evens]
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
    · have : 2 * (i / 2) = i := by omega
      simp [h2, this]
    · have : 2 * (i / 2) + 1 = i := by omega
      cases l with
      | nil => simp
      | cons b l => rw [← this]; simp [show (2 * (i / 2) + 1) % 2 = 1 by omega,
        show (2 * (i / 2) + 1) / 2 = i / 2 by omega]

/-- **Lookup in the table of a list.** -/
theorem LT.get_of {α : Type} (d : α) (l : List α) (i : ℕ) :
    LT.get d (LT.of l) i = l.getD i d := LT.get_ofN d _ _ _ le_rfl

theorem testBit_mask (i : ℕ) : ∀ l : List ℕ, (mask l).testBit i = l.contains i
  | [] => by simp [mask]
  | a :: l => by
    have := testBit_mask i l
    simp only [mask, List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow] at this ⊢
    rw [this, List.contains_cons, Bool.or_comm]
    congr 1
    simp [eq_comm, Bool.beq_eq_decide_eq]

theorem inM_iff (M : ℕ) : ∀ sx : List ℕ, inM M sx = true ↔ ∀ i ∈ sx, M.testBit i = true
  | [] => by simp [inM]
  | i :: sx => by
    have e : inM M (i :: sx) = (Nat.beq (Nat.land (Nat.shiftRight M i) 1) 1 && inM M sx) :=
      rec_and _ _
    have e2 : Nat.beq (Nat.land (Nat.shiftRight M i) 1) 1 = M.testBit i := by
      change ((M >>> i) &&& 1 == 1) = _
      rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one (M >>> i) with h | h <;> simp [h]
    rw [e, e2, Bool.and_eq_true, inM_iff M sx, List.forall_mem_cons]

/-! ### Packed sums -/

/-- The base for forms. -/
local notation "B₀" => (4294967296 : ℤ)

theorem pf_eq (h : List ℤ) : pf h = pk B₀ h := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (fun s => a + B₀ * s) ih

theorem pk_cadd (B : ℤ) (a b : List ℤ) : pk B (cadd a b) = pk B a + pk B b := by
  induction a, b using cadd.induct <;> simp_all [cadd, pk]
  ring

theorem pk_mul (B c : ℤ) (a : List ℤ) : pk B (a.map fun x => c * x) = c * pk B a := by
  induction a <;> simp_all [pk]
  ring

/-- Entries at most `K`, packed form at most `K 2 ^ 232`. -/
def Bd (K : ℤ) (l : List ℤ) : Prop := (∀ x ∈ l, |x| ≤ K) ∧ |pk B₀ l| ≤ K * 2 ^ 232

theorem Bd.nonneg {K : ℤ} {l : List ℤ} (h : Bd K l) : 0 ≤ K := by
  have := (abs_nonneg _).trans h.2; omega

theorem Bd.mono {K J : ℤ} {l : List ℤ} (h : Bd K l) (hJ : K ≤ J) : Bd J l :=
  ⟨fun x hx => (h.1 x hx).trans hJ, h.2.trans (by omega)⟩

theorem Bd.nil : Bd 0 [] := ⟨by simp, by simp [pk]⟩

theorem abs_cadd {K J : ℤ} (hK : 0 ≤ K) (hJ : 0 ≤ J) (a b : List ℤ) (ha : ∀ x ∈ a, |x| ≤ K)
    (hb : ∀ x ∈ b, |x| ≤ J) : ∀ x ∈ cadd a b, |x| ≤ K + J := by
  induction a, b using cadd.induct with
  | case1 a m b v ih =>
    simp only [cadd, List.mem_cons, forall_eq_or_imp] at ha hb ⊢
    exact ⟨(abs_add_le _ _).trans (add_le_add ha.1 hb.1), ih ha.2 hb.2⟩
  | case2 v => exact fun x hx => (hb x (by simpa [cadd] using hx)).trans (by omega)
  | case3 m h =>
    have e : cadd m [] = m := by cases m <;> rfl
    exact fun x hx => (ha x (e ▸ hx)).trans (by omega)

theorem Bd.cadd {K J : ℤ} {a b : List ℤ} (ha : Bd K a) (hb : Bd J b) : Bd (K + J) (cadd a b) :=
  ⟨abs_cadd ha.nonneg hb.nonneg a b ha.1 hb.1, by
    rw [pk_cadd, add_mul]; exact (abs_add_le _ _).trans (add_le_add ha.2 hb.2)⟩

theorem Bd.mul {K c L : ℤ} {a : List ℤ} (ha : Bd K a) (hc : |c| ≤ L) :
    Bd (L * K) (a.map fun x => c * x) := by
  have hL := (abs_nonneg c).trans hc
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [abs_mul]; exact mul_le_mul hc (ha.1 y hy) (abs_nonneg _) hL
  · rw [pk_mul, abs_mul, mul_assoc]; exact mul_le_mul hc ha.2 (abs_nonneg _) hL

theorem small_iff (h : List ℤ) : small h = true ↔ ∀ x ∈ h, |x| ≤ 256 := by
  induction h with
  | nil => simp [small]
  | cons a h ih =>
    have e : small (a :: h) = (Nat.ble a.natAbs 256 && small h) := rec_and _ _
    rw [e, Bool.and_eq_true, ih, Nat.ble_eq, List.forall_mem_cons]
    exact and_congr_left' (by rw [Int.abs_eq_natAbs]; omega)

theorem bd_form {h : List ℤ} (h1 : small h = true) (h2 : lowF (pf h) = true) : Bd 256 h := by
  refine ⟨(small_iff h).1 h1, ?_⟩
  have := Nat.le_of_ble_eq_true h2
  rw [← pf_eq, Int.abs_eq_natAbs]; omega

/-! ### A leaf -/

theorem cmb_eq (path : List (List ℤ)) (c : List (ℕ × ℕ)) :
    cmb (path.map pf) c = pk B₀ (comb path c) := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    have e : (path.map pf).getD p.1 0 = pk B₀ (path.getD p.1 []) := by
      rw [← pf_eq]; exact List.getD_map _ [] pf
    change (p.2 : ℤ) * (path.map pf).getD p.1 0 + cmb (path.map pf) c = _
    rw [ih, e, ← pk_mul, ← pk_cadd]; rfl

theorem bd_comb {path : List (List ℤ)} (hp : ∀ h ∈ path, Bd 256 h) {c : List (ℕ × ℕ)}
    (hc : cs8 c = true) : Bd 65536 (comb path c) := by
  have key : ∀ c : List (ℕ × ℕ), Bd (((List.rec (motive := fun _ => ℕ) 0
      (fun p _ s => Nat.add p.2 s) c : ℕ) : ℤ) * 256) (comb path c) := by
    intro c
    induction c with
    | nil => simpa [comb] using Bd.nil
    | cons p c ih =>
      have h1 : Bd 256 (path.getD p.1 []) := by
        by_cases h : p.1 < path.length
        · rw [List.getD_eq_getElem _ _ h]; exact hp _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (by omega)]; exact Bd.nil.mono (by norm_num)
      refine ((h1.mul (c := p.2) (L := p.2) (by simp)).cadd ih).mono (le_of_eq ?_)
      rw [← add_mul, ← Nat.cast_add]; rfl
  have := Nat.le_of_ble_eq_true hc
  exact (key c).mono (by omega)

/-- The packed matrix. -/
def pM (M : List (List ℤ)) : ℤ := pk (2 ^ 256) (M.map (pk B₀))

theorem pM_nil (n : ℕ) : pM (List.replicate n []) = 0 := by
  induction n <;> simp_all [pM, pk, List.replicate_succ]

theorem addOuter_spec {K J : ℤ} {D : List ℤ} (hD : Bd K D) (v : List ℤ) (M : List (List ℤ))
    (hv : ∀ a ∈ v, |a| ≤ 8) (hl : v.length ≤ M.length) (hM : ∀ r ∈ M, Bd J r) :
    (addOuter v D M).length = M.length ∧ pM (addOuter v D M) = pk (2 ^ 256) v * pk B₀ D + pM M ∧
      ∀ r ∈ addOuter v D M, Bd (8 * K + J) r := by
  have hK := hD.nonneg
  induction v generalizing M with
  | nil => simpa [addOuter, pk] using fun r hr => (hM r hr).mono (by omega)
  | cons a v ih =>
    cases M with
    | nil => simp at hl
    | cons r M =>
      simp only [List.mem_cons, forall_eq_or_imp, List.length_cons, Nat.add_le_add_iff_right]
        at hv hl hM
      obtain ⟨i1, i2, i3⟩ := ih M hv.2 hl hM.2
      refine ⟨by simp [addOuter, i1], ?_, ?_⟩
      · simp only [pM, pk, addOuter, List.map_cons, List.foldr_cons] at i2 ⊢
        have h1 := pk_cadd B₀ (D.map fun x => a * x) r
        rw [pk_mul] at h1
        simp only [pk] at h1
        rw [i2, h1]; ring
      · simp only [addOuter, List.mem_cons, forall_eq_or_imp]
        exact ⟨(hD.mul hv.1).cadd hM.1, i3⟩

theorem sumV_spec {R' : LT ℤ} {vs : List (List ℤ)} {path : List (List ℤ)} {n : ℕ}
    (hR : ∀ i, LT.get 0 R' i = pk (2 ^ 256) (vs.getD i []))
    (hv : ∀ v ∈ vs, v.length ≤ n ∧ ∀ a ∈ v, |a| ≤ 8) (hp : ∀ h ∈ path, Bd 256 h) (sx : List ℕ)
    (co : List (List (ℕ × ℕ))) (hl : sx.length = co.length) (hc : ∀ c ∈ co, cs8 c = true) (s : ℤ) :
    let M := outer (sx.map fun i => vs.getD i []) (co.map (comb path)) (List.replicate n [])
    M.length = n ∧ sumV R' (path.map pf) sx co s = s + pM M ∧
      ∀ r ∈ M, Bd (524288 * sx.length) r := by
  induction sx generalizing co s with
  | nil => simpa [outer, sumV, pM_nil] using fun _ => Bd.nil
  | cons i sx ih =>
    cases co with
    | nil => simp at hl
    | cons c co =>
      simp only [List.mem_cons, forall_eq_or_imp, List.length_cons, Nat.add_right_cancel_iff]
        at hc hl
      obtain ⟨i1, i2, i3⟩ := ih co hl hc.2 (pk (2 ^ 256) (vs.getD i []) * pk B₀ (comb path c) + s)
      have h1 : (vs.getD i []).length ≤ n ∧ ∀ a ∈ vs.getD i [], |a| ≤ 8 := by
        by_cases h : i < vs.length
        · rw [List.getD_eq_getElem _ _ h]; exact hv _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (not_lt.1 h)]; simp
      obtain ⟨j1, j2, j3⟩ := addOuter_spec (bd_comb hp hc.1) _ _ h1.2 (h1.1.trans i1.ge) i3
      refine ⟨j1.trans i1, ?_, fun r hr => (j3 r hr).mono (by rw [List.length_cons]; push_cast; omega)⟩
      have e : sumV R' (path.map pf) (i :: sx) (c :: co) s = sumV R' (path.map pf) sx co
          (pk (2 ^ 256) (vs.getD i []) * pk B₀ (comb path c) + s) := by
        rw [← hR, ← cmb_eq]
        change is (cmb (path.map pf) c) (fun d => is (LT.get 0 R' i * d + s)
          fun s => sumV R' (path.map pf) sx co s) = _
        rw [is_eq, is_eq]
      rw [e, i2]
      simp only [List.map_cons, outer]
      rw [j2]; ring

/-- Digits below the base are determined by the packed sum. -/
theorem pk_eq_zero (l : List ℤ) (h : ∀ x ∈ l, |x| < B₀) (h0 : pk B₀ l = 0) : ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp, pk, List.foldr_cons] at h h0 ⊢
    have h1 := abs_lt.1 h.1
    have h2 : a = 0 := by omega
    exact ⟨h2, ih h.2 (by simp only [pk]; omega)⟩

/-- **A small matrix is determined by its packed sum.** -/
theorem isDiag_of_pM {De : ℕ} (hDe : De ≤ 2147483648) : ∀ (M : List (List ℤ)) (i : ℕ),
    i + M.length ≤ 8 → (∀ r ∈ M, Bd 4194304 r) → pM M = De * idP M.length i →
    isDiag De i M = true
  | [], _, _, _, _ => rfl
  | r :: M, i, hi, hM, h => by
    simp only [List.length_cons, List.mem_cons, forall_eq_or_imp] at hi hM h
    have e1 : pk B₀ (List.replicate i 0 ++ [-(De : ℤ)]) = -(De * B₀ ^ i) := by
      clear hi h
      induction i with
      | zero => simp [pk]
      | succ i ih => simp only [pk, List.replicate_succ, List.cons_append, List.foldr_cons] at ih ⊢
                     rw [ih]; ring
    have h1 : pM (r :: M) = pk B₀ r + 2 ^ 256 * pM M := rfl
    have h2 : (De : ℤ) * B₀ ^ i ≤ 2147483648 * B₀ ^ 7 :=
      mul_le_mul (by exact_mod_cast hDe) (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity) (by norm_num)
    have h3 : (0 : ℤ) ≤ De * B₀ ^ i := by positivity
    have h4 := abs_le.1 hM.1.2
    have h5 : pk B₀ r + 2 ^ 256 * pM M = De * B₀ ^ i + 2 ^ 256 * (De * idP M.length (i + 1)) := by
      rw [← h1, h, idP]; ring
    norm_num at h2 h4 h5
    have h6 : pM M = De * idP M.length (i + 1) := by omega
    have h7 : pk B₀ (cadd r (List.replicate i 0 ++ [-(De : ℤ)])) = 0 := by
      rw [pk_cadd, e1]; omega
    have h8 := abs_cadd (K := 4194304) (J := 2147483648) (by norm_num) (by norm_num) r
      (List.replicate i 0 ++ [-(De : ℤ)]) hM.1.1 (by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · rw [(List.mem_replicate.1 hx).2]; norm_num
        · rw [List.mem_singleton.1 hx, abs_neg, Nat.abs_cast]; exact_mod_cast hDe)
    have h9 := pk_eq_zero _ (fun x hx => (h8 x hx).trans_lt (by norm_num)) h7
    simp only [isDiag, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    exact ⟨h9, isDiag_of_pM hDe M (i + 1) (by omega) hM.2 h6⟩

/-! ### The tree -/

theorem leafOK_of_treeF {n : ℕ} {vs : List (List ℤ)} {cs : List (List ℕ)} {I : ℤ}
    (hs : sideF n vs I = true) {path : List (List ℤ)} (hp : ∀ h ∈ path, Bd 256 h) {c : ℕ}
    {sx : List ℕ} {De : ℕ} {co : List (List (ℕ × ℕ))}
    (h : treeF n (LT.of (vs.map (pk (2 ^ 256)))) (LT.of (cs.map mask)) I (.leaf c sx De co)
      (path.map pf) = true) : leafOK n vs cs path c sx De co = true := by
  simp only [treeF, is_eq, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.beq_eq,
    List.all_eq_true, inM_iff, LT.get_of] at h
  simp only [sideF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  obtain ⟨⟨⟨s1, s2⟩, rfl⟩, s4⟩ := hs
  have e1 : (cs.map mask).getD c 0 = mask (cs.getD c []) := List.getD_map _ [] mask
  have hR : ∀ i, LT.get 0 (LT.of (vs.map (pk (2 ^ 256)))) i = pk (2 ^ 256) (vs.getD i []) :=
    fun i => by rw [LT.get_of]; exact List.getD_map _ [] (pk (2 ^ 256))
  obtain ⟨m1, m2, m3⟩ := sumV_spec (path := path) hR s4 hp sx co (h3.trans h4.symm) h5 0
  rw [zero_add] at m2
  have hc : c < cs.length := by
    by_contra hc
    obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := sx) (by omega)
    have := h6 i hi
    rw [e1, List.getD_eq_default _ _ (not_lt.1 hc)] at this
    simp [mask] at this
  have hd := isDiag_of_pM h2 _ 0 (by rw [m1]; omega)
    (fun r hr => (m3 r hr).mono (by omega)) (by rw [m1, ← m2]; exact h7)
  simp only [leafOK, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true]
  exact ⟨⟨⟨⟨⟨by omega, h3⟩, h4⟩, fun i hi => by rw [← testBit_mask, ← e1]; exact h6 i hi⟩, hc⟩, hd⟩

/-- **The fast check of the tree is sound.** -/
theorem treeOK_of_treeF {n : ℕ} {vs : List (List ℤ)} {cs : List (List ℕ)} {I : ℤ} {R' : LT ℤ}
    {C' : LT ℕ} (hs : sideF n vs I = true) (hR : R' = LT.of (vs.map (pk (2 ^ 256))))
    (hC : C' = LT.of (cs.map mask)) {T : Tree} {path : List (List ℤ)}
    (hp : (path.all fun h => small h && lowF (pf h)) = true)
    (h : treeF n R' C' I T (path.map pf) = true) : treeOK n vs cs path T = true := by
  subst hR hC
  replace hp : ∀ h ∈ path, Bd 256 h := fun h hh => by
    have := List.all_eq_true.1 hp h hh
    rw [Bool.and_eq_true] at this
    exact bd_form this.1 this.2
  induction T generalizing path with
  | leaf c sx De co => exact leafOK_of_treeF hs hp h
  | node g p q ihp ihq =>
    change (small g && is (pf g) fun h => lowF h && treeF n _ _ I p (h :: path.map pf) &&
      is (Int.neg h) fun g => treeF n _ _ I q (g :: path.map pf)) = true at h
    simp only [is_eq, Bool.and_eq_true] at h
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
    have hg := bd_form h1 h2
    have e : Int.neg (pf g) = pf (g.map fun x => -x) := by
      have := pk_mul B₀ (-1) g
      simp only [neg_mul, one_mul] at this
      rw [pf_eq, pf_eq, this]; rfl
    have hg' : Bd 256 (g.map fun x => -x) := by
      simpa using hg.mul (c := -1) (L := 1) (by norm_num)
    rw [treeOK, Bool.and_eq_true]
    refine ⟨ihp (path := g :: path) h3 ?_, ihq (path := (g.map fun x => -x) :: path) ?_ ?_⟩
    · simpa using ⟨hg, hp⟩
    · rw [List.map_cons, ← e]; exact h4
    · simpa using ⟨hg', hp⟩

end QED.ThreeLoopE.ThmR.Fast
