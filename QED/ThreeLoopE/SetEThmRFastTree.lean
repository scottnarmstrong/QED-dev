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

/-- All entries have a property; a fast version of `List.all`. -/
noncomputable def allR {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun a _ b => Bool.rec (motive := fun _ => Bool) false b (f a)) l

/-- A lookup table; the bits of the index are read from the lowest. -/
inductive Tab (α : Type) where
  | nil
  | nd (a : α) (l r : Tab α)
deriving DecidableEq

/-- The entries at even places (`true`) or at odd places. -/
noncomputable def alt {α : Type} (l : List α) : Bool → List α :=
  List.rec (motive := fun _ => Bool → List α) (fun _ => [])
    (fun a _ ih b => Bool.rec (ih true) (a :: ih false) b) l

/-- The table of a list; the first list is the fuel. -/
noncomputable def Tab.ofL {α : Type} (f : List α) : List α → Tab α :=
  List.rec (motive := fun _ => List α → Tab α) (fun _ => .nil) (fun _ _ ih l =>
    List.rec (motive := fun _ => Tab α) .nil
      (fun a l _ => .nd a (ih (alt l true)) (ih (alt l false))) l) f

/-- The table of a list. -/
noncomputable def Tab.of {α : Type} (l : List α) : Tab α := Tab.ofL l l

/-- The entry at a place, or `d`. -/
noncomputable def Tab.get {α : Type} (d : α) (t : Tab α) : ℕ → α :=
  Tab.rec (motive := fun _ => ℕ → α) (fun _ => d) (fun a _ _ il ir n =>
    Nat.rec (motive := fun _ => α) a (fun m _ => Bool.rec (ir (Nat.div m 2)) (il (Nat.div m 2))
      (Nat.beq (Nat.mod m 2) 0)) n) t

/-- A list of digits as one integer. -/
def pk (B : ℤ) (l : List ℤ) : ℤ := l.foldr (fun a s => a + B * s) 0

/-- A set of numbers as a bit mask. -/
noncomputable def orS (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun i _ s => Nat.lor (Nat.shiftLeft 1 i) s) l

/-- All numbers of a list are in a mask. -/
noncomputable def inM (M : ℕ) (sx : List ℕ) : Bool :=
  allR (fun i => Nat.beq (Nat.land (Nat.shiftRight M i) 1) 1) sx

/-- A form in base `2 ^ 32`. -/
noncomputable def pf (h : List ℤ) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0 (fun a _ s => Int.add a (Int.mul 4294967296 s)) h

theorem getD_prop {α : Type} {p : α → Prop} {l : List α} {d : α} (h : ∀ x ∈ l, p x) (hd : p d)
    (i : ℕ) : p (l.getD i d) := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rwa [List.getD_eq_default _ _ (not_lt.1 hi)]

/-- Entries at most `256`. -/
noncomputable def small (h : List ℤ) : Bool := allR (fun a => Nat.ble (Int.natAbs a) 256) h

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
noncomputable def sumV (R : Tab ℤ) (path : List ℤ) (sx : List ℕ) :
    List (List (ℕ × ℕ)) → ℤ → ℤ :=
  List.rec (motive := fun _ => List (List (ℕ × ℕ)) → ℤ → ℤ) (fun _ s => s) (fun i _ ih co s =>
    List.rec (motive := fun _ => ℤ) 0 (fun c co' _ => is (cmb path c) fun d =>
      is (Int.add (Int.mul (Tab.get 0 R i) d) s) fun s => ih co' s) co) sx

/-- The packed identity matrix with `n` rows; the first one has its entry at the place `i`. -/
def idP : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, i => 4294967296 ^ i + 2 ^ 256 * idP n (i + 1)

/-- **The fast check of the tree.** -/
noncomputable def treeF (n : ℕ) (R : Tab ℤ) (C : Tab ℕ) (I : ℤ) (t : Tree) : List ℤ → Bool :=
  Tree.rec (motive := fun _ => List ℤ → Bool) (fun c sx De co path =>
      Nat.ble 1 De && Nat.ble De 2147483648 && Nat.beq sx.length n && Nat.beq co.length n &&
        allR cs8 co && inM (Tab.get 0 C c) sx &&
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

theorem allR_eq {α : Type} (f : α → Bool) (l : List α) : allR f l = l.all f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, ← ih]
    change Bool.rec (motive := fun _ => Bool) false (allR f l) (f a) = _
    cases f a <;> rfl

theorem alt_spec {α : Type} (d : α) (l : List α) :
    (∀ b, (alt l b).length ≤ l.length) ∧ ∀ i, (alt l true).getD i d = l.getD (2 * i) d ∧
      (alt l false).getD i d = l.getD (2 * i + 1) d := by
  induction l with
  | nil => exact ⟨fun _ => le_rfl, fun _ => ⟨rfl, rfl⟩⟩
  | cons a l ih =>
    refine ⟨fun b => ?_, fun i => ⟨?_, (ih.2 i).1⟩⟩
    · cases b
      · exact (ih.1 true).trans (Nat.le_succ _)
      · exact Nat.succ_le_succ (ih.1 false)
    · cases i with
      | zero => rfl
      | succ i => exact (ih.2 i).2

theorem Tab.get_ofL {α : Type} (d : α) : ∀ (f l : List α) (i : ℕ), l.length ≤ f.length →
    Tab.get d (Tab.ofL f l) i = l.getD i d
  | f, [], i, _ => by cases f <;> rfl
  | _ :: f, a :: l, 0, _ => rfl
  | c :: f, a :: l, i + 1, h => by
    have h1 : l.length ≤ f.length := Nat.le_of_succ_le_succ h
    obtain ⟨h2, h3⟩ := alt_spec d l
    change Bool.rec (motive := fun _ => α) (Tab.get d (Tab.ofL f (alt l false)) (i / 2))
      (Tab.get d (Tab.ofL f (alt l true)) (i / 2)) (Nat.beq (i % 2) 0) = l.getD i d
    rw [get_ofL d f _ _ ((h2 _).trans h1), get_ofL d f _ _ ((h2 _).trans h1), (h3 _).1, (h3 _).2]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h]
    · exact congrArg (l.getD · d) (by omega)
    · exact congrArg (l.getD · d) (by omega)

/-- **Lookup in the table of a list.** -/
theorem Tab.get_of {α : Type} (d : α) (l : List α) (i : ℕ) :
    Tab.get d (Tab.of l) i = l.getD i d := Tab.get_ofL d _ _ _ le_rfl

theorem testBit_orS (i : ℕ) : ∀ l : List ℕ, (orS l).testBit i = true ↔ i ∈ l
  | [] => by simp [orS]
  | a :: l => by
    change (1 <<< a ||| orS l).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, testBit_orS i l,
      decide_eq_true_eq, List.mem_cons, eq_comm]

theorem inM_iff (M : ℕ) (sx : List ℕ) : inM M sx = true ↔ ∀ i ∈ sx, M.testBit i = true := by
  have e : ∀ i, Nat.beq (Nat.land (Nat.shiftRight M i) 1) 1 = M.testBit i := fun i => by
    change ((M >>> i) &&& 1 == 1) = _
    rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (M >>> i) with h | h <;> simp [h]
  rw [inM, allR_eq, List.all_eq_true]; simp only [e]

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
def LBd (K : ℤ) (l : List ℤ) : Prop := (∀ x ∈ l, |x| ≤ K) ∧ |pk B₀ l| ≤ K * 2 ^ 232

theorem LBd.nonneg {K : ℤ} {l : List ℤ} (h : LBd K l) : 0 ≤ K := by
  have := (abs_nonneg _).trans h.2; omega

theorem LBd.mono {K J : ℤ} {l : List ℤ} (h : LBd K l) (hJ : K ≤ J) : LBd J l :=
  ⟨fun x hx => (h.1 x hx).trans hJ, h.2.trans (by omega)⟩

theorem LBd.nil : LBd 0 [] := ⟨by simp, by simp [pk]⟩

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

theorem LBd.cadd {K J : ℤ} {a b : List ℤ} (ha : LBd K a) (hb : LBd J b) : LBd (K + J) (cadd a b) :=
  ⟨abs_cadd ha.nonneg hb.nonneg a b ha.1 hb.1, by
    rw [pk_cadd, add_mul]; exact (abs_add_le _ _).trans (add_le_add ha.2 hb.2)⟩

theorem LBd.mul {K c L : ℤ} {a : List ℤ} (ha : LBd K a) (hc : |c| ≤ L) :
    LBd (L * K) (a.map fun x => c * x) := by
  have hL := (abs_nonneg c).trans hc
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [abs_mul]; exact mul_le_mul hc (ha.1 y hy) (abs_nonneg _) hL
  · rw [pk_mul, abs_mul, mul_assoc]; exact mul_le_mul hc ha.2 (abs_nonneg _) hL

theorem small_iff (h : List ℤ) : small h = true ↔ ∀ x ∈ h, |x| ≤ 256 := by
  rw [small, allR_eq, List.all_eq_true]
  exact forall₂_congr fun x _ => by rw [Nat.ble_eq, Int.abs_eq_natAbs]; omega

theorem bd_form {h : List ℤ} (h1 : small h = true) (h2 : lowF (pf h) = true) : LBd 256 h := by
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

theorem bd_comb {path : List (List ℤ)} (hp : ∀ h ∈ path, LBd 256 h) {c : List (ℕ × ℕ)}
    (hc : cs8 c = true) : LBd 65536 (comb path c) := by
  have key : ∀ c : List (ℕ × ℕ), LBd (((List.rec (motive := fun _ => ℕ) 0
      (fun p _ s => Nat.add p.2 s) c : ℕ) : ℤ) * 256) (comb path c) := by
    intro c
    induction c with
    | nil => simpa [comb] using LBd.nil
    | cons p c ih =>
      refine (((getD_prop hp (LBd.nil.mono (by norm_num)) p.1).mul (c := p.2) (L := p.2) (by simp)).cadd ih).mono (le_of_eq ?_)
      rw [← add_mul, ← Nat.cast_add]; rfl
  have := Nat.le_of_ble_eq_true hc
  exact (key c).mono (by omega)

/-- The packed matrix. -/
def pM (M : List (List ℤ)) : ℤ := pk (2 ^ 256) (M.map (pk B₀))

theorem pM_nil (n : ℕ) : pM (List.replicate n []) = 0 := by
  induction n <;> simp_all [pM, pk, List.replicate_succ]

theorem addOuter_spec {K J : ℤ} {D : List ℤ} (hD : LBd K D) (v : List ℤ) (M : List (List ℤ))
    (hv : ∀ a ∈ v, |a| ≤ 8) (hl : v.length ≤ M.length) (hM : ∀ r ∈ M, LBd J r) :
    (addOuter v D M).length = M.length ∧ pM (addOuter v D M) = pk (2 ^ 256) v * pk B₀ D + pM M ∧
      ∀ r ∈ addOuter v D M, LBd (8 * K + J) r := by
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

theorem sumV_spec {R' : Tab ℤ} {vs : List (List ℤ)} {path : List (List ℤ)} {n : ℕ}
    (hR : ∀ i, Tab.get 0 R' i = pk (2 ^ 256) (vs.getD i []))
    (hv : ∀ v ∈ vs, v.length ≤ n ∧ ∀ a ∈ v, |a| ≤ 8) (hp : ∀ h ∈ path, LBd 256 h) (sx : List ℕ)
    (co : List (List (ℕ × ℕ))) (hl : sx.length = co.length) (hc : ∀ c ∈ co, cs8 c = true) (s : ℤ) :
    let M := outer (sx.map fun i => vs.getD i []) (co.map (comb path)) (List.replicate n [])
    M.length = n ∧ sumV R' (path.map pf) sx co s = s + pM M ∧
      ∀ r ∈ M, LBd (524288 * sx.length) r := by
  induction sx generalizing co s with
  | nil => simpa [outer, sumV, pM_nil] using fun _ => LBd.nil
  | cons i sx ih =>
    cases co with
    | nil => simp at hl
    | cons c co =>
      simp only [List.mem_cons, forall_eq_or_imp, List.length_cons, Nat.add_right_cancel_iff]
        at hc hl
      obtain ⟨i1, i2, i3⟩ := ih co hl hc.2 (pk (2 ^ 256) (vs.getD i []) * pk B₀ (comb path c) + s)
      have h1 := getD_prop (d := []) hv (by simp) i
      obtain ⟨j1, j2, j3⟩ := addOuter_spec (bd_comb hp hc.1) _ _ h1.2 (h1.1.trans i1.ge) i3
      refine ⟨j1.trans i1, ?_, fun r hr => (j3 r hr).mono (by rw [List.length_cons]; push_cast; omega)⟩
      have e : sumV R' (path.map pf) (i :: sx) (c :: co) s = sumV R' (path.map pf) sx co
          (pk (2 ^ 256) (vs.getD i []) * pk B₀ (comb path c) + s) := by
        rw [← hR, ← cmb_eq]
        change is (cmb (path.map pf) c) (fun d => is (Tab.get 0 R' i * d + s)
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
    i + M.length ≤ 8 → (∀ r ∈ M, LBd 4194304 r) → pM M = De * idP M.length i →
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
    (hs : sideF n vs I = true) {path : List (List ℤ)} (hp : ∀ h ∈ path, LBd 256 h) {c : ℕ}
    {sx : List ℕ} {De : ℕ} {co : List (List (ℕ × ℕ))}
    (h : treeF n (Tab.of (vs.map (pk (2 ^ 256)))) (Tab.of (cs.map orS)) I (.leaf c sx De co)
      (path.map pf) = true) : leafOK n vs cs path c sx De co = true := by
  simp only [treeF, is_eq, allR_eq, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.beq_eq,
    List.all_eq_true, inM_iff, Tab.get_of] at h
  simp only [sideF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  obtain ⟨⟨⟨s1, s2⟩, rfl⟩, s4⟩ := hs
  have e1 : (cs.map orS).getD c 0 = orS (cs.getD c []) := List.getD_map _ [] orS
  have hR : ∀ i, Tab.get 0 (Tab.of (vs.map (pk (2 ^ 256)))) i = pk (2 ^ 256) (vs.getD i []) :=
    fun i => by rw [Tab.get_of]; exact List.getD_map _ [] (pk (2 ^ 256))
  obtain ⟨m1, m2, m3⟩ := sumV_spec (path := path) hR s4 hp sx co (h3.trans h4.symm) h5 0
  rw [zero_add] at m2
  have hc : c < cs.length := by
    by_contra hc
    obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := sx) (by omega)
    have := h6 i hi
    rw [e1, List.getD_eq_default _ _ (not_lt.1 hc)] at this
    simp [orS] at this
  have hd := isDiag_of_pM h2 _ 0 (by rw [m1]; omega)
    (fun r hr => (m3 r hr).mono (by omega)) (by rw [m1, ← m2]; exact h7)
  simp only [leafOK, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨⟨⟨⟨⟨by omega, h3⟩, h4⟩, fun i hi => ?_⟩, hc⟩, hd⟩
  rw [List.contains_iff_mem, ← testBit_orS, ← e1]; exact h6 i hi

/-- **The fast check of the tree is sound.** -/
theorem treeOK_of_treeF {n : ℕ} {vs : List (List ℤ)} {cs : List (List ℕ)} {I : ℤ} {R' : Tab ℤ}
    {C' : Tab ℕ} (hs : sideF n vs I = true) (hR : R' = Tab.of (vs.map (pk (2 ^ 256))))
    (hC : C' = Tab.of (cs.map orS)) {T : Tree} {path : List (List ℤ)}
    (hp : (path.all fun h => small h && lowF (pf h)) = true)
    (h : treeF n R' C' I T (path.map pf) = true) : treeOK n vs cs path T = true := by
  subst hR hC
  replace hp : ∀ h ∈ path, LBd 256 h := fun h hh => by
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
    have hg' : LBd 256 (g.map fun x => -x) := by
      simpa using hg.mul (c := -1) (L := 1) (by norm_num)
    rw [treeOK, Bool.and_eq_true]
    refine ⟨ihp (path := g :: path) h3 ?_, ihq (path := (g.map fun x => -x) :: path) ?_ ?_⟩
    · simpa using ⟨hg, hp⟩
    · rw [List.map_cons, ← e]; exact h4
    · simpa using ⟨hg', hp⟩

end QED.ThreeLoopE.ThmR.Fast
