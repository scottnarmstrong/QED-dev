/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Sound
public import QED.Algebra.RowCert.Template
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certificates by rows: the tests of the labels, and tables of relations

A label has `N` digits of 4 bits, the powers plus `6`, and above them the number of its family. The
digits from `Nl` on belong to numerators, whose powers are at most `0`.

* `seedOk`: the test of a seed. Its digits are between `1` and `13`, so that a shift by one leaves
  them between `0` and `14`. The digits at even and at odd places are tested separately, in fields
  of 8 bits.
* `zeroT`: the test for labels with the value zero.
* `Tab`: tables of relations, with a condition on the seed for each relation. For the system
  `Tab.sys` it is enough to prove the conditions for each relation (`Tab.fits`, `Tab.sound`).
-/

@[expose] public section

namespace QED.Algebra.RowCert

open Finset
open QED.Algebra.CompactCert (force force_eq rec_eq dgt dgt_lt rep rep_eq land_rep)

/-! ### Functions for the kernel -/

/-- A table of relations: at a leaf the condition on the seed and the terms of the relation at the
seed. The number of a relation is read from its lowest bit on. -/
inductive Tab where
  /-- No relation. -/
  | nil
  /-- A relation. -/
  | leaf (ok : Nat → Bool) (T : Nat → Terms)
  /-- The relations with an even and with an odd number. -/
  | nd (l r : Tab)

/-- The terms of the relation `o`. -/
noncomputable def Tab.terms (t : Tab) : Nat → Nat → Terms :=
  Tab.rec (motive := fun _ => Nat → Nat → Terms) (fun _ _ => .nil) (fun _ T _ => T)
    (fun _ _ il ir o => force (Nat.div o (nat_lit 2)) fun o' =>
      cif Nat.beq (Nat.mod o (nat_lit 2)) (nat_lit 0) then il o' else ir o') t

/-- The condition on the seed of the relation `o`. -/
noncomputable def Tab.cond (t : Tab) : Nat → Nat → Bool :=
  Tab.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false) (fun ok _ _ => ok)
    (fun _ _ il ir o => force (Nat.div o (nat_lit 2)) fun o' =>
      cif Nat.beq (Nat.mod o (nat_lit 2)) (nat_lit 0) then il o' else ir o') t

/-- **The system with a table of relations.** The function `zero` is the test for labels with the
value zero, and `U` is the constant of the shifts. -/
noncomputable def Tab.sys (t : Tab) (zero : Nat → Bool) (U : Nat) : Sys where
  T := t.terms
  ok := t.cond
  zero := zero
  U := U

/-- The element `o` of a list of lists. -/
def nthL (l : List (List Nat)) : Nat → List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun f _ ih o => Nat.rec (motive := fun _ => List Nat) f (fun o _ => ih o) o) l

/-- One of the masks has no bit in common with `m`. -/
def zeroS (zs : List Nat) (m : Nat) : Bool :=
  List.rec false (fun z _ ih => cif Nat.beq (Nat.land m z) (nat_lit 0) then true else ih) zs

/-- **The test for labels with the value zero.** The digits are raised by one with `u`, and `v`
selects the bits `8` and the family, which is above the bit `w`. The list `zs` has the masks of each
family. -/
def zeroT (zs : List (List Nat)) (u v w L : Nat) : Bool :=
  force (Nat.land (Nat.add L u) v) fun m => zeroS (nthL zs (Nat.shiftRight m w)) m

/-- The constants of the test of the seeds, for the digits at even and at odd places. -/
structure SeedC where
  /-- `15` in each field. -/
  f : Nat
  /-- `16` in each field. -/
  m : Nat
  /-- `2` in each field, or `9` for a numerator. -/
  hi : Nat
  /-- `15` in each field. -/
  f' : Nat
  /-- `16` in each field. -/
  m' : Nat
  /-- `2` in each field, or `9` for a numerator. -/
  hi' : Nat

/-- The sums with `hi` stay below `16` in each field, and the sums with `f` reach `16`. -/
def fieldsOk (f m hi x : Nat) : Bool :=
  Bool.and (Nat.beq (Nat.land m (Nat.add x hi)) (nat_lit 0))
    (Nat.beq (Nat.land m (Nat.add x f)) m)

/-- **The test of a seed** `κ` of the family `k`; `w` is the number of bits below the family. -/
def seedOk (c : SeedC) (w k κ : Nat) : Bool :=
  Bool.and (Nat.beq (Nat.shiftRight κ w) k)
    (Bool.and (fieldsOk c.f c.m c.hi (Nat.land c.f κ))
      (fieldsOk c.f' c.m' c.hi' (Nat.land c.f' (Nat.shiftRight κ (nat_lit 4)))))

/-- The number which is added to the digit `a` for its upper bound. -/
def raise (Nl a : Nat) : Nat := bif Nat.blt a Nl then 2 else 9

/-- The constants for `n` digits at even and `n'` digits at odd places. -/
def SeedC.make (Nl n n' : Nat) : SeedC where
  f := CompactCert.rep 8 n * 15
  m := CompactCert.rep 8 n * 16
  hi := ((List.range n).map fun i => raise Nl (2 * i) * 2 ^ (8 * i)).sum
  f' := CompactCert.rep 8 n' * 15
  m' := CompactCert.rep 8 n' * 16
  hi' := ((List.range n').map fun i => raise Nl (2 * i + 1) * 2 ^ (8 * i)).sum

/-! ### Labels -/

/-- The digits of a seed of the family `k`: between `1` and `13`, and at most `6` for numerators. -/
structure IsSeed (N Nl k κ : ℕ) : Prop where
  /-- The family. -/
  fam : κ / 16 ^ N = k
  /-- The digits. -/
  dig : ∀ a < N, 1 ≤ dgt κ a ∧ dgt κ a ≤ 13
  /-- The numerators. -/
  num : ∀ a < N, Nl ≤ a → dgt κ a ≤ 6

/-- A label of one of the families in `F`: the digits are at most `14`, and at most `6` for
numerators. -/
structure IsLab (N Nl : ℕ) (F : ℕ → Prop) (L : ℕ) : Prop where
  /-- The family. -/
  fam : F (L / 16 ^ N)
  /-- The digits. -/
  dig : ∀ a < N, dgt L a ≤ 14
  /-- The numerators. -/
  num : ∀ a < N, Nl ≤ a → dgt L a ≤ 6

/-! ### The test of the seeds -/

theorem field_div {g : ℕ → ℕ} (hg : ∀ i, g i < 256) : ∀ {n : ℕ} {j : ℕ}, j < n →
    (∑ i ∈ range n, g i * 2 ^ (8 * i)) / 2 ^ (8 * j) % 256 = g j := by
  have key : ∀ (n : ℕ) (g : ℕ → ℕ), (∀ i, g i < 256) → ∀ j < n,
      (∑ i ∈ range n, g i * 2 ^ (8 * i)) / 2 ^ (8 * j) % 256 = g j := by
    intro n
    induction n with
    | zero => intro g _ j hj; exact absurd hj j.not_lt_zero
    | succ n ih =>
      intro g hg j hj
      have e : ∑ i ∈ range (n + 1), g i * 2 ^ (8 * i) =
          g 0 + 256 * ∑ i ∈ range n, g (i + 1) * 2 ^ (8 * i) := by
        rw [sum_range_succ', mul_sum, add_comm, mul_zero, pow_zero, mul_one]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [mul_add, pow_add]
        ring
      have h0 := hg 0
      rw [e]
      cases j with
      | zero => rw [mul_zero, pow_zero, Nat.div_one]; omega
      | succ j =>
        have h1 := ih (fun i => g (i + 1)) (fun i => hg _) j (by omega)
        rw [mul_add, add_comm (8 * j), pow_add, ← Nat.div_div_eq_div_mul]
        have h2 : (g 0 + 256 * ∑ i ∈ range n, g (i + 1) * 2 ^ (8 * i)) / 2 ^ (8 * 1) =
          ∑ i ∈ range n, g (i + 1) * 2 ^ (8 * i) := by norm_num; omega
        rw [h2]
        exact h1
  exact fun {n j} hj => key n g hg j hj

/-- The bit `16` of a field. -/
theorem land16 {q g : ℕ} (h : q % 256 = g) (hg : g ≤ 30) : 16 &&& q = if 16 ≤ g then 16 else 0 := by
  have h1 : 16 &&& q = if q / 16 % 2 = 1 then 16 else 0 := by
    have e : q = q % 16 + 2 ^ 4 * (q / 16) := (Nat.mod_add_div q 16).symm
    have h3 := CompactCert.land_split (p := 4) (a := q % 16) (Nat.mod_lt _ (by norm_num)) (q / 16)
      16
    rw [← e] at h3
    rw [Nat.and_comm, h3, Nat.and_comm (q % 16)]
    have h4 : 16 &&& (q % 16) = 0 := by
      have : ∀ r < 16, 16 &&& r = 0 := by decide
      exact this _ (Nat.mod_lt _ (by norm_num))
    rw [h4, zero_add, show 16 / 2 ^ 4 = 1 by norm_num, Nat.and_one_is_mod]
    split_ifs <;> omega
  rw [h1]
  split_ifs <;> omega

/-- The test in fields of 8 bits. -/
theorem fieldsOk_sound {n : ℕ} {d r : ℕ → ℕ} (hd : ∀ i, d i ≤ 15) (hr : ∀ i, r i ≤ 15) {hi : ℕ}
    (hh : hi = ∑ i ∈ range n, r i * 2 ^ (8 * i))
    (h : fieldsOk (rep 8 n * 15) (rep 8 n * 16) hi (∑ i ∈ range n, d i * 2 ^ (8 * i)) = true) :
    ∀ i < n, 1 ≤ d i ∧ d i + r i ≤ 15 := by
  have h1 : ((rep 8 n * 16) &&& ((∑ i ∈ range n, d i * 2 ^ (8 * i)) + hi) = 0) ∧
      (rep 8 n * 16) &&& ((∑ i ∈ range n, d i * 2 ^ (8 * i)) + rep 8 n * 15) = rep 8 n * 16 := by
    simpa [fieldsOk] using h
  have h15 : rep 8 n * 15 = ∑ i ∈ range n, 15 * 2 ^ (8 * i) := by
    rw [rep_eq (by norm_num), sum_mul]; exact sum_congr rfl fun i _ => mul_comm _ _
  have h16 : rep 8 n * 16 = ∑ i ∈ range n, 16 * 2 ^ (8 * i) := by
    rw [rep_eq (by norm_num), sum_mul]; exact sum_congr rfl fun i _ => mul_comm _ _
  have key : ∀ s : ℕ → ℕ, (∀ i, s i ≤ 15) → (rep 8 n * 16) &&&
      ((∑ i ∈ range n, d i * 2 ^ (8 * i)) + ∑ i ∈ range n, s i * 2 ^ (8 * i)) =
        ∑ i ∈ range n, (if 16 ≤ d i + s i then 16 else 0) * 2 ^ (8 * i) := by
    intro s hs
    have e : (∑ i ∈ range n, d i * 2 ^ (8 * i)) + ∑ i ∈ range n, s i * 2 ^ (8 * i) =
        ∑ i ∈ range n, (d i + s i) * 2 ^ (8 * i) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => (add_mul _ _ _).symm
    rw [e, land_rep (by norm_num) (by norm_num)]
    refine sum_congr rfl fun i hi => ?_
    have b : ∀ i, d i + s i ≤ 30 := fun i => add_le_add (hd i) (hs i)
    rw [land16 (field_div (g := fun i => d i + s i) (fun i => (b i).trans_lt (by norm_num))
      (mem_range.1 hi)) (b i)]
  obtain ⟨h2, h3⟩ := h1
  rw [hh, key r hr, sum_eq_zero_iff] at h2
  rw [h15, key _ fun _ => le_rfl, h16] at h3
  have h4 := (sum_eq_sum_iff_of_le fun i _ => Nat.mul_le_mul_right _ (by split_ifs <;> omega)).1 h3
  intro i hi
  have a1 := h2 i (mem_range.2 hi)
  have a2 := h4 i (mem_range.2 hi)
  have hp : 0 < 2 ^ (8 * i) := pow_pos two_pos _
  constructor
  · by_contra h5
    rw [ite_eq_right (by omega), zero_mul] at a2
    omega
  · by_contra h5
    rw [ite_eq_left (by omega)] at a1
    omega

theorem even_fields (κ n : ℕ) :
    (rep 8 n * 15) &&& κ = ∑ i ∈ range n, dgt κ (2 * i) * 2 ^ (8 * i) := by
  rw [land_rep (by norm_num) (by norm_num)]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.and_comm, show 15 = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, dgt,
    show 8 * i = 4 * (2 * i) by ring, pow_mul 2 4]
  norm_num

theorem odd_fields (κ n : ℕ) : (rep 8 n * 15) &&& (κ >>> 4) =
    ∑ i ∈ range n, dgt κ (2 * i + 1) * 2 ^ (8 * i) := by
  rw [even_fields]
  refine sum_congr rfl fun i _ => ?_
  rw [CompactCert.dgt_succ, Nat.shiftRight_eq_div_pow]

theorem raise_le (Nl a : ℕ) : raise Nl a ≤ 15 := by
  unfold raise
  cases Nat.blt a Nl <;> simp

/-- **The test of the seeds is right.** -/
theorem seedOk_sound {N Nl w k κ : ℕ} {c : SeedC}
    (hc : c = SeedC.make Nl ((N + 1) / 2) (N / 2)) (hw : w = 4 * N)
    (h : seedOk c w k κ = true) : IsSeed N Nl k κ := by
  subst hc hw
  simp only [seedOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have k1 : κ >>> (4 * N) = k := Nat.eq_of_beq_eq_true h1
  rw [Nat.shiftRight_eq_div_pow, pow_mul] at k1
  change fieldsOk _ _ _ ((rep 8 _ * 15) &&& κ) = true at h2
  change fieldsOk _ _ _ ((rep 8 _ * 15) &&& (κ >>> 4)) = true at h3
  rw [even_fields] at h2
  rw [odd_fields] at h3
  have a2 := fieldsOk_sound (fun i => Nat.lt_succ_iff.1 (dgt_lt κ (2 * i)))
    (fun i => raise_le Nl (2 * i)) (hi := (SeedC.make Nl ((N + 1) / 2) (N / 2)).hi) rfl h2
  have a3 := fieldsOk_sound (fun i => Nat.lt_succ_iff.1 (dgt_lt κ (2 * i + 1)))
    (fun i => raise_le Nl (2 * i + 1)) (hi := (SeedC.make Nl ((N + 1) / 2) (N / 2)).hi') rfl h3
  have a : ∀ a < N, 1 ≤ dgt κ a ∧ dgt κ a + raise Nl a ≤ 15 := by
    intro a ha
    rcases Nat.even_or_odd' a with ⟨i, rfl | rfl⟩
    · exact a2 i (by omega)
    · exact a3 i (by omega)
  refine ⟨k1, fun i hi => ?_, fun i hi hN => ?_⟩
  · obtain ⟨b1, b2⟩ := a i hi
    unfold raise at b2
    cases h : Nat.blt i Nl <;> rw [h] at b2 <;>
      simp only [Bool.cond_true, Bool.cond_false] at b2 <;> omega
  · obtain ⟨b1, b2⟩ := a i hi
    have h : Nat.blt i Nl = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]; omega
    rw [raise, h] at b2
    simp only [Bool.cond_false] at b2
    omega

/-! ### Tables of relations -/

section

variable {K : Type*} [CommRing K]

/-- The conditions of `Sys.Fits` for one relation. -/
def OpFits (U : ℕ) (P : Box) (G Q : ℕ → Prop) (ok : ℕ → Bool) (T : ℕ → Terms) : Prop :=
  ∀ κ, ok κ = true → (T κ).len ≤ 1024 ∧ (T κ).All
    (fun s a => G (κ + s - U) ∧ (digX a = 32768 ∨ P.D + 1 ≤ P.S) ∧
      (digY a ≠ 32768 → Q (κ + s - U)))
    fun s _ k => G (κ + s - U) ∧ P.D + k ≤ P.S

/-- The same conditions in a sharper form: the coefficient with `y` stands at the seed itself. -/
def OpFitsAt (U : ℕ) (P : Box) (G : ℕ → Prop) (ok : ℕ → Bool) (T : ℕ → Terms) : Prop :=
  ∀ κ, ok κ = true → (T κ).len ≤ 1024 ∧ (T κ).All
    (fun s a => G (κ + s - U) ∧ (digX a = 32768 ∨ P.D + 1 ≤ P.S) ∧
      (digY a ≠ 32768 → κ + s - U = κ))
    fun s _ k => G (κ + s - U) ∧ P.D + k ≤ P.S

/-- One relation holds for the values `I`. -/
def OpSound (U : ℕ) (I : ℕ → K) (x y : K) (ok : ℕ → Bool) (T : ℕ → Terms) : Prop :=
  ∀ κ, ok κ = true → (T κ).sum I x y U κ = 0

/-- All relations of a table satisfy a condition. -/
def Tab.All (A : (ℕ → Bool) → (ℕ → Terms) → Prop) : Tab → Prop
  | nil => True
  | leaf ok T => A ok T
  | nd l r => l.All A ∧ r.All A

/-- The relation of a number is one of the table, or no seed is accepted. -/
theorem Tab.All.get {A : (ℕ → Bool) → (ℕ → Terms) → Prop} {t : Tab} (h : t.All A) (o : ℕ) :
    A (t.cond o) (t.terms o) ∨ ∀ κ, t.cond o κ = false := by
  induction t generalizing o with
  | nil => exact .inr fun _ => rfl
  | leaf ok T => exact .inl h
  | nd l r il ir =>
    have h1 : (Tab.nd l r).cond o = if Nat.beq (Nat.mod o 2) 0 = true then l.cond (Nat.div o 2)
        else r.cond (Nat.div o 2) := by
      rw [← rec_eq, ← force_eq (Nat.div o 2) fun o' => (cif Nat.beq (Nat.mod o 2) 0 then l.cond o'
        else r.cond o' : ℕ → Bool)]
      rfl
    have h2 : (Tab.nd l r).terms o = if Nat.beq (Nat.mod o 2) 0 = true then l.terms (Nat.div o 2)
        else r.terms (Nat.div o 2) := by
      rw [← rec_eq, ← force_eq (Nat.div o 2) fun o' => (cif Nat.beq (Nat.mod o 2) 0 then l.terms o'
        else r.terms o' : ℕ → Terms)]
      rfl
    rw [h1, h2]
    split_ifs
    · exact il h.1 _
    · exact ir h.2 _

variable {N Nl w U : ℕ} {t : Tab} {zero : ℕ → Bool} {P : Box} {G Q : ℕ → Prop} {I : ℕ → K}
  {x y : K}

/-- **It is enough to check the conditions for each relation.** -/
theorem Tab.fits (h : t.All (OpFits U P G Q)) : (t.sys zero U).Fits P G Q := by
  have key : ∀ o κ, t.cond o κ = true → (t.terms o κ).len ≤ 1024 ∧ (t.terms o κ).All
      (fun s a => G (κ + s - U) ∧ (digX a = 32768 ∨ P.D + 1 ≤ P.S) ∧
        (digY a ≠ 32768 → Q (κ + s - U)))
      fun s _ k => G (κ + s - U) ∧ P.D + k ≤ P.S := fun o κ ho => by
    rcases h.get o with h1 | h1
    · exact h1 κ ho
    · exact absurd ((h1 κ).symm.trans ho) Bool.false_ne_true
  exact ⟨fun o κ ho => (key o κ ho).1, fun o κ ho => (key o κ ho).2⟩

/-- **The conditions for all relations of a table**, in the sharper form. -/
theorem Tab.fitsAt (h : t.All (OpFitsAt U P G)) (o κ : ℕ) (ho : t.cond o κ = true) :
    (t.terms o κ).len ≤ 1024 ∧ (t.terms o κ).All
      (fun s a => G (κ + s - U) ∧ (digX a = 32768 ∨ P.D + 1 ≤ P.S) ∧
        (digY a ≠ 32768 → κ + s - U = κ))
      fun s _ k => G (κ + s - U) ∧ P.D + k ≤ P.S := by
  rcases h.get o with h1 | h1
  · exact h1 κ ho
  · exact absurd ((h1 κ).symm.trans ho) Bool.false_ne_true

/-- The labels with a coefficient that contains `y` are seeds. -/
theorem OpFitsAt.fits {ok : ℕ → Bool} {T : ℕ → Terms} (h : OpFitsAt U P G ok T)
    (hQ : ∀ κ, ok κ = true → Q κ) : OpFits U P G Q ok T := by
  intro κ hκ
  obtain ⟨h1, h2⟩ := h κ hκ
  refine ⟨h1, ?_⟩
  revert h2
  clear h1
  induction T κ with
  | nil => exact id
  | lin s a r ih =>
    exact fun h2 => ⟨fun ha => ⟨(h2.1 ha).1, (h2.1 ha).2.1, fun hY => by
      rw [(h2.1 ha).2.2 hY]; exact hQ κ hκ⟩, ih h2.2⟩
  | pw s a k r ih => exact fun h2 => ⟨h2.1, ih h2.2⟩

/-- A property of all accepted seeds. -/
theorem Tab.seeds {A : ℕ → Prop} (h : t.All fun ok _ => ∀ κ, ok κ = true → A κ) (o κ : ℕ)
    (ho : t.cond o κ = true) : A κ := by
  rcases h.get o with h1 | h1
  · exact h1 κ ho
  · exact absurd ((h1 κ).symm.trans ho) Bool.false_ne_true

/-- **It is enough to prove each relation.** -/
theorem Tab.sound (h : t.All (OpSound U I x y)) (hz : ∀ L, G L → zero L = true → I L = 0) :
    (t.sys zero U).Sound G I x y := by
  refine ⟨fun o κ ho => ?_, hz⟩
  rcases h.get o with h1 | h1
  · exact h1 κ ho
  · exact absurd ((h1 κ).symm.trans ho) Bool.false_ne_true

/-! ### The labels with the value zero -/

theorem zeroS_sound {m : ℕ} : ∀ {zs : List ℕ}, zeroS zs m = true → ∃ z ∈ zs, m &&& z = 0
  | [], h => absurd h Bool.false_ne_true
  | z :: zs, h => by
    have h1 : (cif Nat.beq (Nat.land m z) 0 then true else zeroS zs m : Bool) = true := h
    rw [rec_eq] at h1
    split_ifs at h1 with h2
    · exact ⟨z, List.mem_cons_self, Nat.eq_of_beq_eq_true h2⟩
    · obtain ⟨z', hz, e⟩ := zeroS_sound h1
      exact ⟨z', List.mem_cons_of_mem _ hz, e⟩

/-- The mask `v` of the test contains the family and all masks of the zero sectors. -/
def maskOk (N : ℕ) (zs : List (List ℕ)) (v : ℕ) : Bool :=
  Nat.beq (v / 16 ^ N) 15 && zs.all fun l => l.all fun z => Nat.beq (Nat.land v z) z

/-- **The test for the value zero** finds a mask of the family of the label. The number `u` does not
change the family. -/
theorem zeroT_sound {zs : List (List ℕ)} {u v L : ℕ} (hv : maskOk N zs v = true) (hw : w = 4 * N)
    (hu : (L + u) / 16 ^ N = L / 16 ^ N) (hL : L / 16 ^ N < 16) (h : zeroT zs u v w L = true) :
    ∃ z ∈ nthL zs (L / 16 ^ N), (L + u) &&& z = 0 := by
  subst hw
  rw [zeroT, force_eq] at h
  change zeroS (nthL zs (((L + u) &&& v) >>> (4 * N))) ((L + u) &&& v) = true at h
  simp only [maskOk, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hv
  have e : ((L + u) &&& v) >>> (4 * N) = L / 16 ^ N := by
    rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_mul]
    change (L + u) / 16 ^ N &&& v / 16 ^ N = _
    rw [hu, hv.1, show 15 = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hL
  rw [e] at h
  obtain ⟨z, hz, h1⟩ := zeroS_sound h
  have h2 : ∀ (zs : List (List ℕ)) (o : ℕ), z ∈ nthL zs o → ∃ l ∈ zs, z ∈ l := by
    intro zs
    induction zs with
    | nil => intro o h; exact absurd h List.not_mem_nil
    | cons l zs ih =>
      intro o h
      cases o with
      | zero => exact ⟨l, List.mem_cons_self, h⟩
      | succ o =>
        obtain ⟨l', hl, h'⟩ := ih o h
        exact ⟨l', List.mem_cons_of_mem _ hl, h'⟩
  obtain ⟨l, hl, hzl⟩ := h2 zs _ hz
  refine ⟨z, hz, ?_⟩
  have h3 : v &&& z = z := hv.2 l hl z hzl
  rwa [Nat.and_assoc, h3] at h1

end

end QED.Algebra.RowCert
