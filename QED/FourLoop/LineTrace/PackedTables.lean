/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedJobs
public import QED.FourLoop.LineTrace.Code

/-! # The jobs of an instruction

* `tabVp`, `tabOp`: the tables as pure functions;
* `jobs`: the jobs of an instruction on a block with the head `c`; `facs`: the two parts of its
  factor;
* `InsOk`: the conditions on an instruction of the program; `HeadOk`: what the test finds about the
  head;
* `insA_spec`: **the array of an instruction consists of the lanes of its jobs.** -/

@[expose] public section

open Finset QED.FourLoop.LineTrace.Packed

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk NL DL Tab TL KN)

/-! ### Constants -/

theorem kv_le : ∀ e < 5, ∀ m < 11, PackedTest.kv e m ≤ 2 ^ (PackedTest.K - 1) := by decide +kernel
theorem ko_le : ∀ q < 6, ∀ m < 11, m ≠ 5 + q → PackedTest.ko q m ≤ 2 ^ (PackedTest.K - 1) := by
  decide +kernel
theorem bit_le : ∀ m < 11, 2 ^ (PackedTest.E + m) ≤ 2 ^ (PackedTest.K - 1) := by decide +kernel

attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade

/-! ### Lists -/

def nlist : NL → List ℕ
  | .nil => []
  | .cons a tl => a :: nlist tl

theorem mem_iff {v : NL} {m : ℕ} : PackedTest.mem v m = true ↔ m ∈ nlist v := by
  induction v with
  | nil => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h List.not_mem_nil⟩
  | cons e tl ih =>
    change PackedTest.cif (Nat.beq e m) true (PackedTest.mem tl m) = true ↔ _
    rw [nlist, List.mem_cons, ← ih]
    cases h : Nat.beq e m with
    | true => exact ⟨fun _ => .inl (Nat.beq_eq.mp h).symm, fun _ => rfl⟩
    | false => exact ⟨.inr, fun h' => h'.resolve_left fun e' => by
        rw [Nat.beq_eq.mpr e'.symm] at h; exact Bool.false_ne_true h.symm⟩

/-- The list is strictly decreasing with entries below `n`. -/
def Falls : List ℕ → ℕ → Prop
  | [], _ => True
  | m :: tl, n => m < n ∧ Falls tl m

theorem falls_iff {ls : NL} {n : ℕ} (h : PackedTest.falls ls n = true) : Falls (nlist ls) n := by
  induction ls generalizing n with
  | nil => trivial
  | cons m tl ih =>
    change PackedTest.cif (Nat.ble (m + 1) n) (PackedTest.falls tl m) false = true at h
    obtain ⟨h1, h2⟩ := cif_true h
    exact ⟨Nat.ble_eq.mp h1, ih h2⟩

theorem Falls.lt {l : List ℕ} {n : ℕ} (h : Falls l n) : ∀ m ∈ l, m < n := by
  induction l generalizing n with
  | nil => exact fun m hm => absurd hm List.not_mem_nil
  | cons a tl ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact (ih h.2 m hm).trans h.1

theorem fine_spec {v ls : NL} (h : PackedTest.fine v ls = true) : Falls (nlist ls) 11 ∧
    ∀ e ∈ nlist v, e ∈ nlist ls := by
  change PackedTest.cif (PackedTest.falls ls 11) (NL.rec (motive := fun _ => Bool) true
      (fun e _ ih => PackedTest.cif (PackedTest.mem ls e) ih false) v)
    false = true at h
  obtain ⟨h1, h2⟩ := cif_true h
  refine ⟨falls_iff h1, ?_⟩
  clear h h1
  induction v with
  | nil => exact fun m hm => absurd hm List.not_mem_nil
  | cons e tl ih =>
    obtain ⟨h3, h4⟩ := cif_true h2
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact mem_iff.mp h3
    · exact ih h4 m hm

/-- The bits that a table does not have. -/
theorem others_spec {ls : NL} {n : ℕ} (hn : n ≤ 11) (h : Falls (nlist ls) n) (j : ℕ) :
    (PackedTest.others ls).testBit j = decide (j < 11 ∧ j ∉ nlist ls) := by
  induction ls generalizing n j with
  | nil =>
    change Nat.testBit (2 ^ 11 - 1) j = _
    rw [Nat.testBit_two_pow_sub_one]
    simp [nlist]
  | cons m tl ih =>
    have h1 := ih (h.1.le.trans hn) h.2
    have hm : (PackedTest.others tl).testBit m = true := by
      rw [h1 m, decide_eq_true_eq]; exact ⟨h.1.trans_le hn, fun hm => (h.2.lt m hm).false⟩
    change (PackedTest.others tl - 1 <<< m).testBit j = _
    rw [Nat.one_shiftLeft, QED.FourLoop.LineTrace.testBit_sub hm, h1]
    by_cases hj : j = m
    · simp [hj, nlist]
    · simp [hj, nlist]

/-- If `c` has no bit of the mask, then the letters of `c` are in `ls`. -/
theorem others_free {c : ℕ} {ls : NL} (h : Falls (nlist ls) 11) (hc : c &&& PackedTest.others ls =
    0) :
    ∀ j < 11, c.testBit j = true → j ∈ nlist ls := fun j hj hb => by
  by_contra hm
  have h1 := congrArg (fun y => y.testBit j) hc
  simp [others_spec le_rfl h, hb, hj, hm] at h1

theorem mask_free {c m : ℕ} {ls : NL} (h : Falls (nlist ls) 11) (hm : m ∈ nlist ls)
    (hc : c &&& PackedTest.mask m ls = 0) :
    c.testBit m = false ∧ ∀ j < 11, c.testBit j = true → j ∈ nlist ls := by
  have h1 : (PackedTest.others ls).testBit m = false := by rw [others_spec le_rfl h]; simp [hm]
  have h2 (j : ℕ) : (PackedTest.mask m ls).testBit j = if j =
      m then true else (PackedTest.others ls).testBit j := by
    change (PackedTest.others ls + 1 <<< m).testBit j = _
    rw [Nat.one_shiftLeft]; exact QED.FourLoop.LineTrace.testBit_add h1 j
  have h3 (j : ℕ) := congrArg (fun y => y.testBit j) hc
  simp only [Nat.testBit_and, h2, Nat.zero_testBit] at h3
  refine ⟨by simpa using h3 m, others_free h (Nat.eq_of_testBit_eq fun j => ?_)⟩
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hj : j = m
  · rw [hj, h1, Bool.and_false]
  · have := h3 j; rwa [ite_eq_right hj] at this

/-! ### Tables -/

/-- The changes for the letter `m` of the blade and the vectors in `v`. -/
noncomputable def cutsV (m : ℕ) : NL → DL
  | .nil => .nil
  | .cons e tl => PackedTest.cutD m (PackedTest.kv e m) (cutsV m tl)
noncomputable def tabVp (v : NL) : NL → Tab
  | .nil => .nil
  | .cons m tl => .cons (1 <<< m) (cutsV m v) (if PackedTest.mem v m = true then PackedTest.newD m
        else .nil) (tabVp v tl)
noncomputable def tabOp (q : ℕ) : NL → Tab
  | .nil => .nil
  | .cons m tl => .cons (1 <<< m) (PackedTest.cutD m (PackedTest.ko q m) .nil) (if m = 5 +
        q then PackedTest.newD m else .nil) (tabOp q tl)

theorem cif_eq {α : Type} (b : Bool) (x y : α) : PackedTest.cif b x y = if b = true then x else y :=
    by cases b <;> rfl

theorem tabV_spec {v ls : NL} {k : Tab → Bool} (h : PackedTest.tabV v ls k = true) :
    PackedTest.fine v ls = true ∧ k (tabVp v ls) = true := by
  obtain ⟨h1, h2⟩ := cif_true h
  refine ⟨h1, ?_⟩
  clear h h1
  have e1 (m : ℕ) (u : NL) (k : DL → Bool) : NL.rec (motive := fun _ => (DL → Bool) → Bool)
      (fun k => k .nil)
      (fun e _ ih k => ih fun l => k (PackedTest.cutD m (PackedTest.kv e m) l)) u k =
          k (cutsV m u) := by
    induction u generalizing k with
    | nil => rfl
    | cons e tl ih => exact ih _
  induction ls generalizing k with
  | nil => exact h2
  | cons m tl ih =>
    have h3 := ih h2
    change NL.rec (motive := fun _ => (DL → Bool) → Bool) (fun k => k .nil)
      (fun e _ ih k => ih fun l => k (PackedTest.cutD m (PackedTest.kv e m) l)) v (fun cut =>
        PackedTest.cif (PackedTest.mem v m)
            (k (.cons (1 <<< m) cut (PackedTest.newD m) (tabVp v tl)))
          (k (.cons (1 <<< m) cut .nil (tabVp v tl)))) = true at h3
    rw [e1, cif_eq] at h3
    rw [tabVp]
    split_ifs at h3 ⊢ <;> exact h3

theorem tabO_spec {q : ℕ} {ls : NL} {k : Tab → Bool} (h : PackedTest.tabO q ls k = true) :
    PackedTest.fine (.cons (5 + q) .nil) ls = true ∧ k (tabOp q ls) = true := by
  obtain ⟨h1, h2⟩ := cif_true h
  refine ⟨h1, ?_⟩
  clear h h1
  induction ls generalizing k with
  | nil => exact h2
  | cons m tl ih =>
    have h3 := ih h2
    change PackedTest.cif (Nat.beq m (5 + q))
        (k (.cons (1 <<< m) (PackedTest.cutD m (PackedTest.ko q m) .nil) (PackedTest.newD m)
        (tabOp q tl)))
      (k (.cons (1 <<< m) (PackedTest.cutD m (PackedTest.ko q m) .nil) .nil (tabOp q tl))) =
          true at h3
    simp only [cif_eq, Nat.beq_eq] at h3
    rw [tabOp]
    split_ifs at h3 ⊢ <;> exact h3

/-- The table for the digit `t`. -/
noncomputable def tabT (ls : NL) (t : ℕ) : Tab := if t ≤ 5 then tabVp (.cons (t - 1) .nil) ls
    else tabOp (t - 8) ls
noncomputable def maskT (ls : NL) (t : ℕ) : ℕ := if t ≤ 5 then PackedTest.others ls
    else PackedTest.mask (t - 3) ls
def fineT (ls : NL) (t : ℕ) : Prop :=
  if t ≤ 5 then PackedTest.fine (.cons (t - 1) .nil) ls = true else PackedTest.fine
      (.cons (5 + (t - 8)) .nil) ls = true
noncomputable def tabCp (q : ℕ) (ls : NL) : NL → TL
  | .nil => .nil
  | .cons t tl => .cons t (PackedTest.rem q t) (maskT ls t) (tabT ls t) (tabCp q ls tl)

theorem tabC_spec {q : ℕ} {ts ls : NL} {k : TL → Bool} (h : PackedTest.tabC q ts ls k = true) :
    k (tabCp q ls ts) = true ∧ ∀ t ∈ nlist ts, fineT ls t := by
  induction ts generalizing k with
  | nil => exact ⟨h, fun m hm => absurd hm List.not_mem_nil⟩
  | cons t tl ih =>
    obtain ⟨h1, h2⟩ := ih h
    change PackedTest.cif (Nat.ble t 5) (PackedTest.tabV (.cons (t - 1) .nil) ls fun a =>
        k (.cons t (PackedTest.rem q t) (PackedTest.others ls) a (tabCp q ls tl)))
      (PackedTest.tabO (t - 8) ls fun a =>
          k (.cons t (PackedTest.rem q t) (PackedTest.mask (t - 3) ls) a (tabCp q ls tl))) =
          true at h1
    simp only [cif_eq, Nat.ble_eq] at h1
    have h3 : fineT ls t ∧ k (.cons t (PackedTest.rem q t) (maskT ls t) (tabT ls t) (tabCp q ls tl))
        = true := by
      rw [fineT, tabT, maskT]
      split_ifs at h1 ⊢
      · exact tabV_spec h1
      · exact tabO_spec h1
    refine ⟨h3.2, fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h3.1
    · exact h2 m hm

/-! ### The tables are in order -/

theorem land_bit {c m : ℕ} : c &&& 1 <<< m ≠ 0 ↔ c.testBit m = true := by
  rw [Nat.one_shiftLeft, Nat.and_two_pow]
  cases c.testBit m <;> simp

theorem cutD_ok {c m key : ℕ} {l : DL} (hc : c.testBit m = true) (hk : key ≤ 2 ^ (PackedTest.K - 1))
    (hl : DLok (c * 2 ^ PackedTest.E) l) : DLok (c * 2 ^ PackedTest.E) (PackedTest.cutD m key l) :=
        by
  change DLok _ (PackedTest.cif (Nat.ble (1 <<< (PackedTest.E + m)) key)
      (.up ((key - 1 <<< (PackedTest.E + m)) <<< PackedTest.V) l)
    (.dn ((1 <<< (PackedTest.E + m) - key) <<< PackedTest.V) l))
  rw [cif_eq]
  split_ifs
  · exact ⟨⟨_, Nat.shiftLeft_eq _ _, (Nat.sub_le _ _).trans hk⟩, hl⟩
  · refine ⟨⟨_, Nat.shiftLeft_eq _ _, (Nat.sub_le _ _).trans ?_⟩, hl⟩
    rw [Nat.one_shiftLeft, add_comm, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.ge_two_pow_of_testBit hc)

theorem newD_ok {a m : ℕ} (hm : m < 11) : DLok a (PackedTest.newD m) := by
  refine ⟨⟨2 ^ (PackedTest.E + m), ?_, bit_le m hm⟩, trivial⟩
  change 1 <<< (PackedTest.V + (PackedTest.E + m)) = _
  rw [Nat.shiftLeft_eq, one_mul, ← pow_add, add_comm]

theorem tabVp_ok {c : ℕ} {v ls : NL} (hv : ∀ e ∈ nlist v, e < 5) (hl : ∀ m ∈ nlist ls, m < 11) :
    TabOk (c * 2 ^ PackedTest.E) c (tabVp v ls) := by
  induction ls with
  | nil => trivial
  | cons m tl ih =>
    have hm := hl m List.mem_cons_self
    refine ⟨fun h => ?_, ?_, ih fun m hm => hl m (List.mem_cons_of_mem _ hm)⟩
    · have h1 := land_bit.mp h
      clear ih h hl
      induction v with
      | nil => trivial
      | cons e u ih =>
        exact cutD_ok h1 (kv_le e (hv e List.mem_cons_self) m hm) (ih fun e he =>
            hv e (List.mem_cons_of_mem _ he))
    · split_ifs
      · exact newD_ok hm
      · trivial

theorem tabOp_ok {c q : ℕ} {ls : NL} (hq : q < 6) (hc : c.testBit (5 + q) = false)
    (hl : ∀ m ∈ nlist ls, m < 11) :
    TabOk (c * 2 ^ PackedTest.E) c (tabOp q ls) := by
  induction ls with
  | nil => trivial
  | cons m tl ih =>
    have hm := hl m List.mem_cons_self
    refine ⟨fun h => cutD_ok (land_bit.mp h) (ko_le q hq m hm fun e => by
      rw [e] at h; exact Bool.false_ne_true (hc.symm.trans (land_bit.mp h))) trivial, ?_,
          ih fun m hm =>
      hl m (List.mem_cons_of_mem _ hm)⟩
    split_ifs
    · exact newD_ok hm
    · trivial

/-! ### Instructions -/

/-- The jobs of an instruction on a block with the head `c`. -/
noncomputable def jobs (g c : ℕ) : PackedTest.Ins → List Job
  | .one => mjobs g (PackedTest.grade c) c true .nil
  | .vec v ls => mjobs g (PackedTest.grade c) c true (tabVp v ls)
  | .opn q ls => mjobs g (PackedTest.grade c) c false (tabOp q ls)
  | .cls q _ ls =>
    if c.testBit (5 + q) = true then
      if PackedTest.grade c ≤ g + 1 then
        [(decide (PackedTest.grade ((c &&& 2047) >>> (6 + q)) % 2 = 0), (c - 2 ^ (5 + q)) *
            2 ^ PackedTest.E)] else []
    else if PackedTest.dig q c = 0 then [] else mjobs g (PackedTest.grade c)
        (c - PackedTest.rem q (PackedTest.dig q c)) false (tabT ls (PackedTest.dig q c))
  | .mon mask val dn up => if c &&& mask = val then [(true, (c - dn) * 2 ^ PackedTest.E +
        up)] else []

/-- The factor of the lanes: a pair of numbers that stands for its difference. -/
noncomputable def facs (c p r : ℕ) : PackedTest.Ins → ℕ × ℕ
  | .cls q _ _ => if c.testBit (5 + q) = true then
      (p * PackedTest.dm + r * (PackedTest.grade c - 1), r * PackedTest.dm + p *
          (PackedTest.grade c - 1)) else (p, r)
  | _ => (p, r)

/-- The two arrays of a block. -/
noncomputable def arrs (N n x : ℕ) (f : ℕ × ℕ) (b : Bool) : ℕ :=
  if b = true then PackedTest.scale N f.1 f.2 n x else PackedTest.scale N f.2 f.1 n x

/-- The bits of the code that must be free in the lanes. -/
def maskI : PackedTest.Ins → ℕ
  | .cls q _ _ => 2047 + PackedTest.dh q 15
  | .mon mask _ _ _ => mask
  | _ => 2047

/-- **The conditions on an instruction of the program.** -/
def InsOk : PackedTest.Ins → Prop
  | .one => True
  | .vec v _ => (∀ e ∈ nlist v, e < 5) ∧ (nlist v).Nodup
  | .opn q _ => q < 6
  | .cls q ts _ => q < 6 ∧ ∀ t ∈ nlist ts, (1 ≤ t ∧ t ≤ 5) ∨ (8 ≤ t ∧ t < 14)
  | .mon mask _ _ _ => mask < 2 ^ 35

/-- What the test finds about the head of a block. -/
def HeadOk (c : ℕ) : PackedTest.Ins → Prop
  | .one => True
  | .vec v ls => PackedTest.fine v ls = true ∧ c &&& PackedTest.others ls = 0
  | .opn q ls => PackedTest.fine (.cons (5 + q) .nil) ls = true ∧ c &&& PackedTest.mask (5 +
        q) ls = 0
  | .cls q ts ls => c.testBit (5 + q) = false → PackedTest.dig q c = 0 ∨ PackedTest.dig q c ∈ nlist
        ts ∧
      fineT ls (PackedTest.dig q c) ∧ PackedTest.rem q (PackedTest.dig q c) ≤ c ∧ c &&&
          maskT ls (PackedTest.dig q c) = 0
  | .mon mask val dn up => up < 2 ^ (PackedTest.K - 1) ∧ (c &&& mask = val → dn ≤ c)

theorem maskI_lt {i : PackedTest.Ins} (hi : InsOk i) : maskI i < 2 ^ 35 := by
  cases i with
  | cls q ts ls =>
    have : ∀ q < 6, 2047 + PackedTest.dh q 15 < 2 ^ 35 := by decide +kernel
    exact this q hi.1
  | mon mask val dn up => exact hi
  | _ => change 2047 < 2 ^ 35; norm_num

theorem arrs_ctx {N n x a f c : ℕ} {F : ℕ × ℕ} (hF : F.1 < 2 ^ 66 ∧ F.2 < 2 ^ 66) (hn : n ≤ N)
    (hR : Ready f n x)
    (hx : Fits c n x) (hc : c < 2 ^ 35) (ha : a ≤ c * 2 ^ PackedTest.E) : Ctx N n a
        (arrs N n x F) := by
  have h (b : Bool) : ∃ p r, Scaled p r n x (arrs N n x F b) := by
    rw [arrs]
    cases b
    · exact ⟨_, _, scale_spec hF.2 hF.1 hn hx.lt⟩
    · exact ⟨_, _, scale_spec hF.1 hF.2 hn hx.lt⟩
  refine ⟨hn, fun b => ?_, fun b i _ => ?_⟩
  · obtain ⟨p, r, h⟩ := h b; exact h.lt
  · obtain ⟨p, r, h⟩ := h b
    rw [h.key]
    have := code_lt hR hx hc i
    omega

/-- What the test finds about the values of a block: one power of the variable is free for the
factor of a closed letter. -/
def TopOk (N n x p r c : ℕ) : PackedTest.Ins → Prop
  | .cls q _ _ => c.testBit (5 + q) = true → PackedTest.upto N (5 - PackedTest.deg
        (p ||| r)) n x = true
  | _ => True

/-- The result of an instruction on a block. -/
structure Result (N g : ℕ) (i : PackedTest.Ins) (p r c n x z : ℕ) : Prop where
  head : c < 2 ^ 35
  ready : PackedTest.ready N (maskI i) c n x = true
  ok : HeadOk c i
  facs : jobs g c i ≠ [] → (facs c p r i).1 < 2 ^ 66 ∧ (facs c p r i).2 < 2 ^ 66
  top : jobs g c i ≠ [] → TopOk N n x p r c i
  /-- if the array has room in `N` lanes, it consists of the lanes of the jobs -/
  rep : Fits c n x → n * (jobs g c i).length ≤ N →
    Rep (arrs N n x (PackedSound.facs c p r i)) (jobs g c i) (n * (jobs g c i).length) z

theorem ready_head {N f c n x : ℕ} (h : PackedTest.ready N f c n x = true) : c < 2 ^ 35 := by
  obtain ⟨-, h⟩ := cif_true h
  obtain ⟨hc, -⟩ := cif_true h
  rw [Nat.beq_eq] at hc
  change c >>> 35 = 0 at hc
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at hc
  exact hc.resolve_left (by norm_num)

/-- The case of `moves`. -/
theorem moves_result {N g : ℕ} {i : PackedTest.Ins} {p r c n x c' : ℕ} {one : Bool} {t : Tab}
    {k : KN} (hi : InsOk i)
    (hp : p < 2 ^ 66) (hr : r < 2 ^ 66) (h1 : PackedTest.ready N (maskI i) c n x = true)
        (h2 : HeadOk c i)
    (hf : facs c p r i = (p, r)) (htop : TopOk N n x p r c i) (hj : jobs g c i =
        mjobs g (PackedTest.grade c) c' one t) (hc' : c' ≤ c)
    (ht : TabOk (c' * 2 ^ PackedTest.E) c' t)
    (h : PackedTest.moves N g (PackedTest.grade c) c' n (PackedTest.scale N p r n x)
        (PackedTest.scale N r p n x) one t k = true) :
    ∃ z, k (n * (jobs g c i).length) z = true ∧ Result N g i p r c n x z := by
  obtain ⟨z, h3, h4⟩ := moves_spec (x := arrs N n x (p, r)) ht h
  rw [← hj] at h3 h4
  refine ⟨z, h3, ready_head h1, h1, h2, fun _ =>
      by rw [hf]; exact ⟨hp, hr⟩, fun _ => htop, fun hx hN => ?_⟩
  rw [hf]
  refine h4.rep hN fun hn => ?_
  obtain ⟨hc, hR⟩ := ready_spec (maskI_lt hi) hn h1
  exact arrs_ctx ⟨hp, hr⟩ hn hR hx hc (Nat.mul_le_mul_right _ hc')

/-! ### The closed letter -/

theorem dh_mul (q t : ℕ) : PackedTest.dh q t = 2 ^ 11 * (t * 2 ^ (4 * q)) := by
  change t <<< (11 + 4 * q) = _
  rw [Nat.shiftLeft_eq, pow_add]; ring
theorem rem_eq (q t : ℕ) : PackedTest.rem q t = if t ≤ 5 then PackedTest.dh q t else PackedTest.dh q
    t + PackedTest.dh (t - 8) (8 + q) := by
  change PackedTest.cif (Nat.ble t 5) (PackedTest.dh q t) (PackedTest.dh q t + PackedTest.dh (t - 8)
      (8 + q)) = _
  simp only [cif_eq, Nat.ble_eq]
theorem rem_mul (q t : ℕ) : ∃ s, PackedTest.rem q t = 2 ^ 11 * s := by
  rw [rem_eq]; split_ifs
  · exact ⟨_, dh_mul q t⟩
  · exact ⟨_, by rw [dh_mul, dh_mul, ← mul_add]⟩

/-- Digits that go do not change the blade. -/
theorem testBit_sub_high {c s j : ℕ} (h : 2 ^ 11 * s ≤ c) (hj : j < 11) :
    (c - 2 ^ 11 * s).testBit j = c.testBit j := by
  have h1 := congrArg (fun y => y.testBit j) (Nat.sub_mul_mod h)
  simpa only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] using h1
theorem testBit_rem {c q t j : ℕ} (h : PackedTest.rem q t ≤ c) (hj : j < 11) :
    (c - PackedTest.rem q t).testBit j = c.testBit j := by
  obtain ⟨s, e⟩ := rem_mul q t
  rw [e] at h ⊢
  exact testBit_sub_high h hj

/-- The search in the table of the digits. -/
theorem find_spec {q c t : ℕ} {ls ts : NL} {b : Bool} {mv : ℕ → Tab → Bool}
    (h : TL.rec (motive := fun _ => Bool) (PackedTest.cif (Nat.beq t 0) b false)
        (fun t' r' mk tab _ ih =>
      PackedTest.cif (Nat.beq t t') (PackedTest.cif (Nat.ble r' c)
          (PackedTest.cif (Nat.beq (c &&& mk) 0) (mv r' tab) false) false) ih)
      (tabCp q ls ts) = true) :
    (t = 0 ∧ b = true) ∨ (t ∈ nlist ts ∧ PackedTest.rem q t ≤ c ∧ c &&& maskT ls t = 0 ∧
        mv (PackedTest.rem q t) (tabT ls t) = true) := by
  induction ts with
  | nil =>
    obtain ⟨h1, h2⟩ := cif_true h
    exact .inl ⟨Nat.beq_eq.mp h1, h2⟩
  | cons a tl ih =>
    rw [tabCp] at h
    change PackedTest.cif (Nat.beq t a) _ _ = true at h
    by_cases e : t = a
    · subst e
      rw [Nat.beq_refl] at h
      obtain ⟨h1, h⟩ := cif_true h
      obtain ⟨h2, h3⟩ := cif_true h
      exact .inr ⟨List.mem_cons_self, Nat.ble_eq.mp h1, Nat.beq_eq.mp h2, h3⟩
    · rw [show Nat.beq t a = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact e] at h
      rcases ih h with h | ⟨h1, h2⟩
      · exact .inl h
      · exact .inr ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem tabT_ok {c q t : ℕ} {ls : NL} (ht : (1 ≤ t ∧ t ≤ 5) ∨ (8 ≤ t ∧ t < 14)) (hF : fineT ls t)
    (hr : PackedTest.rem q t ≤ c) (hm : c &&& maskT ls t = 0) :
    TabOk ((c - PackedTest.rem q t) * 2 ^ PackedTest.E) (c - PackedTest.rem q t) (tabT ls t) := by
  rw [fineT] at hF
  rw [maskT] at hm
  rw [tabT]
  split_ifs at hF hm ⊢ with h5
  · refine tabVp_ok (fun e he => ?_) (fine_spec hF).1.lt
    rcases List.mem_cons.mp he with rfl | he
    · omega
    · exact absurd he List.not_mem_nil
  · obtain ⟨h1, h2⟩ := fine_spec hF
    have h3 : t - 3 = 5 + (t - 8) := by omega
    rw [h3] at hm
    refine tabOp_ok (by omega) ?_ h1.lt
    rw [testBit_rem hr (by omega)]
    exact (mask_free h1 (h2 _ List.mem_cons_self) hm).1

/-- `own`, written out. -/
theorem own_eq (N g gr q c n x p r : ℕ) (k : KN) : PackedTest.own N g gr q c n x p r k =
    PackedTest.cif (Nat.ble gr (g + 1))
        (PackedTest.cif (PackedTest.upto N (5 - PackedTest.deg (p ||| r)) n x)
      (PackedTest.cif (Nat.beq (((p * PackedTest.dm + r * (gr - 1)) |||
          (r * PackedTest.dm + p * (gr - 1))) >>> 66) 0)
      (k n (PackedTest.cif (Nat.beq (PackedTest.grade ((c &&& 2047) >>> (6 + q)) &&& 1) 0)
        (PackedTest.scale N (p * PackedTest.dm + r * (gr - 1)) (r * PackedTest.dm + p * (gr - 1)) n
            x)
        (PackedTest.scale N (r * PackedTest.dm + p * (gr - 1)) (p * PackedTest.dm + r * (gr - 1)) n
            x) +
          (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
              ((c - 1 <<< (5 + q)) <<< (PackedTest.E + PackedTest.V)))) false) false) (k 0 0) := by
  rfl

/-- One job with a sign. -/
theorem own_core {N n s a f x c c' : ℕ} {F : ℕ × ℕ} {k : KN} (hf : f < 2 ^ 35)
    (h1 : PackedTest.ready N f c n x = true)
    (ha : a = c' * 2 ^ PackedTest.E) (hc : c' ≤ c)
    (h : PackedTest.cif (Nat.beq ((F.1 ||| F.2) >>> 66) 0)
        (k n (PackedTest.cif (Nat.beq (s &&& 1) 0) (PackedTest.scale N F.1 F.2 n x)
        (PackedTest.scale N F.2 F.1 n x) + (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
            (c' <<< (PackedTest.E + PackedTest.V)))) false = true) :
    ∃ z, k n z = true ∧ (F.1 < 2 ^ 66 ∧ F.2 < 2 ^ 66) ∧ (Fits c n x → n ≤ N →
      Rep (arrs N n x F) [(decide (s % 2 = 0), a)] n z) := by
  obtain ⟨h3, h4⟩ := cif_true h
  have hF := factors_lt h3
  have e : PackedTest.cif (Nat.beq (s &&& 1) 0) (PackedTest.scale N F.1 F.2 n x)
      (PackedTest.scale N F.2 F.1 n x) =
      arrs N n x F (decide (s % 2 = 0)) := by
    simp only [cif_eq, Nat.beq_eq, Nat.and_one_is_mod, arrs, decide_eq_true_eq]
  rw [e, show c' <<< (PackedTest.E + PackedTest.V) = a * 2 ^ PackedTest.V by rw [Nat.shiftLeft_eq,
      pow_add, ha, mul_assoc]] at h4
  refine ⟨_, h4, hF, fun hx hn => ?_⟩
  obtain ⟨hc', hR⟩ := ready_spec hf hn h1
  have := Rep.cons (arrs_ctx hF hn hR hx hc'
      (show a ≤ _ by rw [ha]; exact Nat.mul_le_mul_right _ hc))
    (Nat.le_add_right _ _) (decide (s % 2 = 0)) (Rep.nil _)
  rwa [Nat.zero_add, Nat.zero_shiftLeft, Nat.add_zero] at this

theorem own_result {N g q p r c n x : ℕ} {ts ls : NL} {k : KN} (hi : InsOk (.cls q ts ls))
    (h1 : PackedTest.ready N (maskI (.cls q ts ls)) c n x = true) (hb : c.testBit (5 + q) = true)
    (h : PackedTest.own N g (PackedTest.grade c) q c n x p r k = true) :
    ∃ z, k (n * (jobs g c (.cls q ts ls)).length) z = true ∧ Result N g (.cls q ts ls) p r c n x
        z := by
  have hj : jobs g c (.cls q ts ls) = if PackedTest.grade c ≤ g + 1 then
      [(decide (PackedTest.grade ((c &&& 2047) >>> (6 + q)) % 2 = 0), (c - 2 ^ (5 + q)) *
          2 ^ PackedTest.E)] else [] := by
    rw [jobs, ite_eq_left hb]
  have hf : facs c p r (.cls q ts ls) =
      (p * PackedTest.dm + r * (PackedTest.grade c - 1), r * PackedTest.dm + p *
          (PackedTest.grade c - 1)) := by
    rw [facs, ite_eq_left hb]
  have hO : HeadOk c (.cls q ts ls) := fun h => absurd (h.symm.trans hb) Bool.false_ne_true
  rw [own_eq] at h
  by_cases hg : PackedTest.grade c ≤ g + 1
  · rw [Nat.ble_eq.mpr hg, cif_eq, ite_eq_left rfl] at h
    rw [ite_eq_left hg] at hj
    obtain ⟨ht, h⟩ := cif_true h
    obtain ⟨z, h2, h3, h4⟩ := own_core (F := (p * PackedTest.dm + r * (PackedTest.grade c - 1), r *
        PackedTest.dm + p * (PackedTest.grade c - 1)))
      (maskI_lt hi) h1 rfl (Nat.sub_le c (1 <<< (5 + q))) h
    rw [Nat.one_shiftLeft] at h4
    have hl : n * (jobs g c (.cls q ts ls)).length = n := by rw [hj, List.length_singleton, mul_one]
    refine ⟨z, by rw [hl]; exact h2, ready_head h1, h1, hO, fun _ => by rw [hf]; exact h3,
        fun _ _ => ht, fun hx hN => ?_⟩
    rw [hl] at hN ⊢
    rw [hf, hj]
    exact h4 hx hN
  · rw [ite_eq_right hg] at hj
    have e0 : Nat.ble (PackedTest.grade c) (g + 1) = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]; exact hg
    rw [e0] at h
    refine ⟨0, by rw [hj]; exact h, ready_head h1, h1, hO, fun h => absurd hj h, fun h =>
        absurd hj h, fun _ _ => ?_⟩
    rw [hj]; exact Rep.nil _

/-- **The array of an instruction consists of the lanes of its jobs.** -/
theorem insA_spec {N g : ℕ} {i : PackedTest.Ins} (hi : InsOk i) {k : PackedTest.Act → Bool}
    (h : PackedTest.insA N g i k = true) :
    ∃ f, k f = true ∧ ∀ p r c n x k', p < 2 ^ 66 → r < 2 ^ 66 → f p r c n x k' = true →
      ∃ z, k' (n * (jobs g c i).length) z = true ∧ Result N g i p r c n x z := by
  cases i with
  | one =>
    refine ⟨_, h, fun p r c n x k' hp hr h => ?_⟩
    obtain ⟨h1, h2⟩ := cif_true h
    exact moves_result (i := .one) hi hp hr h1 trivial rfl trivial rfl le_rfl trivial h2
  | vec v ls =>
    obtain ⟨hF, h⟩ := tabV_spec h
    refine ⟨_, h, fun p r c n x k' hp hr h => ?_⟩
    obtain ⟨h1, h⟩ := cif_true h
    obtain ⟨h2, h3⟩ := cif_true h
    exact moves_result (i := .vec v ls) hi hp hr h1 ⟨hF, Nat.beq_eq.mp h2⟩ rfl trivial rfl le_rfl
      (tabVp_ok hi.1 (fine_spec hF).1.lt) h3
  | opn q ls =>
    obtain ⟨hF, h⟩ := tabO_spec h
    refine ⟨_, h, fun p r c n x k' hp hr h => ?_⟩
    obtain ⟨h1, h⟩ := cif_true h
    obtain ⟨h2, h3⟩ := cif_true h
    have h2 := Nat.beq_eq.mp h2
    obtain ⟨hf, hm⟩ := fine_spec hF
    exact moves_result (i := .opn q ls) hi hp hr h1 ⟨hF, h2⟩ rfl trivial rfl le_rfl
      (tabOp_ok hi (mask_free hf (hm _ List.mem_cons_self) h2).1 hf.lt) h3
  | cls q ts ls =>
    obtain ⟨h, hF⟩ := tabC_spec h
    refine ⟨_, h, fun p r c n x k' hp hr h => ?_⟩
    obtain ⟨h1, h⟩ := cif_true h
    change Nat.rec (motive := fun _ => Bool) _ _ (c &&& 1 <<< (5 + q)) = true at h
    by_cases hb : c.testBit (5 + q) = true
    · have h2 := land_bit.mpr hb
      generalize c &&& 1 <<< (5 + q) = s at h h2
      cases s with
      | zero => exact absurd rfl h2
      | succ s => exact own_result hi h1 hb h
    · have h2 : c &&& 1 <<< (5 + q) = 0 := by
        by_contra h3; exact hb (land_bit.mp h3)
      rw [h2] at h
      have hf : facs c p r (.cls q ts ls) = (p, r) := by rw [facs, ite_eq_right hb]
      have hj : jobs g c (.cls q ts ls) = if PackedTest.dig q c = 0 then [] else
        mjobs g (PackedTest.grade c) (c - PackedTest.rem q (PackedTest.dig q c)) false
            (tabT ls (PackedTest.dig q c)) := by rw [jobs, ite_eq_right hb]
      rcases find_spec (mv := fun r' tab => PackedTest.moves N g (PackedTest.grade c) (c - r') n
          (PackedTest.scale N p r n x)
        (PackedTest.scale N r p n x) false tab k') h with ⟨h3, h4⟩ | ⟨h3, h4, h5, h6⟩
      · rw [ite_eq_left h3] at hj
        refine ⟨0, by rw [hj]; exact h4, ready_head h1, h1, fun _ => .inl h3, fun h => absurd hj h,
            fun h => absurd hj h, fun _ _ => ?_⟩
        rw [hj]; exact Rep.nil _
      · have ht := hi.2 _ h3
        rw [ite_eq_right (by omega)] at hj
        exact moves_result hi hp hr h1 (fun _ => .inr ⟨h3, hF _ h3, h4, h5⟩) hf
            (fun h => absurd h hb) hj (Nat.sub_le _ _)
          (tabT_ok ht (hF _ h3) h4 h5) h6

  | mon mask val dn up =>
    obtain ⟨h0, h⟩ := cif_true h
    obtain ⟨-, h⟩ := cif_true h
    refine ⟨_, h, fun p r c n x k' hp hr h => ?_⟩
    obtain ⟨h1, h⟩ := cif_true h
    change PackedTest.cif (Nat.beq (c &&& mask) val) (PackedTest.cif (Nat.ble dn c)
        (k' n (PackedTest.scale N p r n x +
      (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
          ((((c - dn) <<< PackedTest.E) + up) <<< PackedTest.V))) false) (k' 0 0) = true at h
    have hup : up < 2 ^ (PackedTest.K - 1) := by
      rw [Nat.beq_eq] at h0
      change up >>> (PackedTest.K - 1) = 0 at h0
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at h0
      exact h0.resolve_left (by positivity)
    have hj : jobs g c (.mon mask val dn up) = if c &&& mask =
        val then [(true, (c - dn) * 2 ^ PackedTest.E + up)] else [] := rfl
    by_cases hm : c &&& mask = val
    · rw [Nat.beq_eq.mpr hm] at h
      obtain ⟨h2, h3⟩ := cif_true h
      have hd := Nat.ble_eq.mp h2
      rw [ite_eq_left hm] at hj
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq] at h3
      refine ⟨_, by rw [hj]; simpa using h3, ready_head h1, h1, ⟨hup, fun _ => hd⟩, fun _ => ⟨hp,
          hr⟩, fun _ => trivial, fun hx hN => ?_⟩
      rw [hj] at hN ⊢
      have hn : n ≤ N := by simpa using hN
      obtain ⟨hc, hR⟩ := ready_spec hi hn h1
      have hT : (c - dn) * 2 ^ PackedTest.E + up ≤ c * 2 ^ PackedTest.E + 2 ^ (PackedTest.K - 1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hup.le
      have := Rep.cons (arrs_ctx (F := (p, r)) ⟨hp, hr⟩ hn hR hx hc le_rfl) hT true (Rep.nil _)
      rw [Nat.zero_add, Nat.zero_shiftLeft, Nat.add_zero] at this
      rw [List.length_singleton, Nat.mul_one]
      exact this
    · rw [show Nat.beq (c &&& mask) val = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hm]
          at h
      rw [ite_eq_right hm] at hj
      refine ⟨0, by rw [hj]; exact h, ready_head h1, h1, ⟨hup, fun h =>
          absurd h hm⟩, fun h => absurd hj h, fun h => absurd hj h, fun _ _ => ?_⟩
      rw [hj]; exact Rep.nil _

end QED.FourLoop.LineTrace.PackedSound
