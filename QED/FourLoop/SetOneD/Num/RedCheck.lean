/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedPoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Kernel checks for matrices of rational functions

Rational functions of `t = d - 4` and `s` are given as entries `Ent`: a numerator, an integer and
the powers of some fixed polynomials in the denominator. The kernel multiplies all entries of a
matrix by one common denominator and forms sums of products.

* `systemK` checks the identities `C' + C D = B C + R` between matrices, with a remainder `R` of a
  given order in `t` (`systemK_ok`);
* `firstK` checks that a row of `C` is a combination of rows of `P`, to a given order in `t`
  (`firstK_ok`).
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-! ### Entries -/

/-- **A rational function**: numerator, integer and exponents of the factors in the denominator. -/
structure Ent where
  /-- The numerator. -/
  num : List (List ℤ)
  /-- The integer in the denominator. -/
  con : ℕ
  /-- The powers of the factors in the denominator. -/
  exp : List ℕ

/-- The entry zero. -/
def Ent.o : Ent := ⟨[], 1, []⟩

/-- The value of an entry. `F` is the list of the factors. -/
noncomputable def Ent.val (F : List (List (List ℤ))) (E : Ent) (t s : ℝ) : ℝ :=
  pv E.num t s / (E.con * mon F E.exp t s)

/-- The differences of exponents. -/
noncomputable def subE (e : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun a l ih x => List.rec (motive := fun _ => List ℕ) (a :: l)
      (fun b x _ => Nat.sub a b :: ih x) x) e

/-- The exponents `x` are at most the exponents `e`. -/
noncomputable def leE (e : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool)
    (fun x => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) x)
    (fun a _ ih x => List.rec (motive := fun _ => Bool) true
      (fun b x _ => Bool.and (Nat.ble b a) (ih x)) x) e

theorem mon_nil (F : List (List (List ℤ))) (t s : ℝ) : mon F [] t s = 1 := by cases F <;> rfl

theorem mon_sub (t s : ℝ) : ∀ (F : List (List (List ℤ))) (e x : List ℕ), leE e x = true →
    mon F x t s * mon F (subE e x) t s = mon F e t s
  | F, [], [], _ => by rw [show subE [] [] = [] from rfl, mon_nil, one_mul]
  | _, [], _ :: _, h => absurd h (by exact Bool.false_ne_true)
  | F, a :: e, [], _ => by rw [show subE (a :: e) [] = a :: e from rfl, mon_nil, one_mul]
  | [], a :: e, b :: x, _ => by simp [mon]
  | f :: F, a :: e, b :: x, h => by
    have h' : (Nat.ble b a && leE e x) = true := h
    rw [Bool.and_eq_true] at h'
    have h1 := mon_sub t s F e x h'.2
    have h2 : pv f t s ^ b * pv f t s ^ (a - b) = pv f t s ^ a := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_ble_eq_true h'.1)]
    change pv f t s ^ b * mon F x t s * (pv f t s ^ (a - b) * mon F (subE e x) t s) =
      pv f t s ^ a * mon F e t s
    rw [← h1, ← h2]
    ring

/-- The entry times the common denominator with the integer `k` and the exponents `e`. -/
noncomputable def Ent.cof (F : List (List (List ℤ))) (k : ℕ) (e : List ℕ) (E : Ent)
    (t s : ℝ) : ℝ :=
  pv E.num t s * (((k / E.con : ℕ) : ℝ) * mon F (subE e E.exp) t s)

/-- The denominator of the entry divides the common denominator. -/
noncomputable def Ent.ok (k : ℕ) (e : List ℕ) (E : Ent) : Bool :=
  Bool.and (leE e E.exp) (Nat.beq (Nat.mod k E.con) (nat_lit 0))

theorem Ent.val_eq {F : List (List (List ℤ))} {k : ℕ} {e : List ℕ} {E : Ent}
    (h : E.ok k e = true) (hk : k ≠ 0) {t s : ℝ} (h0 : mon F e t s ≠ 0) :
    E.val F t s = E.cof F k e t s / (k * mon F e t s) := by
  rw [Ent.ok, Bool.and_eq_true, Nat.beq_eq] at h
  have h1 := mon_sub t s F e E.exp h.1
  have h2 : E.con * (k / E.con) = k := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2)
  have h3 : (E.con : ℝ) * ((k / E.con : ℕ) : ℝ) = k := by exact_mod_cast h2
  have h4 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [← h1] at h0 ⊢
  rw [← h3] at h4 ⊢
  have h5 := left_ne_zero_of_mul h0
  have h6 := right_ne_zero_of_mul h0
  have h7 := left_ne_zero_of_mul h4
  have h8 := right_ne_zero_of_mul h4
  rw [Ent.val, Ent.cof]
  field_simp

/-! ### Lists -/

/-- Applies the operation `g` to all members of a list. -/
noncomputable def mapK {α β : Type} (g : α → (β → Bool) → Bool) (l : List α) :
    (List β → Bool) → Bool :=
  List.rec (motive := fun _ => (List β → Bool) → Bool) (fun c => c [])
    (fun a _ ih c => g a fun b => ih fun m => c (b :: m)) l

theorem mapK_ok {α β : Type} {g : α → (β → Bool) → Bool} {S : β → α → Prop} : ∀ {l : List α},
    (∀ a ∈ l, ∀ c, g a c = true → ∃ b, c b = true ∧ S b a) → ∀ c, mapK g l c = true →
      ∃ m, c m = true ∧ List.Forall₂ S m l
  | [], _, _, h => ⟨[], h, .nil⟩
  | a :: l, H, c, h => by
    have h' : g a (fun b => mapK g l fun m => c (b :: m)) = true := h
    obtain ⟨b, h1, h2⟩ := H a List.mem_cons_self _ h'
    obtain ⟨m, h3, h4⟩ := mapK_ok (fun a ha => H a (List.mem_cons_of_mem _ ha)) _ h1
    exact ⟨b :: m, h3, .cons h2 h4⟩

/-- The member of a list with the number `n`, or `x`. -/
noncomputable def nth {α : Type} (x : α) (l : List α) : ℕ → α :=
  List.rec (motive := fun _ => ℕ → α) (fun _ => x)
    (fun a _ ih n => Nat.rec (motive := fun _ => α) a (fun n _ => ih n) n) l

theorem nth_eq {α : Type} (x : α) : ∀ (l : List α) (n : ℕ), nth x l n = l.getD n x
  | [], _ => by simp [nth]
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => (nth_eq x l n).trans (by simp)

theorem forall₂_getD {α β : Type} {S : β → α → Prop} {m : List β} {l : List α}
    (h : List.Forall₂ S m l) {x : β} {y : α} (h0 : S x y) (n : ℕ) :
    S (m.getD n x) (l.getD n y) := by
  induction h generalizing n with
  | nil => simpa using h0
  | cons h1 _ ih =>
    cases n with
    | zero => simpa using h1
    | succ n => simpa using ih n

/-! ### Products and rows -/

/-- Multiplies `a` by the power `k` of `p`. -/
noncomputable def powK (M : ℕ) (p : Po) (k : ℕ) : Po → (Po → Bool) → Bool :=
  Nat.rec (motive := fun _ => Po → (Po → Bool) → Bool) (fun a c => c a)
    (fun _ ih a c => mulK M a p fun a => ih a c) k

/-- Multiplies `a` by powers of the members of a list. -/
noncomputable def monK (M : ℕ) (F : List Po) : List ℕ → Po → (Po → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → Po → (Po → Bool) → Bool) (fun _ a c => c a)
    (fun p _ ih e a c => List.rec (motive := fun _ => Bool) (c a)
      (fun k e _ => powK M p k a fun a => ih e a c) e) F

/-- The entry times the common denominator. -/
noncomputable def entK (X Y M N : ℕ) (F : List Po) (k : ℕ) (e : List ℕ) (E : Ent)
    (c : Po → Bool) : Bool :=
  Bool.and (E.ok k e) (loadK X Y M N E.num fun p =>
    cif Nat.beq p.n (nat_lit 0) then c .o else
      force (Nat.div k E.con) fun k => monK M F (subE e E.exp) (.nat k) fun q => mulK M p q c)

/-- Adds `a` times the row `r` to the row `u`. -/
noncomputable def axpyK (M : ℕ) (a : Po) (r : List Po) : List Po → (List Po → Bool) → Bool :=
  List.rec (motive := fun _ => List Po → (List Po → Bool) → Bool) (fun u c => c u)
    (fun p _ ih u c => List.rec (motive := fun _ => Bool)
      (mulK M a p fun q => ih [] fun v => c (q :: v))
      (fun x u _ => cif Nat.beq p.n (nat_lit 0) then ih u fun v => c (x :: v) else
        mulK M a p fun q => addK x q fun q => ih u fun v => c (q :: v)) u) r

/-- Adds the sum of `a x_i` times the row `i` of `m`, for `i < n`, to the row `u`. -/
noncomputable def sumK (M : ℕ) (a : Po) (x : List Po) (m : List (List Po)) (n : ℕ) :
    List Po → (List Po → Bool) → Bool :=
  Nat.rec (motive := fun _ => List Po → (List Po → Bool) → Bool) (fun u c => c u)
    (fun i ih u c => cif Nat.beq (nth .o x i).n (nat_lit 0) then ih u c else
      mulK M a (nth .o x i) fun b => axpyK M b (nth [] m i) u fun u => ih u c) n

/-- The members of a row are divisible by the powers of `t` in the list `j`. -/
noncomputable def testK (S D B : ℕ) (j : List ℕ) : List Po → Bool :=
  List.rec (motive := fun _ => List Po → Bool) (fun _ => true)
    (fun i _ ih u => List.rec (motive := fun _ => Bool) true (fun p u _ =>
      Bool.and (Nat.beq (Nat.mod p.v (Nat.shiftLeft (nat_lit 1) (Nat.mul S i))) (nat_lit 0))
        (Bool.and (Nat.blt p.e D) (Bool.and (Nat.blt (Nat.mul (nat_lit 2) p.n) B) (ih u)))) u) j

section

variable {W D J : ℕ}

/-- The numbers of a row represent the functions `f`. -/
def RowRp (W D J : ℕ) (u : List Po) (f : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ b, Rp W D J (u.getD b .o) (f b)

theorem powK_ok {p : Po} {f : ℝ → ℝ → ℝ} (hp : Rp W D J p f) : ∀ (k : ℕ) {a : Po}
    {g : ℝ → ℝ → ℝ}, Rp W D J a g → Gives W D J (powK (2 ^ (W * D * J)) p k a) (g * f ^ k)
  | 0, a, g, ha => fun c h => ⟨a, h, by simpa using ha⟩
  | k + 1, a, g, ha => fun c h => by
    obtain ⟨q, h1, h2⟩ := mulK_ok ha hp (fun a => powK (2 ^ (W * D * J)) p k a c) h
    obtain ⟨q', h3, h4⟩ := powK_ok hp k h2 _ h1
    exact ⟨q', h3, by rwa [pow_succ', ← mul_assoc]⟩

theorem monK_ok {Fq : List Po} {F : List (List (List ℤ))}
    (hF : List.Forall₂ (fun q f => Rp W D J q (pv f)) Fq F) : ∀ (e : List ℕ) {a : Po}
    {g : ℝ → ℝ → ℝ}, Rp W D J a g → Gives W D J (monK (2 ^ (W * D * J)) Fq e a) (g * mon F e) := by
  induction hF with
  | nil => exact fun e a g ha c h => ⟨a, h, ha.of_eq fun t s => by simp [mon]⟩
  | @cons p f Fq F hp _ ih =>
    rintro (_ | ⟨k, e⟩) a g ha c h
    · exact ⟨a, h, ha.of_eq fun t s => by simp [mon]⟩
    · obtain ⟨q, h1, h2⟩ := powK_ok hp k ha (fun a => monK (2 ^ (W * D * J)) Fq e a c) h
      obtain ⟨q', h3, h4⟩ := ih e h2 _ h1
      exact ⟨q', h3, h4.of_eq fun t s => by simp [mon, mul_assoc]⟩

theorem entK_ok {Fq : List Po} {F : List (List (List ℤ))}
    (hF : List.Forall₂ (fun q f => Rp W D J q (pv f)) Fq F) (k : ℕ) (e : List ℕ) (E : Ent)
    (c : Po → Bool) (h : entK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) Fq
        k
      e E c = true) : ∃ q, c q = true ∧ (Rp W D J q (E.cof F k e) ∧ E.ok k e = true) := by
  rw [entK, Bool.and_eq_true] at h
  obtain ⟨p, h1, h2⟩ := loadK_ok E.num _ h.2
  rcases QED.DimReg.GaussCert.cond_true h1 with ⟨h3, h4⟩ | ⟨-, h4⟩
  · refine ⟨_, h4, Rp.zero.of_eq fun t s => ?_, h.1⟩
    have h5 := congrFun (congrFun (h2.eq_zero (Nat.eq_of_beq_eq_true h3)) t) s
    rw [Ent.cof, h5]
    simp
  · rw [force_eq] at h4
    obtain ⟨q, h5, h6⟩ := monK_ok hF _ (nat_ok _) _ h4
    obtain ⟨q', h7, h8⟩ := mulK_ok h2 h6 _ h5
    exact ⟨q', h7, h8, h.1⟩

theorem axpyK_ok {a : Po} {g : ℝ → ℝ → ℝ} (ha : Rp W D J a g) : ∀ (r u : List Po)
    {f h : ℕ → ℝ → ℝ → ℝ}, RowRp W D J r f → RowRp W D J u h → ∀ c,
      axpyK (2 ^ (W * D * J)) a r u c = true →
        ∃ v, c v = true ∧ RowRp W D J v fun b => h b + g * f b
  | [], u, f, h, hr, hu, c, H => ⟨u, H, fun b => (hu b).of_eq fun t s => by
      have h1 := (hr b).eq_zero (by simp [Po.o])
      simp [h1]⟩
  | p :: r, [], f, h, hr, hu, c, H => by
    have H' : mulK (2 ^ (W * D * J)) a ((p :: r).getD 0 .o)
      (fun q => axpyK (2 ^ (W * D * J)) a r [] fun v => c (q :: v)) = true := H
    obtain ⟨q, h1, h2⟩ := mulK_ok ha (hr 0) _ H'
    obtain ⟨v, h3, h4⟩ := axpyK_ok ha r [] (f := fun b => f (b + 1)) (h := fun b => h (b + 1))
      (fun b => by simpa using hr (b + 1)) (fun b => by simpa using hu (b + 1)) _ h1
    refine ⟨q :: v, h3, fun b => ?_⟩
    cases b with
    | zero =>
      have h5 := (hu 0).eq_zero (by simp [Po.o])
      exact Rp.of_eq (by simpa using h2) fun t s => by simp [h5]
    | succ b => simpa using h4 b
  | p :: r, x :: u, f, h, hr, hu, c, H => by
    have ih := fun c => axpyK_ok ha r u (f := fun b => f (b + 1)) (h := fun b => h (b + 1))
      (fun b => by simpa using hr (b + 1)) (fun b => by simpa using hu (b + 1)) c
    rcases QED.DimReg.GaussCert.cond_true H with ⟨h1, h2⟩ | ⟨-, h2⟩
    · obtain ⟨v, h3, h4⟩ := ih _ h2
      refine ⟨x :: v, h3, fun b => ?_⟩
      cases b with
      | zero =>
        have h5 := (hr 0).eq_zero (by simpa using Nat.eq_of_beq_eq_true h1)
        exact Rp.of_eq (by simpa using hu 0) fun t s => by simp [h5]
      | succ b => simpa using h4 b
    · obtain ⟨q, h1, h2⟩ := mulK_ok ha (hr 0) _ h2
      obtain ⟨q', h5, h6⟩ := addK_ok (hu 0) h2 _ h1
      obtain ⟨v, h3, h4⟩ := ih _ h5
      refine ⟨q' :: v, h3, fun b => ?_⟩
      cases b with
      | zero => simpa using h6
      | succ b => simpa using h4 b

theorem sumK_ok {a : Po} {g : ℝ → ℝ → ℝ} (ha : Rp W D J a g) {x : List Po} {m : List (List Po)}
    {f : ℕ → ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ → ℝ → ℝ} (hx : RowRp W D J x f)
    (hm : ∀ i, RowRp W D J (m.getD i []) (w i)) : ∀ (n : ℕ) {u : List Po} {h : ℕ → ℝ → ℝ → ℝ},
      RowRp W D J u h → ∀ c, sumK (2 ^ (W * D * J)) a x m n u c = true →
        ∃ v, c v = true ∧ RowRp W D J v fun b => h b + ∑ i ∈ Finset.range n, g * f i * w i b
  | 0, u, h, hu, c, H => ⟨u, H, fun b => (hu b).of_eq fun t s => by simp⟩
  | n + 1, u, h, hu, c, H => by
    rcases QED.DimReg.GaussCert.cond_true H with ⟨h1, h2⟩ | ⟨-, h2⟩
    · obtain ⟨v, h3, h4⟩ := sumK_ok ha hx hm n hu _ h2
      rw [nth_eq] at h1
      have h5 := (hx n).eq_zero (Nat.eq_of_beq_eq_true h1)
      exact ⟨v, h3, fun b => (h4 b).of_eq fun t s => by simp [Finset.sum_range_succ, h5]⟩
    · rw [nth_eq, nth_eq] at h2
      obtain ⟨q, h3, h4⟩ := mulK_ok ha (hx n) _ h2
      obtain ⟨v, h5, h6⟩ := axpyK_ok h4 _ _ (hm n) hu _ h3
      obtain ⟨v', h7, h8⟩ := sumK_ok ha hx hm n h6 _ h5
      exact ⟨v', h7, fun b => (h8 b).of_eq fun t s => by
        simp [Finset.sum_range_succ]; ring⟩

theorem testK_ok : ∀ {j : List ℕ} {u : List Po} {f : ℕ → ℝ → ℝ → ℝ},
    testK (W * D) D (2 ^ W) j u = true → RowRp W D J u f → (∀ i ∈ j, i ≤ J) →
      ∀ b < j.length, ∃ l : List (ℕ × ℕ × ℤ), ∀ t s, f b t s = t ^ j.getD b 0 * evL l (s - 1) t
  | [], _, _, _, _, _, b, hb => absurd hb (Nat.not_lt_zero b)
  | i :: j, [], f, _, hu, _, b, _ => ⟨[], fun t s => by
      have h1 := (hu b).eq_zero (by simp [Po.o])
      simp [h1]⟩
  | i :: j, p :: u, f, h, hu, hj, b, hb => by
    have h' : (Nat.beq (p.v % 1 <<< (W * D * i)) 0 && (Nat.blt p.e D && (Nat.blt (2 * p.n) (2 ^ W)
        &&
      testK (W * D) D (2 ^ W) j u))) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.one_shiftLeft] at h'
    obtain ⟨h1, h2, h3, h4⟩ := h'
    rw [List.forall_mem_cons] at hj
    cases b with
    | zero =>
      simpa using (hu 0).divisible hj.1 (Nat.dvd_of_mod_eq_zero (by simpa using h1))
        (by simpa using h2) (by simpa using h3)
    | succ b =>
      simpa using testK_ok (f := fun b => f (b + 1)) h4 (fun b => by simpa using hu (b + 1)) hj.2 b
        (by simpa using hb)

end

/-! ### The checks -/

/-- The coefficients of the derivative, where the first exponent is `k`. -/
def dFrom (k : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: r => (k * c) :: dFrom (k + 1) r

/-- The derivative with respect to `s`. -/
def dS (p : List (List ℤ)) : List (List ℤ) := p.map fun r => dFrom 1 r.tail

/-- The data of a system: `C' + C D = B C + R` with `C = U / q`, where `q` contains the power `τ`
of `t`, and rows of `B` with their own denominators. -/
structure Sys where
  /-- The factors of the denominators. The first is `t`. -/
  F : List (List (List ℤ))
  /-- The integer of the common denominator of `D`. -/
  dk : ℕ
  /-- The exponents of the common denominator of `D`. -/
  de : List ℕ
  /-- The matrix `D`. -/
  dm : List (List Ent)
  /-- The integer of the denominator of `C`. -/
  qk : ℕ
  /-- The exponents of the denominator of `C`, without the power of `t`. -/
  qe : List ℕ
  /-- The denominator of `C` without the power of `t`, written out. -/
  q : List (List ℤ)
  /-- The numerators of `C`. -/
  U : List (List (List (List ℤ)))
  /-- The integers of the denominators of `B`. -/
  bk : List ℕ
  /-- The exponents of the denominators of `B`. -/
  be : List (List ℕ)
  /-- The numerators of `B`. -/
  bm : List (List (List (List ℤ)))

/-- The identity for one row. -/
noncomputable def rowK (X Y M N S D n m : ℕ) (A : Sys) (j : List ℕ) (F : List Po) (δ q q' : Po)
    (Ds Us : List (List Po)) (i : ℕ) : Bool :=
  monK M F (nth [] A.be i) (.nat (nth (nat_lit 0) A.bk i)) fun e =>
  mulK M e δ fun eδ => mulK M eδ q fun c₁ => mulK M eδ q' fun c₂ => negK N c₂ fun c₂ =>
  mulK M e q fun c₃ => mulK M δ q fun c₄ => negK N c₄ fun c₄ =>
  mapK (fun p => loadK X Y M N (dS p)) (nth [] A.U i) fun u' =>
  mapK (loadK X Y M N) (nth [] A.bm i) fun b =>
  axpyK M c₁ u' [] fun a => axpyK M c₂ (nth [] Us i) a fun a =>
  sumK M c₃ (nth [] Us i) Ds m a fun a => sumK M c₄ b Us n a fun a => testK S D (Nat.pred X) j a

/-- **The check of a system** with `n` rows and `m` columns, to the orders `j` in `t`. -/
noncomputable def systemK (W D J n m : ℕ) (A : Sys) (j : List ℕ) : Bool :=
  force (Nat.succ (Nat.shiftLeft (nat_lit 1) W)) fun X => force (Nat.mul W D) fun S =>
  force (Nat.shiftLeft (nat_lit 1) S) fun Y =>
  force (Nat.shiftLeft (nat_lit 1) (Nat.mul S J)) fun M => force (Nat.sub M (nat_lit 1)) fun N =>
  mapK (loadK X Y M N) A.F fun F =>
  monK M F A.de (.nat A.dk) fun δ => monK M F A.qe (.nat A.qk) fun q =>
  loadK X Y M N (dS A.q) fun q' =>
  mapK (mapK (entK X Y M N F A.dk A.de)) A.dm fun Ds =>
  mapK (mapK (loadK X Y M N)) A.U fun Us =>
  Nat.rec (motive := fun _ => Bool) true
    (fun i ih => Bool.and (rowK X Y M N S D n m A j F δ q q' Ds Us i) ih) n

/-- The numerator of the remainder in the row `i` and the column `b`. -/
noncomputable def Sys.rem (A : Sys) (n m i b : ℕ) (t s : ℝ) : ℝ :=
  A.bk.getD i 0 * mon A.F (A.be.getD i []) t s * (A.dk * mon A.F A.de t s) *
      (A.qk * mon A.F A.qe t s * pv (dS ((A.U.getD i []).getD b [])) t s -
        pv (dS A.q) t s * pv ((A.U.getD i []).getD b []) t s) +
    ∑ a ∈ Finset.range m, A.bk.getD i 0 * mon A.F (A.be.getD i []) t s *
      (A.qk * mon A.F A.qe t s) * pv ((A.U.getD i []).getD a []) t s *
        ((A.dm.getD a []).getD b .o).cof A.F A.dk A.de t s -
    ∑ k ∈ Finset.range n, A.dk * mon A.F A.de t s * (A.qk * mon A.F A.qe t s) *
      pv ((A.bm.getD i []).getD k []) t s * pv ((A.U.getD k []).getD b []) t s

theorem dS_nil : dS [] = [] := rfl

section

variable {W D J : ℕ}

theorem load_row (l : List (List (List ℤ))) (c : List Po → Bool)
    (h : mapK (loadK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1)) l c =
        true) :
    ∃ u, c u = true ∧ RowRp W D J u fun b => pv (l.getD b []) := by
  obtain ⟨u, h1, h2⟩ := mapK_ok (S := fun q p => Rp W D J q (pv p))
    (fun a _ c h => loadK_ok a c h) c h
  exact ⟨u, h1, fun b => forall₂_getD h2 Rp.zero b⟩

theorem load_mat (l : List (List (List (List ℤ)))) (c : List (List Po) → Bool)
    (h : mapK (mapK (loadK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1))) l c
        =
      true) :
    ∃ u, c u = true ∧ ∀ i, RowRp W D J (u.getD i []) fun b => pv ((l.getD i []).getD b []) := by
  obtain ⟨u, h1, h2⟩ := mapK_ok (S := fun q p => RowRp W D J q fun b => pv (p.getD b []))
    (fun a _ c h => load_row a c h) c h
  exact ⟨u, h1, fun i => forall₂_getD h2
    (fun b => Rp.of_eq (by simpa using Rp.zero) fun t s => by simp) i⟩

theorem Ent.cof_o (F : List (List (List ℤ))) (k : ℕ) (e : List ℕ) : Ent.o.cof F k e = 0 := by
  funext t s; simp [Ent.cof, Ent.o]

theorem ent_mat {Fq : List Po} {F : List (List (List ℤ))}
    (hF : List.Forall₂ (fun q f => Rp W D J q (pv f)) Fq F) (k : ℕ) (e : List ℕ)
    (l : List (List Ent)) (c : List (List Po) → Bool)
    (h : mapK (mapK (entK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) Fq k
        e)) l
      c = true) :
    ∃ u, c u = true ∧ (∀ i, RowRp W D J (u.getD i []) fun b =>
      ((l.getD i []).getD b .o).cof F k e) ∧ ∀ r ∈ l, ∀ E ∈ r, E.ok k e = true := by
  obtain ⟨u, h1, h2⟩ := mapK_ok (S := fun q r => List.Forall₂
      (fun q E => Rp W D J q (E.cof F k e) ∧ E.ok k e = true) q r)
    (fun r _ c h => mapK_ok (fun E _ c h => entK_ok hF k e E c h) c h) c h
  refine ⟨u, h1, fun i b => ?_, fun r hr E hE => ?_⟩
  · have h3 := forall₂_getD (S := fun (q : List Po) (r : List Ent) => ∀ b,
      Rp W D J (q.getD b .o) ((r.getD b .o).cof F k e))
      (h2.imp fun q r h b => forall₂_getD (h.imp fun _ _ h => h.1)
        (by rw [Ent.cof_o]; exact Rp.zero) b) (x := []) (y := [])
      (fun b => by simpa [Ent.cof_o] using Rp.zero) i
    exact h3 b
  · obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hr
    have h3 := List.forall₂_iff_get.1 h2
    have h4 := List.forall₂_iff_get.1 (h3.2 n (h3.1 ▸ hn) hn)
    obtain ⟨n', hn', rfl⟩ := List.mem_iff_getElem.1 hE
    exact (h4.2 n' (h4.1 ▸ hn') hn').2

theorem rowK_ok {n m : ℕ} {A : Sys} {j : List ℕ} {F : List Po} {δ q q' : Po}
    {Ds Us : List (List Po)} {i : ℕ}
    (hF : List.Forall₂ (fun q f => Rp W D J q (pv f)) F A.F)
    (hδ : Rp W D J δ ((fun _ _ => (A.dk : ℝ)) * mon A.F A.de))
    (hq : Rp W D J q ((fun _ _ => (A.qk : ℝ)) * mon A.F A.qe)) (hq' : Rp W D J q' (pv (dS A.q)))
    (hD : ∀ i, RowRp W D J (Ds.getD i []) fun b => ((A.dm.getD i []).getD b .o).cof A.F A.dk A.de)
    (hU : ∀ i, RowRp W D J (Us.getD i []) fun b => pv ((A.U.getD i []).getD b []))
    (hj : ∀ i ∈ j, i ≤ J)
    (h : rowK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) (W * D) D n m A j F
      δ q q' Ds Us i = true) :
    ∀ b < j.length, ∃ l : List (ℕ × ℕ × ℤ), ∀ t s,
      A.rem n m i b t s = t ^ j.getD b 0 * evL l (s - 1) t := by
  rw [rowK, nth_eq, nth_eq, nth_eq, nth_eq, nth_eq] at h
  obtain ⟨e, h, he⟩ := monK_ok hF _ (nat_ok _) _ h
  obtain ⟨eδ, h, heδ⟩ := mulK_ok he hδ _ h
  obtain ⟨c₁, h, h1⟩ := mulK_ok heδ hq _ h
  obtain ⟨c₂, h, h2⟩ := mulK_ok heδ hq' _ h
  obtain ⟨c₂', h, h2'⟩ := negK_ok h2 _ h
  obtain ⟨c₃, h, h3⟩ := mulK_ok he hq _ h
  obtain ⟨c₄, h, h4⟩ := mulK_ok hδ hq _ h
  obtain ⟨c₄', h, h4'⟩ := negK_ok h4 _ h
  obtain ⟨u', h, hu'⟩ := mapK_ok (S := fun q p => Rp W D J q (pv (dS p)))
    (fun a _ c h => loadK_ok (dS a) c h) _ h
  obtain ⟨b, h, hb⟩ := load_row _ _ h
  have hu : RowRp W D J u' fun b => pv (dS ((A.U.getD i []).getD b [])) :=
    fun b => forall₂_getD hu' Rp.zero b
  obtain ⟨a₁, h, ha₁⟩ := axpyK_ok h1 _ _ (h := fun _ => 0) hu (fun b => by simpa using Rp.zero) _ h
  obtain ⟨a₂, h, ha₂⟩ := axpyK_ok h2' _ _ (hU i) ha₁ _ h
  obtain ⟨a₃, h, ha₃⟩ := sumK_ok h3 (hU i) hD m ha₂ _ h
  obtain ⟨a₄, h, ha₄⟩ := sumK_ok h4' hb hU n ha₃ _ h
  intro b hb'
  obtain ⟨l, hl⟩ := testK_ok h ha₄ hj b hb'
  refine ⟨l, fun t s => ?_⟩
  rw [← hl, Sys.rem]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Finset.sum_apply, Pi.zero_apply, neg_mul,
    Finset.sum_neg_distrib]
  ring

/-- **What the check of a system proves.** The numerator of each remainder is a power of `t` times
a polynomial, and all denominators of `D` divide the common one. -/
theorem systemK_ok {n m : ℕ} {A : Sys} {j : List ℕ} (h : systemK W D J n m A j = true)
    (hj : ∀ i ∈ j, i ≤ J) :
    (∀ r ∈ A.dm, ∀ E ∈ r, E.ok A.dk A.de = true) ∧
    ∀ i < n, ∀ b < j.length, ∃ l : List (ℕ × ℕ × ℤ), ∀ t s,
      A.rem n m i b t s = t ^ j.getD b 0 * evL l (s - 1) t := by
  simp only [systemK, force_eq] at h
  simp only [Nat.shiftLeft_eq', Nat.one_shiftLeft, Nat.mul_eq, Nat.sub_eq,
    Nat.succ_eq_add_one] at h
  obtain ⟨F, h, hF⟩ := mapK_ok (S := fun q p => Rp W D J q (pv p))
    (fun a _ c h => loadK_ok a c h) _ h
  obtain ⟨δ, h, hδ⟩ := monK_ok hF _ (nat_ok _) _ h
  obtain ⟨q, h, hq⟩ := monK_ok hF _ (nat_ok _) _ h
  obtain ⟨q', h, hq'⟩ := loadK_ok _ _ h
  obtain ⟨Ds, h, hD, hE⟩ := ent_mat hF _ _ _ _ h
  obtain ⟨Us, h, hU⟩ := load_mat _ _ h
  refine ⟨hE, fun i hi => ?_⟩
  have key : ∀ n' ≤ n, Nat.rec (motive := fun _ => Bool) true (fun i ih => Bool.and
      (rowK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) (W * D) D n m A j F
          δ q q'
        Ds Us i) ih) n' = true → ∀ i < n', rowK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J))
          (2 ^ (W * D * J) - 1) (W * D) D n m A j F δ q q' Ds Us i = true := by
    intro n'
    induction n' with
    | zero => exact fun _ _ i hi => absurd hi i.not_lt_zero
    | succ n' ih =>
      intro hn h i hi
      have h' := (Bool.and_eq_true _ _).mp h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact ih (Nat.le_of_succ_le hn) h'.2 i hi
      · exact h'.1
  exact rowK_ok hF hδ hq hq' hD hU hj (key n le_rfl h i hi)

/-- **The check of the first row**: `q Σ χ_w P_w - χ_0 π U` has the orders `j` in `t`, where the
rows `P_w` are multiplied by the common denominator with the integer `k` and the exponents `e`, and
`π` is this denominator with the exponents `e'`. -/
noncomputable def firstK (W D J n : ℕ) (F : List (List (List ℤ))) (k : ℕ) (e e' : List ℕ)
    (P : List (List Ent)) (qk : ℕ) (qe : List ℕ) (χ : List (List (List ℤ)))
    (U : List (List (List ℤ))) (j : List ℕ) : Bool :=
  force (Nat.succ (Nat.shiftLeft (nat_lit 1) W)) fun X => force (Nat.mul W D) fun S =>
  force (Nat.shiftLeft (nat_lit 1) S) fun Y =>
  force (Nat.shiftLeft (nat_lit 1) (Nat.mul S J)) fun M => force (Nat.sub M (nat_lit 1)) fun N =>
  mapK (loadK X Y M N) F fun F =>
  monK M F e' (.nat k) fun π => monK M F qe (.nat qk) fun q =>
  mapK (loadK X Y M N) χ fun χ =>
  mapK (mapK (entK X Y M N F k e)) P fun Ps =>
  mapK (loadK X Y M N) U fun U =>
  mulK M (nth .o χ (nat_lit 0)) π fun a => negK N a fun a =>
  sumK M q χ Ps n [] fun u => axpyK M a U u fun u => testK S D (Nat.pred X) j u

/-- **What the check of the first row proves.** -/
theorem firstK_ok {n : ℕ} {F : List (List (List ℤ))} {k : ℕ} {e e' : List ℕ} {P : List (List Ent)}
    {qk : ℕ} {qe : List ℕ} {χ : List (List (List ℤ))} {U : List (List (List ℤ))} {j : List ℕ}
    (h : firstK W D J n F k e e' P qk qe χ U j = true) (hj : ∀ i ∈ j, i ≤ J) :
    (∀ r ∈ P, ∀ E ∈ r, E.ok k e = true) ∧
    ∀ b < j.length, ∃ l : List (ℕ × ℕ × ℤ), ∀ t s,
      ∑ w ∈ Finset.range n, qk * mon F qe t s * pv (χ.getD w []) t s *
        ((P.getD w []).getD b .o).cof F k e t s -
      pv (χ.getD 0 []) t s * (k * mon F e' t s) * pv (U.getD b []) t s =
        t ^ j.getD b 0 * evL l (s - 1) t := by
  simp only [firstK, force_eq] at h
  simp only [Nat.shiftLeft_eq', Nat.one_shiftLeft, Nat.mul_eq, Nat.sub_eq,
    Nat.succ_eq_add_one] at h
  obtain ⟨F', h, hF⟩ := mapK_ok (S := fun q p => Rp W D J q (pv p))
    (fun a _ c h => loadK_ok a c h) _ h
  obtain ⟨π, h, hπ⟩ := monK_ok hF _ (nat_ok _) _ h
  obtain ⟨q, h, hq⟩ := monK_ok hF _ (nat_ok _) _ h
  obtain ⟨χ', h, hχ⟩ := load_row _ _ h
  obtain ⟨Ps, h, hP, hE⟩ := ent_mat hF _ _ _ _ h
  obtain ⟨U', h, hU⟩ := load_row _ _ h
  rw [nth_eq] at h
  obtain ⟨a, h, ha⟩ := mulK_ok (hχ 0) hπ _ h
  obtain ⟨a', h, ha'⟩ := negK_ok ha _ h
  obtain ⟨u, h, hu⟩ := sumK_ok hq hχ hP n (h := fun _ => 0) (u := [])
    (fun b => by simpa using Rp.zero) _ h
  obtain ⟨v, h, hv⟩ := axpyK_ok ha' _ _ hU hu _ h
  refine ⟨hE, fun b hb => ?_⟩
  obtain ⟨l, hl⟩ := testK_ok h hv hj b hb
  refine ⟨l, fun t s => ?_⟩
  rw [← hl]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Finset.sum_apply, Pi.zero_apply]
  ring

end

end QED.FourLoop.QuenchedLoop.Num.Red
