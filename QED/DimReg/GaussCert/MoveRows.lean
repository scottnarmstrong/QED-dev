/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Labels
public import QED.DimReg.GaussCert.Exchange

/-!
# Changes of the loop momenta as rows of a certificate

A change `m` of the loop momenta from the family `k` to the family `k'` and powers `w` of the
variables which are not mapped to lines give one relation for all labels with these powers. A
`Leaf` has the numbers which the kernel needs to write down this relation at a seed.

The seed `κ` is the label without its family. The terms are, in this order,

* the label itself, with the coefficient `D ^ r`, where `r` is the sum of the powers `w`;
* the term of the expansion `expn m.fs w` with the same powers `w`, if there is one. For a symmetry
  it can be the label itself, and then the two are merged into one term (`Leaf.terms`);
* the other terms of the expansion, each label once.

`MoveMap` has the leaves of one change, `MTab` has several changes, and `MTab.tab` is the table of
their relations. The finite check `MTab.ok` compares the leaves with the expansions.

* `LeafAt.fits`: the terms satisfy the conditions for certificates by rows;
* `LeafAt.sum_eq`: **the terms are a relation between the values**;
* `MoveMap.all`, `MTab.all`: both statements for tables.
-/

@[expose] public section

namespace QED.DimReg.GaussCert

open Finset
open QED.Algebra.RowCert
open QED.Algebra.CompactCert (force force_eq rec_eq dgt dgt_lt dgt_zero dgt_succ dgt_add_mul
  idx rep rep_eq land_rep land_split)

/-! ### Functions for the kernel -/

/-- The bounds of the digits: for the digits at even and at odd places a mask of the fields of
8 bits, the number `16` in each field, the numbers `15 - b` for the upper bounds `b` and
`16 - a` for the lower bounds `a`. -/
structure DigC where
  /-- `15` in each field, even places. -/
  f : Nat
  /-- `16` in each field, even places. -/
  m : Nat
  /-- The upper bounds, even places. -/
  hi : Nat
  /-- The lower bounds, even places. -/
  lo : Nat
  /-- `15` in each field, odd places. -/
  f' : Nat
  /-- `16` in each field, odd places. -/
  m' : Nat
  /-- The upper bounds, odd places. -/
  hi' : Nat
  /-- The lower bounds, odd places. -/
  lo' : Nat

/-- The test of one half of the digits. -/
def halfOk (m hi lo x : Nat) : Bool :=
  Bool.and (Nat.beq (Nat.land m (Nat.add x hi)) (nat_lit 0))
    (Nat.beq (Nat.land m (Nat.add x lo)) m)

/-- **The test of the digits.** The number `κ` is below `2 ^ v`. -/
def DigC.ok (c : DigC) (v κ : Nat) : Bool :=
  Bool.and (Nat.beq (Nat.shiftRight κ v) (nat_lit 0))
    (Bool.and (halfOk c.m c.hi c.lo (Nat.land c.f κ))
      (halfOk c.m' c.hi' c.lo' (Nat.land c.f' (Nat.shiftRight κ (nat_lit 4)))))

/-- The label with the powers of the lines: the digits with the mask `g.1` move up by `g.2.1` bits
and down by `g.2.2` bits. -/
def shiftDigs (C κ : Nat) (G : List (Nat × Nat × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) C (fun g _ ih =>
    Nat.add ih (Nat.shiftRight (Nat.shiftLeft (Nat.land κ g.1) g.2.1) g.2.2)) G

/-- The terms with the shifts `b - e`. -/
noncomputable def Terms.from (b : Nat) (t : Terms) : Terms :=
  Terms.rec (motive := fun _ => Terms) .nil (fun e a _ ih => .lin (Nat.sub b e) a ih)
    (fun e a j _ ih => .pw (Nat.sub b e) a j ih) t

/-- The data of the relation for one choice of the powers of the numerators. -/
structure Leaf where
  /-- The powers of the variables which are not mapped to lines, as digits. -/
  w : Nat
  /-- The bounds of the digits of the seed. -/
  c : DigC
  /-- The lowering of the term which can be the label itself. -/
  e : Nat
  /-- The word of `D ^ r`. -/
  a : Nat
  /-- The word of the coefficient of the term with the lowering `e`. -/
  a' : Nat
  /-- The word of the sum of these two coefficients. -/
  a'' : Nat
  /-- The other terms, with the lowerings as shifts. -/
  t : Terms

/-- The terms at the seed `κ`; `F` is the shift of the label itself, `b` is `U` plus the label with
the powers of the lines, minus the seed. -/
noncomputable def Leaf.at (l : Leaf) (F b : Nat) : Terms :=
  cif Nat.beq b (Nat.add F l.e) then .lin F l.a'' (Terms.from b l.t)
  else .lin F l.a (.lin (Nat.sub b l.e) l.a' (Terms.from b l.t))

/-- **The terms of the relation at the seed `κ`.** The number `C` contains `U`. -/
noncomputable def Leaf.terms (l : Leaf) (F C : Nat) (G : List (Nat × Nat × Nat)) (κ : Nat) :
    Terms :=
  force (Nat.sub (shiftDigs C κ G) κ) fun b => l.at F b

/-- The leaves of one change. The number of a leaf is read from its lowest bit on. -/
inductive LTab where
  /-- No leaf. -/
  | nil
  /-- A leaf. -/
  | leaf (l : Leaf)
  /-- The leaves with an even and with an odd number. -/
  | nd (l r : LTab)

/-- Numbers for the test of the seeds which are the same for all leaves of a change. -/
structure LineC where
  /-- `15` in each field, even places. -/
  f : Nat
  /-- `16` in each field, even places. -/
  m : Nat
  /-- The upper bounds without the powers of the numerators, even places. -/
  h : Nat
  /-- The lower bounds without the powers of the numerators, even places. -/
  q : Nat
  /-- `1` in the fields of the lines, even places. -/
  z : Nat
  /-- `15` in each field, odd places. -/
  f' : Nat
  /-- `16` in each field, odd places. -/
  m' : Nat
  /-- The upper bounds without the powers of the numerators, odd places. -/
  h' : Nat
  /-- The lower bounds without the powers of the numerators, odd places. -/
  q' : Nat
  /-- `1` in the fields of the lines, odd places. -/
  z' : Nat
  /-- `15` in the digits of the lines. -/
  u : Nat

/-- The rows of one change of the momenta. -/
structure MoveMap where
  /-- The number of the change in the list of the changes. -/
  i : ℕ
  /-- The shift of the label itself. -/
  F : Nat
  /-- `U`, the second family, and the digits of the variables which are not lines. -/
  C : Nat
  /-- The digits of the lines, see `shiftDigs`. -/
  G : List (Nat × Nat × Nat)
  /-- The numbers for the comparison of the leaves. -/
  c : LineC
  /-- The leaves. -/
  t : LTab

/-- The changes of a table. The lowest bits of the number of a relation belong to the number of the
change, and the higher bits are the number of the leaf. -/
inductive MTab where
  /-- No change. -/
  | nil
  /-- A change. -/
  | mp (M : MoveMap)
  /-- The changes with an even and with an odd number. -/
  | nd (l r : MTab)

/-- The table of the leaves of one change. -/
noncomputable def LTab.tab (v F C : Nat) (G : List (Nat × Nat × Nat)) (t : LTab) : Tab :=
  LTab.rec (motive := fun _ => Tab) .nil (fun l => .leaf (l.c.ok v) (l.terms F C G))
    (fun _ _ a b => .nd a b) t

/-- **The table of relations.** The seeds are below `2 ^ v`. -/
noncomputable def MTab.tab (v : Nat) (t : MTab) : Tab :=
  MTab.rec (motive := fun _ => Tab) .nil (fun M => M.t.tab v M.F M.C M.G)
    (fun _ _ a b => .nd a b) t

/-! ### The comparison with the expansion -/

/-- Adds the coefficient `x + y t` of the label `e` to the first member of the list, or in front of
the list. -/
def insT (e : ℕ) (x y : ℤ) : List (ℕ × ℤ × ℤ) → List (ℕ × ℤ × ℤ)
  | [] => [(e, x, y)]
  | u :: l => bif Nat.beq e u.1 then (e, x + u.2.1, y + u.2.2) :: l else (e, x, y) :: u :: l

/-- The terms of an expansion, one for each lowering, with coefficients `x + y t`. -/
def linT : List (ℕ × ℤ) → List (ℕ × ℤ × ℤ)
  | [] => []
  | u :: l => bif Nat.beq (u.1 % 16) 0 then insT (u.1 / 16) u.2 0 (linT l)
      else insT (u.1 / 16) 0 u.2 (linT l)

/-- The word of the coefficient `x + y t`. -/
def wordZ (x y : ℤ) : ℕ := (4611686020574904320 + (x * 4294967296 + y)).toNat

/-- The coefficients for which the word is right. -/
def smallZ (x y : ℤ) : Bool :=
  decide (-1073741824 ≤ x) && (decide (-32768 ≤ y) && decide (y < 32768))

/-- The terms `t` are the members of the list with other lowerings than `e₀`, with the opposite
sign. -/
def sameT (e₀ : ℕ) : List (ℕ × ℤ × ℤ) → Terms → Bool
  | [], .nil => true
  | [], .lin _ _ _ => false
  | _, .pw _ _ _ _ => false
  | u :: l, .nil => Nat.beq u.1 e₀ && sameT e₀ l .nil
  | u :: l, .lin e a r => bif Nat.beq u.1 e₀ then sameT e₀ l (.lin e a r) else
      Nat.beq e u.1 && (Nat.beq a (wordZ (-u.2.1) (-u.2.2)) &&
        (smallZ (-u.2.1) (-u.2.2) && sameT e₀ l r))

/-- The sum of the coefficients of the members with the lowering `e₀`. -/
def selfT (e₀ : ℕ) : List (ℕ × ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | u :: l => bif Nat.beq u.1 e₀ then (u.2.1 + (selfT e₀ l).1, u.2.2 + (selfT e₀ l).2)
      else selfT e₀ l

/-- The number of members. -/
def lenT : Terms → ℕ
  | .nil => 0
  | .lin _ _ r => lenT r + 1
  | .pw _ _ _ r => lenT r + 1

/-- The bounds for the digits at the places `2 i + s`. -/
def bnds (n s : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range n).map fun i => f (2 * i + s) * 2 ^ (8 * i)).sum

/-- The bounds of the digits of a seed: a variable which is not mapped to a line has the power
given by `w`, and the digits of the lines are between `r` and `13`. -/
def DigC.make (n n' : ℕ) (ls : List ℕ) (w r : ℕ) : DigC where
  f := rep 8 n * 15
  m := rep 8 n * 16
  hi := bnds n 0 fun a => if a ∈ ls then 2 else 9 + dgt w a
  lo := bnds n 0 fun a => if a ∈ ls then 16 - r else 10 + dgt w a
  f' := rep 8 n' * 15
  m' := rep 8 n' * 16
  hi' := bnds n' 1 fun a => if a ∈ ls then 2 else 9 + dgt w a
  lo' := bnds n' 1 fun a => if a ∈ ls then 16 - r else 10 + dgt w a

/-- The numbers for the lines `ls`. -/
def LineC.make (N : ℕ) (ls : List ℕ) : LineC where
  f := rep 8 ((N + 1) / 2) * 15
  m := rep 8 ((N + 1) / 2) * 16
  h := bnds ((N + 1) / 2) 0 fun a => if a ∈ ls then 2 else 9
  q := bnds ((N + 1) / 2) 0 fun a => if a ∈ ls then 16 else 10
  z := bnds ((N + 1) / 2) 0 fun a => if a ∈ ls then 1 else 0
  f' := rep 8 (N / 2) * 15
  m' := rep 8 (N / 2) * 16
  h' := bnds (N / 2) 1 fun a => if a ∈ ls then 2 else 9
  q' := bnds (N / 2) 1 fun a => if a ∈ ls then 16 else 10
  z' := bnds (N / 2) 1 fun a => if a ∈ ls then 1 else 0
  u := packD N fun a => if a ∈ ls then 15 else 0

/-- Two members of `LineC` agree. -/
def LineC.same (c d : LineC) : Bool :=
  Nat.beq c.f d.f && (Nat.beq c.m d.m && (Nat.beq c.h d.h && (Nat.beq c.q d.q &&
    (Nat.beq c.z d.z && (Nat.beq c.f' d.f' && (Nat.beq c.m' d.m' && (Nat.beq c.h' d.h' &&
      (Nat.beq c.q' d.q' && (Nat.beq c.z' d.z' && Nat.beq c.u d.u)))))))))

/-- The comparison of the bounds of a leaf with `DigC.make`, for the powers `w` with the sum
`r`. -/
def DigC.fit (c : DigC) (k : LineC) (w r : ℕ) : Bool :=
  Nat.beq c.f k.f && (Nat.beq c.m k.m && (Nat.beq c.f' k.f' && (Nat.beq c.m' k.m' &&
    (Nat.beq (Nat.land w k.u) 0 &&
    ((Nat.beq c.hi (Nat.add k.h (Nat.land k.f w)) &&
      Nat.beq (Nat.add c.lo (Nat.mul r k.z)) (Nat.add k.q (Nat.land k.f w))) &&
    (Nat.beq c.hi' (Nat.add k.h' (Nat.land k.f' (Nat.shiftRight w 4))) &&
      Nat.beq (Nat.add c.lo' (Nat.mul r k.z'))
        (Nat.add k.q' (Nat.land k.f' (Nat.shiftRight w 4)))))))))

/-- The positive part. -/
def posZ : ℤ → Nat
  | .ofNat n => n
  | .negSucc _ => 0

/-- The negative part. -/
def negZ : ℤ → Nat
  | .ofNat _ => 0
  | .negSucc n => Nat.succ n

/-- The number `a` is the word of `-x`, and `x` is small. -/
def isWord (a : Nat) (x : ℤ) : Bool :=
  Bool.and (Nat.beq (Nat.add a (Nat.mul (posZ x) (nat_lit 4294967296)))
    (Nat.add zeroW (Nat.mul (negZ x) (nat_lit 4294967296))))
    (Nat.ble (posZ x) (nat_lit 1073741824))

/-- **The comparison for an expansion without `t`**, in one pass. The number `E` is `16` times the
lowering of the term with the word `a'`, and `s` tells whether this term has occurred. -/
def fastT (E a' : Nat) (L : List (ℕ × ℤ)) : Terms → Bool → Bool :=
  List.rec (motive := fun _ => Terms → Bool → Bool)
    (fun t s => Terms.casesOn (motive := fun _ => Bool) t (Bool.or s (Nat.beq a' zeroW))
      (fun _ _ _ => false) fun _ _ _ _ => false)
    (fun u _ ih t s => cif Nat.beq u.1 E then
        Bool.and (isWord a' u.2) (Bool.and (Bool.not s) (ih t true))
      else Terms.casesOn (motive := fun _ => Bool) t false
        (fun e a r => Bool.and (Nat.beq (Nat.mul e (nat_lit 16)) u.1)
          (Bool.and (isWord a u.2) (ih r s))) fun _ _ _ _ => false) L

/-- The list of the lowerings with their coefficients, for an expansion without `t`. -/
def mapT (L : List (ℕ × ℤ)) : List (ℕ × ℤ × ℤ) := L.map fun u => (u.1 / 16, u.2, 0)

/-- The comparison for an expansion which can contain `t`. -/
def slowT (l : Leaf) (L : List (ℕ × ℤ)) : Bool :=
  let T := linT L
  let z := selfT l.e T
  L.all (fun u => Nat.ble (u.1 % 16) 1) && (smallZ (-z.1) (-z.2) &&
    (Nat.beq l.a' (wordZ (-z.1) (-z.2)) && sameT l.e T l.t))

/-- The pairs of digits which the entries of `G` move, for masks of `N` digits. -/
def pairsG (N : ℕ) (G : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  G.flatMap fun g => ((List.range N).filter fun a => Nat.beq (dgt g.1 a) 15).map fun a =>
    (a, a + g.2.1 / 4 - g.2.2 / 4)

/-- **The check of a leaf.** If `fr` is `false`, then no coefficient contains `t`. -/
def Leaf.ok (N : ℕ) (fr : Bool) (D : ℕ) (c : LineC) (fs : List (List (ℕ × ℤ))) (l : Leaf) : Bool :=
  force (digSum N l.w) fun r => Nat.ble r 6 && (Nat.blt l.w (16 ^ N) && (l.c.fit c l.w r &&
    (Nat.beq l.a (Nat.add zeroW (Nat.mul (Nat.pow D r) 4294967296)) &&
    (Nat.beq (Nat.add l.a'' zeroW) (Nat.add l.a l.a') && (Nat.ble (lenT l.t) 1022 &&
    cond fr (slowT l (expn fs l.w)) (fastT (l.e * 16) l.a' (expn fs l.w) l.t false))))))

/-- The check of all leaves of a change. -/
def LTab.ok (N : ℕ) (fr : Bool) (D : ℕ) (c : LineC) (fs : List (List (ℕ × ℤ))) : LTab → Bool
  | nil => true
  | leaf l => l.ok N fr D c fs
  | nd l r => l.ok N fr D c fs && r.ok N fr D c fs

/-- **The check of the rows of the change `m`.** The families are below `B`. -/
def MoveMap.ok (N B : ℕ) (fr : Bool) (m : Chg) (M : MoveMap) : Bool :=
  Nat.blt m.k B && (Nat.blt m.k' B &&
  (Nat.beq M.F ((m.k + 1) * 16 ^ N) &&
  (Nat.beq M.C (16 ^ N + (m.k' * 16 ^ N + packD N fun b =>
    bif (m.ls.map Prod.snd).contains b then 0 else 6)) &&
  (M.G.all (fun g => Nat.beq (g.2.1 % 4) 0 && (Nat.beq (g.2.2 % 4) 0 &&
    ((List.range N).all (fun a => Nat.beq (dgt g.1 a) 0 || (Nat.beq (dgt g.1 a) 15 &&
      Nat.ble (g.2.2 / 4) (a + g.2.1 / 4)))))) &&
  ((pairsG N M.G).isPerm m.ls && (M.c.same (LineC.make N (m.ls.map Prod.fst)) &&
    M.t.ok N fr m.D M.c m.fs))))))

/-- **The check of a table** for the changes `ms`. -/
def MTab.ok (N B : ℕ) (fr : Bool) (ms : List Chg) : MTab → Bool
  | nil => true
  | mp M => match ms[M.i]? with
    | some m => M.ok N B fr m
    | none => false
  | nd l r => l.ok N B fr ms && r.ok N B fr ms

/-! ### The words -/

section Words

variable {x y : ℤ}

theorem wordZ_spec (h : smallZ x y = true) : (dig1 (wordZ x y) : ℤ) = 2 ^ 30 + x ∧
    (digX (wordZ x y) : ℤ) = 2 ^ 15 + y ∧ digY (wordZ x y) = 32768 := by
  simp only [smallZ, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (wordZ x y : ℤ) = 4611686020574904320 + (x * 4294967296 + y) :=
    Int.toNat_of_nonneg (by omega)
  generalize wordZ x y = w at *
  have e1 : dig1 w = w / 4294967296 := Nat.shiftRight_eq_div_pow _ _
  have e2 : digY w = w / 65536 % 65536 := congrArg (· % 65536) (Nat.shiftRight_eq_div_pow _ _)
  have e3 : digX w = w % 65536 := rfl
  rw [e1, e2, e3]
  norm_num
  omega

theorem ev_wordZ (h : smallZ x y = true) {K : Type*} [CommRing K] (a b : K) :
    ev a b (wordPol (wordZ x y)) = x + y * a := by
  obtain ⟨h1, h2, h3⟩ := wordZ_spec h
  rw [ev_wordPol, h1, h2, h3]
  simp

theorem wordZ_zero : wordZ 0 0 = zeroW := by decide

end Words

/-! ### Sums over the terms -/

section Sums

variable {K : Type*} [CommRing K]

theorem insT_sum (x : K) (J : ℕ → K) (e : ℕ) (a b : ℤ) (l : List (ℕ × ℤ × ℤ)) :
    ((insT e a b l).map fun u => ((u.2.1 : K) + u.2.2 * x) * J u.1).sum =
      (a + b * x) * J e + (l.map fun u => ((u.2.1 : K) + u.2.2 * x) * J u.1).sum := by
  cases l with
  | nil => simp [insT]
  | cons u l =>
    rw [insT]
    cases h : Nat.beq e u.1 with
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true h
      simp only [Bool.cond_true, List.map_cons, List.sum_cons]
      push_cast
      ring
    | false => simp only [Bool.cond_false, List.map_cons, List.sum_cons]

theorem linT_sum (x : K) (J : ℕ → K) : ∀ L : List (ℕ × ℤ), (∀ u ∈ L, u.1 % 16 ≤ 1) →
    ((linT L).map fun u => ((u.2.1 : K) + u.2.2 * x) * J u.1).sum =
      (L.map fun u => (u.2 : K) * x ^ (u.1 % 16) * J (u.1 / 16)).sum
  | [], _ => rfl
  | u :: L, h => by
    have ih := linT_sum x J L fun v hv => h v (List.mem_cons_of_mem _ hv)
    have h1 := h u List.mem_cons_self
    rw [linT, List.map_cons, List.sum_cons, ← ih]
    cases h2 : Nat.beq (u.1 % 16) 0 with
    | true =>
      rw [Bool.cond_true, insT_sum, Nat.eq_of_beq_eq_true h2]
      simp
    | false =>
      have h3 : u.1 % 16 = 1 := by
        rw [← Bool.not_eq_true, Nat.beq_eq] at h2
        omega
      rw [Bool.cond_false, insT_sum, h3]
      simp

theorem mem_insT {Q : ℕ → Prop} {e : ℕ} {a b : ℤ} {l : List (ℕ × ℤ × ℤ)} (he : Q e)
    (hl : ∀ u ∈ l, Q u.1) : ∀ u ∈ insT e a b l, Q u.1 := by
  intro u hu
  cases l with
  | nil =>
    rw [insT, List.mem_singleton] at hu
    exact hu ▸ he
  | cons v l =>
    rw [insT] at hu
    cases h : Nat.beq e v.1 <;> rw [h] at hu
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact he
      · exact hl u hu
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact he
      · exact hl u (List.mem_cons_of_mem _ hu)

theorem mem_linT {Q : ℕ → Prop} : ∀ {L : List (ℕ × ℤ)}, (∀ u ∈ L, Q (u.1 / 16)) →
    ∀ u ∈ linT L, Q u.1
  | [], _ => fun u hu => absurd hu List.not_mem_nil
  | v :: L, h => by
    have ih := mem_linT fun v hv => h v (List.mem_cons_of_mem _ hv)
    have h1 := h v List.mem_cons_self
    rw [linT]
    cases Nat.beq (v.1 % 16) 0
    · exact mem_insT h1 ih
    · exact mem_insT h1 ih

theorem selfT_zero {e : ℕ} : ∀ {T : List (ℕ × ℤ × ℤ)}, (∀ u ∈ T, u.1 ≠ e) → selfT e T = (0, 0)
  | [], _ => rfl
  | u :: T, h => by
    have h1 : Nat.beq u.1 e = false := by
      rw [← Bool.not_eq_true, Nat.beq_eq]
      exact h u List.mem_cons_self
    rw [selfT, h1, Bool.cond_false, selfT_zero fun v hv => h v (List.mem_cons_of_mem _ hv)]

theorem selfT_snd {e : ℕ} : ∀ {T : List (ℕ × ℤ × ℤ)}, (∀ u ∈ T, u.2.2 = 0) → (selfT e T).2 = 0
  | [], _ => rfl
  | u :: T, h => by
    have ih := selfT_snd (e := e) fun v hv => h v (List.mem_cons_of_mem _ hv)
    rw [selfT]
    cases Nat.beq u.1 e
    · exact ih
    · simp [ih, h u List.mem_cons_self]

theorem from_len (b : ℕ) : ∀ t : Terms, (Terms.from b t).len = lenT t
  | .nil => rfl
  | .lin _ _ r => congrArg (· + 1) (from_len b r)
  | .pw _ _ _ r => congrArg (· + 1) (from_len b r)

/-- What a successful comparison says about the first terms. -/
theorem sameT_cons {e : ℕ} {u : ℕ × ℤ × ℤ} {T : List (ℕ × ℤ × ℤ)} {t : Terms}
    (h : sameT e (u :: T) t = true) : (u.1 = e ∧ sameT e T t = true) ∨
      (u.1 ≠ e ∧ smallZ (-u.2.1) (-u.2.2) = true ∧ ∃ r, sameT e T r = true ∧
        t = .lin u.1 (wordZ (-u.2.1) (-u.2.2)) r) := by
  cases t with
  | nil =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact .inl ⟨Nat.eq_of_beq_eq_true h1, h2⟩
  | pw => exact absurd h Bool.false_ne_true
  | lin s a r =>
    rw [sameT] at h
    cases h1 : Nat.beq u.1 e with
    | true =>
      rw [h1, Bool.cond_true] at h
      exact .inl ⟨Nat.eq_of_beq_eq_true h1, h⟩
    | false =>
      rw [h1, Bool.cond_false] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨h2, h3, h4, h5⟩ := h
      exact .inr ⟨fun h2 => by simp [h2] at h1, h4, r, h5,
        by rw [Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3]⟩

/-- The sum of the other terms. -/
theorem from_sum {e : ℕ} (I : ℕ → K) (x y : K) (U κ b : ℕ) : ∀ {T : List (ℕ × ℤ × ℤ)} {t : Terms},
    sameT e T t = true → (Terms.from b t).sum I x y U κ =
      (((selfT e T).1 : K) + (selfT e T).2 * x) * I (κ + (b - e) - U) -
        (T.map fun u => ((u.2.1 : K) + u.2.2 * x) * I (κ + (b - u.1) - U)).sum
  | [], t, h => by
    cases t with
    | nil => simp [Terms.from, Terms.sum, selfT]
    | lin => exact absurd h Bool.false_ne_true
    | pw => exact absurd h Bool.false_ne_true
  | u :: T, t, h => by
    rw [List.map_cons, List.sum_cons, selfT]
    rcases sameT_cons h with ⟨h1, h2⟩ | ⟨h1, h2, r, h3, rfl⟩
    · have h4 : Nat.beq u.1 e = true := by rw [Nat.beq_eq]; exact h1
      rw [from_sum I x y U κ b h2, h4, Bool.cond_true, ← h1]
      push_cast
      ring
    · have h4 : Nat.beq u.1 e = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
      have h5 : (Terms.from b (.lin u.1 (wordZ (-u.2.1) (-u.2.2)) r)).sum I x y U κ =
        ev x y (wordPol (wordZ (-u.2.1) (-u.2.2))) * I (κ + (b - u.1) - U) +
          (Terms.from b r).sum I x y U κ := rfl
      rw [h5, from_sum I x y U κ b h3, h4, Bool.cond_false, ev_wordZ h2]
      push_cast
      ring

/-- The condition on the words, for a box `B`. -/
theorem wordZ_box {x y : ℤ} (h : smallZ x y = true) {B : QED.Algebra.RowCert.Box}
    (hy : y = 0 ∨ B.D + 1 ≤ B.S) : (digX (wordZ x y) = 32768 ∨ B.D + 1 ≤ B.S) ∧
      digY (wordZ x y) = 32768 := by
  obtain ⟨-, h2, h3⟩ := wordZ_spec h
  refine ⟨hy.imp_left fun h0 => ?_, h3⟩
  rw [h0] at h2 ⊢
  norm_num at h2
  exact_mod_cast h2

theorem from_all {e : ℕ} {G : ℕ → Prop} {B : QED.Algebra.RowCert.Box} {U κ b : ℕ} :
    ∀ {T : List (ℕ × ℤ × ℤ)} {t : Terms}, sameT e T t = true →
      (∀ u ∈ T, G (κ + (b - u.1) - U)) → (∀ u ∈ T, u.2.2 = 0 ∨ B.D + 1 ≤ B.S) →
      (Terms.from b t).All (fun s a => G (κ + s - U) ∧ (digX a = 32768 ∨ B.D + 1 ≤ B.S) ∧
        (digY a ≠ 32768 → κ + s - U = κ)) fun s _ k => G (κ + s - U) ∧ B.D + k ≤ B.S
  | [], t, h, _, _ => by
    cases t with
    | nil => trivial
    | lin => exact absurd h Bool.false_ne_true
    | pw => exact absurd h Bool.false_ne_true
  | u :: T, t, h, hG, hB => by
    have ih := fun t (h : sameT e T t = true) => from_all (t := t) h
      (fun v hv => hG v (List.mem_cons_of_mem _ hv)) fun v hv => hB v (List.mem_cons_of_mem _ hv)
    rcases sameT_cons h with ⟨-, h2⟩ | ⟨-, h2, r, h3, rfl⟩
    · exact ih _ h2
    · obtain ⟨h4, h5⟩ := wordZ_box h2 (B := B)
        ((hB u List.mem_cons_self).imp_left fun h => by rw [h, neg_zero])
      exact ⟨fun _ => ⟨hG u List.mem_cons_self, h4, fun h6 => absurd h5 h6⟩, ih _ h3⟩

theorem zeroW_eq : zeroW = 4611686020574904320 := by decide

/-- What `isWord` tells. -/
theorem isWord_sound {a : ℕ} {x : ℤ} (h : isWord a x = true) :
    smallZ (-x) 0 = true ∧ a = wordZ (-x) 0 := by
  simp only [isWord, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.add_eq, Nat.mul_eq,
    zeroW_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : x = (posZ x : ℤ) - negZ x := by
    cases x with
    | ofNat n => simp [posZ, negZ]
    | negSucc n => simp [posZ, negZ, Int.negSucc_eq]
  generalize posZ x = p at *
  generalize negZ x = q at *
  subst h3
  constructor
  · simp only [smallZ, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · rw [wordZ]
    omega

theorem sameT_skip {e : ℕ} {u : ℕ × ℤ × ℤ} {T : List (ℕ × ℤ × ℤ)} {t : Terms} (hu : u.1 = e)
    (h : sameT e T t = true) : sameT e (u :: T) t = true := by
  have h1 : Nat.beq u.1 e = true := by rw [Nat.beq_eq]; exact hu
  cases t with
  | nil => rw [sameT, h1, h]; rfl
  | lin s a r => rw [sameT, h1, Bool.cond_true]; exact h
  | pw => cases T <;> exact absurd h Bool.false_ne_true

/-- **The comparison in one pass is right.** -/
theorem fastT_sound {e a' : ℕ} : ∀ {L : List (ℕ × ℤ)} {t : Terms} {s : Bool},
    fastT (e * 16) a' L t s = true → (∀ u ∈ L, u.1 % 16 = 0) ∧ sameT e (mapT L) t = true ∧
      (selfT e (mapT L)).2 = 0 ∧ (s = true → (selfT e (mapT L)).1 = 0) ∧
        (s = false → smallZ (-(selfT e (mapT L)).1) 0 = true ∧
          a' = wordZ (-(selfT e (mapT L)).1) 0)
  | [], t, s, h => by
    cases t with
    | lin => exact absurd h Bool.false_ne_true
    | pw => exact absurd h Bool.false_ne_true
    | nil =>
      refine ⟨fun u hu => absurd hu List.not_mem_nil, rfl, rfl, fun _ => rfl, fun hs => ?_⟩
      subst hs
      exact ⟨(by decide : smallZ (-0) 0 = true), (Nat.eq_of_beq_eq_true h).trans wordZ_zero.symm⟩
  | u :: L, t, s, h => by
    have h0 : (cif Nat.beq u.1 (e * 16) then
        Bool.and (isWord a' u.2) (Bool.and (Bool.not s) (fastT (e * 16) a' L t true))
      else Terms.casesOn (motive := fun _ => Bool) t false
        (fun e' a r => Bool.and (Nat.beq (Nat.mul e' 16) u.1)
          (Bool.and (isWord a u.2) (fastT (e * 16) a' L r s))) fun _ _ _ _ => false : Bool) =
            true := h
    have e0 : mapT (u :: L) = (u.1 / 16, u.2, 0) :: mapT L := rfl
    rw [rec_eq] at h0
    rw [e0]
    split_ifs at h0 with h1
    · have h1 := Nat.eq_of_beq_eq_true h1
      obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1 h0
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h3
      obtain ⟨i1, i2, i3, i4, -⟩ := fastT_sound h4
      have h5 : u.1 / 16 = e := by omega
      have h6 : Nat.beq (u.1 / 16) e = true := by rw [Nat.beq_eq]; exact h5
      obtain ⟨h7, h8⟩ := isWord_sound h2
      rw [selfT, h6, Bool.cond_true]
      simp only [i3, i4 rfl, add_zero]
      refine ⟨fun v hv => ?_, sameT_skip h5 i2, trivial, fun hs => ?_, fun _ => ⟨h7, h8⟩⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        · omega
        · exact i1 v hv
      · rw [hs] at h3
        exact absurd h3 Bool.false_ne_true
    · have h1 : u.1 ≠ e * 16 := fun h => h1 (by rw [Nat.beq_eq]; exact h)
      cases t with
      | nil => exact absurd h0 Bool.false_ne_true
      | pw => exact absurd h0 Bool.false_ne_true
      | lin e' a r =>
        obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1 h0
        obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h3
        have h2 : e' * 16 = u.1 := Nat.eq_of_beq_eq_true h2
        obtain ⟨i1, i2, i3, i4, i5⟩ := fastT_sound h4
        have h6 : Nat.beq (u.1 / 16) e = false := by
          rw [← Bool.not_eq_true, Nat.beq_eq]
          intro h
          omega
        obtain ⟨h7, h8⟩ := isWord_sound h3
        rw [selfT, h6, Bool.cond_false]
        refine ⟨fun v hv => ?_, ?_, i3, i4, i5⟩
        · rcases List.mem_cons.1 hv with rfl | hv
          · omega
          · exact i1 v hv
        · have h9 : Nat.beq e' (u.1 / 16) = true := by rw [Nat.beq_eq]; omega
          rw [sameT, h6, Bool.cond_false, h9, i2]
          simp only [neg_zero]
          rw [h7, h8]
          simp

/-- What is needed to know about the terms of an expansion `L`. The list `T` has one element for
each lowering. -/
structure TermsOk (fr : Bool) (l : Leaf) (L : List (ℕ × ℤ)) (T : List (ℕ × ℤ × ℤ)) : Prop where
  sum : ∀ (x : ℂ) (J : ℕ → ℂ), (T.map fun u => ((u.2.1 : ℂ) + u.2.2 * x) * J u.1).sum =
    (L.map fun u => (u.2 : ℂ) * x ^ (u.1 % 16) * J (u.1 / 16)).sum
  mem : ∀ Q : ℕ → Prop, (∀ u ∈ L, Q (u.1 / 16)) → ∀ u ∈ T, Q u.1
  free : ∀ u ∈ T, fr = true ∨ u.2.2 = 0
  small : smallZ (-(selfT l.e T).1) (-(selfT l.e T).2) = true
  word : l.a' = wordZ (-(selfT l.e T).1) (-(selfT l.e T).2)
  same : sameT l.e T l.t = true

theorem termsOk {fr : Bool} {l : Leaf} {L : List (ℕ × ℤ)}
    (h : cond fr (slowT l L) (fastT (l.e * 16) l.a' L l.t false) = true) :
    ∃ T, TermsOk fr l L T := by
  cases fr with
  | true =>
    rw [Bool.cond_true] at h
    simp only [slowT, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨linT L, fun x J => linT_sum x J L h1, fun Q hQ => mem_linT hQ, fun _ _ => .inl rfl, h2,
      h3, h4⟩
  | false =>
    rw [Bool.cond_false] at h
    obtain ⟨h1, h2, h3, -, h5⟩ := fastT_sound h
    obtain ⟨h5, h6⟩ := h5 rfl
    refine ⟨mapT L, fun x J => ?_, fun Q hQ u hu => ?_, fun u hu => .inr ?_, by rwa [h3, neg_zero],
      by rwa [h3, neg_zero], h2⟩
    · rw [mapT, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
      simp [h1 u hu]
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      exact hQ v hv
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      rfl

end Sums

/-! ### The digits -/

section Digits

/-- The bit `16` of a field with a number up to `31`. -/
theorem land_bit {q g : ℕ} (h : q % 256 = g) (hg : g ≤ 31) :
    16 &&& q = if 16 ≤ g then 16 else 0 := by
  have h1 : 16 &&& q = if q / 16 % 2 = 1 then 16 else 0 := by
    have e : q = q % 16 + 2 ^ 4 * (q / 16) := (Nat.mod_add_div q 16).symm
    have h3 := land_split (p := 4) (a := q % 16) (Nat.mod_lt _ (by norm_num)) (q / 16) 16
    rw [← e] at h3
    rw [Nat.and_comm, h3, Nat.and_comm (q % 16)]
    have h4 : 16 &&& (q % 16) = 0 := by
      have : ∀ r < 16, 16 &&& r = 0 := by decide
      exact this _ (Nat.mod_lt _ (by norm_num))
    rw [h4, zero_add, show 16 / 2 ^ 4 = 1 by norm_num, Nat.and_one_is_mod]
    split_ifs <;> omega
  rw [h1]
  split_ifs <;> omega

theorem halfOk_sound {n : ℕ} {d r q : ℕ → ℕ} (hd : ∀ i, d i ≤ 15) (hr : ∀ i, r i ≤ 16)
    (hq : ∀ i, q i ≤ 16) (h : halfOk (rep 8 n * 16) (∑ i ∈ range n, r i * 2 ^ (8 * i))
      (∑ i ∈ range n, q i * 2 ^ (8 * i)) (∑ i ∈ range n, d i * 2 ^ (8 * i)) = true) :
    ∀ i < n, 16 ≤ d i + q i ∧ d i + r i ≤ 15 := by
  have h1 : ((rep 8 n * 16) &&& ((∑ i ∈ range n, d i * 2 ^ (8 * i)) +
      ∑ i ∈ range n, r i * 2 ^ (8 * i)) = 0) ∧ (rep 8 n * 16) &&&
        ((∑ i ∈ range n, d i * 2 ^ (8 * i)) + ∑ i ∈ range n, q i * 2 ^ (8 * i)) =
          rep 8 n * 16 := by
    simpa [halfOk] using h
  have h16 : rep 8 n * 16 = ∑ i ∈ range n, 16 * 2 ^ (8 * i) := by
    rw [rep_eq (by norm_num), sum_mul]; exact sum_congr rfl fun i _ => mul_comm _ _
  have key : ∀ s : ℕ → ℕ, (∀ i, s i ≤ 16) → (rep 8 n * 16) &&&
      ((∑ i ∈ range n, d i * 2 ^ (8 * i)) + ∑ i ∈ range n, s i * 2 ^ (8 * i)) =
        ∑ i ∈ range n, (if 16 ≤ d i + s i then 16 else 0) * 2 ^ (8 * i) := by
    intro s hs
    have e : (∑ i ∈ range n, d i * 2 ^ (8 * i)) + ∑ i ∈ range n, s i * 2 ^ (8 * i) =
        ∑ i ∈ range n, (d i + s i) * 2 ^ (8 * i) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => (add_mul _ _ _).symm
    rw [e, land_rep (by norm_num) (by norm_num)]
    refine sum_congr rfl fun i hi => ?_
    have b : ∀ i, d i + s i ≤ 31 := fun i => add_le_add (hd i) (hs i)
    rw [land_bit (field_div (g := fun i => d i + s i) (fun i => (b i).trans_lt (by norm_num))
      (mem_range.1 hi)) (b i)]
  obtain ⟨h2, h3⟩ := h1
  rw [key r hr, sum_eq_zero_iff] at h2
  rw [key q hq, h16] at h3
  have h4 := (sum_eq_sum_iff_of_le fun i _ => Nat.mul_le_mul_right _ (by split_ifs <;> omega)).1 h3
  intro i hi
  have a1 := h2 i (mem_range.2 hi)
  have a2 := h4 i (mem_range.2 hi)
  have hp : 0 < 2 ^ (8 * i) := pow_pos two_pos _
  constructor
  · by_contra h5
    rw [ite_eq_right h5, zero_mul] at a2
    omega
  · by_contra h5
    rw [ite_eq_left (by omega)] at a1
    omega

theorem sum_map_range (h : ℕ → ℕ) : ∀ n : ℕ, ((List.range n).map h).sum = ∑ i ∈ range n, h i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range h n, sum_range_succ]
    simp

theorem bnds_eq (n s : ℕ) (f : ℕ → ℕ) :
    bnds n s f = ∑ i ∈ range n, f (2 * i + s) * 2 ^ (8 * i) :=
  sum_map_range _ n

theorem dgt_le_digSum : ∀ (N w a : ℕ), a < N → dgt w a ≤ digSum N w
  | 0, _, a, ha => absurd ha a.not_lt_zero
  | N + 1, w, a, ha => by
    rw [digSum]
    rcases a with _ | a
    · rw [dgt_zero]
      omega
    · rw [dgt_succ]
      exact (dgt_le_digSum N (w / 16) a (by omega)).trans (Nat.le_add_left _ _)

/-- **The test of the digits is right.** -/
theorem DigC.ok_sound {N w κ : ℕ} {ls : List ℕ} (hr : digSum N w ≤ 6)
    (h : (DigC.make ((N + 1) / 2) (N / 2) ls w (digSum N w)).ok (4 * N) κ = true) :
    κ < 16 ^ N ∧ ∀ a < N, (a ∈ ls → digSum N w ≤ dgt κ a ∧ dgt κ a ≤ 13) ∧
      (a ∉ ls → dgt κ a = 6 - dgt w a) := by
  simp only [DigC.ok, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have k1 : κ >>> (4 * N) = 0 := Nat.eq_of_beq_eq_true h1
  rw [Nat.shiftRight_eq_div_pow, pow_mul] at k1
  have k2 : κ < 16 ^ N := (Nat.div_eq_zero_iff_lt (by positivity)).1 k1
  replace h2 : halfOk (rep 8 ((N + 1) / 2) * 16)
      (bnds ((N + 1) / 2) 0 fun a => if a ∈ ls then 2 else 9 + dgt w a)
      (bnds ((N + 1) / 2) 0 fun a => if a ∈ ls then 16 - digSum N w else 10 + dgt w a)
      ((rep 8 ((N + 1) / 2) * 15) &&& κ) = true := h2
  replace h3 : halfOk (rep 8 (N / 2) * 16)
      (bnds (N / 2) 1 fun a => if a ∈ ls then 2 else 9 + dgt w a)
      (bnds (N / 2) 1 fun a => if a ∈ ls then 16 - digSum N w else 10 + dgt w a)
      ((rep 8 (N / 2) * 15) &&& (κ >>> 4)) = true := h3
  -- the bounds, cut off for the digits that do not occur
  let hi := fun a => if a ∈ ls then 2 else 9 + min 6 (dgt w a)
  let lo := fun a => if a ∈ ls then 16 - digSum N w else 10 + min 6 (dgt w a)
  have e1 : ∀ a < N, (if a ∈ ls then 2 else 9 + dgt w a) = hi a := fun a ha => by
    have := dgt_le_digSum N w a ha
    simp only [hi]
    split_ifs <;> omega
  have e2 : ∀ a < N, (if a ∈ ls then 16 - digSum N w else 10 + dgt w a) = lo a := fun a ha => by
    have := dgt_le_digSum N w a ha
    simp only [lo]
    split_ifs <;> omega
  have b1 : ∀ a, hi a ≤ 16 := fun a => by simp only [hi]; split_ifs <;> omega
  have b2 : ∀ a, lo a ≤ 16 := fun a => by simp only [lo]; split_ifs <;> omega
  have e3 : ∀ (f g : ℕ → ℕ), (∀ a < N, f a = g a) → ∀ n s, (∀ i < n, 2 * i + s < N) →
      bnds n s f = ∑ i ∈ range n, g (2 * i + s) * 2 ^ (8 * i) := fun f g hfg n s hn => by
    rw [bnds_eq]
    exact sum_congr rfl fun i h => by rw [hfg _ (hn i (mem_range.1 h))]
  rw [e3 _ hi e1 _ _ fun i h => by omega, e3 _ lo e2 _ _ fun i h => by omega, even_fields] at h2
  rw [e3 _ hi e1 _ _ fun i h => by omega, e3 _ lo e2 _ _ fun i h => by omega, odd_fields] at h3
  have a2 := halfOk_sound (fun i => Nat.lt_succ_iff.1 (dgt_lt κ (2 * i)))
    (fun i => b1 (2 * i + 0)) (fun i => b2 (2 * i + 0)) h2
  have a3 := halfOk_sound (fun i => Nat.lt_succ_iff.1 (dgt_lt κ (2 * i + 1)))
    (fun i => b1 (2 * i + 1)) (fun i => b2 (2 * i + 1)) h3
  have a4 : ∀ a < N, 16 ≤ dgt κ a + lo a ∧ dgt κ a + hi a ≤ 15 := by
    intro a ha
    rcases Nat.even_or_odd' a with ⟨i, rfl | rfl⟩
    · exact a2 i (by omega)
    · exact a3 i (by omega)
  refine ⟨k2, fun a ha => ?_⟩
  obtain ⟨c1, c2⟩ := a4 a ha
  have c3 := dgt_le_digSum N w a ha
  simp only [hi, lo] at c1 c2
  constructor
  · intro h5
    rw [ite_eq_left h5] at c1 c2
    omega
  · intro h5
    rw [ite_eq_right h5] at c1 c2
    omega

/-- A number from its digits. -/
theorem sum_dgt : ∀ (N x : ℕ), x < 16 ^ N → x = ∑ a ∈ range N, dgt x a * 16 ^ a
  | 0, x, h => by simpa using h
  | N + 1, x, h => by
    have h1 := sum_dgt N (x / 16) (by rw [pow_succ] at h; omega)
    rw [sum_range_succ', dgt_zero, pow_zero, mul_one]
    have h2 : ∑ a ∈ range N, dgt x (a + 1) * 16 ^ (a + 1) =
        16 * ∑ a ∈ range N, dgt (x / 16) a * 16 ^ a := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [dgt_succ, pow_succ]
      ring
    rw [h2, ← h1]
    omega

theorem packD_eq : ∀ (N : ℕ) (f : ℕ → ℕ), packD N f = ∑ b ∈ range N, f b * 16 ^ b
  | 0, _ => rfl
  | N + 1, f => by
    rw [packD, packD_eq N, sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [pow_succ]
    ring

theorem dgt_land (x y a : ℕ) : dgt (x &&& y) a = dgt x a &&& dgt y a := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases hb : b < 4
  · rw [Nat.testBit_and, QED.Algebra.CompactCert.dgt_testBit _ _ _ hb,
      QED.Algebra.CompactCert.dgt_testBit _ _ _ hb,
      QED.Algebra.CompactCert.dgt_testBit _ _ _ hb, Nat.testBit_and]
  · have h1 : ∀ x : ℕ, dgt x a < 2 ^ b := fun x =>
      (dgt_lt x a).trans_le (Nat.pow_le_pow_right two_pos (by omega : 4 ≤ b))
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow (h1 _), Nat.testBit_lt_two_pow (h1 _),
      Bool.false_and]

theorem sum_filter_range (p : ℕ → Bool) (h : ℕ → ℕ) : ∀ n : ℕ,
    (((List.range n).filter p).map h).sum = ∑ a ∈ range n, if p a = true then h a else 0
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
      sum_filter_range p h n, sum_range_succ]
    congr 1
    cases hp : p n <;> simp [hp]

/-- One entry of `G` moves digits. -/
theorem shift_one {N κ : ℕ} (hκ : κ < 16 ^ N) {g : ℕ × ℕ × ℕ} (h1 : g.2.1 % 4 = 0)
    (h2 : g.2.2 % 4 = 0) (h3 : ∀ a < N, dgt g.1 a = 0 ∨ dgt g.1 a = 15 ∧
      g.2.2 / 4 ≤ a + g.2.1 / 4) : Nat.shiftRight (Nat.shiftLeft (Nat.land κ g.1) g.2.1) g.2.2 =
      ((((List.range N).filter fun a => Nat.beq (dgt g.1 a) 15).map fun a =>
        (a, a + g.2.1 / 4 - g.2.2 / 4)).map fun p => dgt κ p.1 * 16 ^ p.2).sum := by
  change (κ &&& g.1) <<< g.2.1 >>> g.2.2 = _
  have e1 : (2 : ℕ) ^ g.2.1 = 16 ^ (g.2.1 / 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    congr 1
    omega
  have e2 : (2 : ℕ) ^ g.2.2 = 16 ^ (g.2.2 / 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    congr 1
    omega
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, e1, e2, List.map_map]
  refine Nat.div_eq_of_eq_mul_left (by positivity) ?_
  rw [sum_filter_range, sum_mul,
    sum_dgt N (κ &&& g.1) (lt_of_le_of_lt Nat.and_le_left hκ), sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [dgt_land]
  rcases h3 a (mem_range.1 ha) with h4 | ⟨h4, h5⟩
  · simp [h4]
  · rw [h4, show 15 = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (dgt_lt κ a), ite_eq_left (by decide)]
    simp only [Function.comp]
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    congr 2
    omega

theorem shiftDigs_eq {N κ C : ℕ} (hκ : κ < 16 ^ N) : ∀ {G : List (ℕ × ℕ × ℕ)},
    (∀ g ∈ G, g.2.1 % 4 = 0 ∧ g.2.2 % 4 = 0 ∧ ∀ a < N, dgt g.1 a = 0 ∨ dgt g.1 a = 15 ∧
      g.2.2 / 4 ≤ a + g.2.1 / 4) →
    shiftDigs C κ G = C + ((pairsG N G).map fun p => dgt κ p.1 * 16 ^ p.2).sum
  | [], _ => rfl
  | g :: G, h => by
    obtain ⟨h1, h2, h3⟩ := h g List.mem_cons_self
    have ih := shiftDigs_eq (C := C) hκ fun g hg => h g (List.mem_cons_of_mem _ hg)
    have e : shiftDigs C κ (g :: G) = shiftDigs C κ G +
      Nat.shiftRight (Nat.shiftLeft (Nat.land κ g.1) g.2.1) g.2.2 := rfl
    have e' : pairsG N (g :: G) = (((List.range N).filter fun a => Nat.beq (dgt g.1 a) 15).map
      fun a => (a, a + g.2.1 / 4 - g.2.2 / 4)) ++ pairsG N G := rfl
    rw [e, ih, shift_one hκ h1 h2 h3, e', List.map_append, List.sum_append]
    ring

/-- The digits of the label with the powers of the lines. -/
theorem base_digs (m : Chg) {N : ℕ} (κ : ℕ) (hs : (m.ls.map Prod.snd).Nodup)
    (hN : ∀ w ∈ m.ls, w.2 < N) : packD N (m.dig κ) =
      (packD N fun b => bif (m.ls.map Prod.snd).contains b then 0 else 6) +
        (m.ls.map fun p => dgt κ p.1 * 16 ^ p.2).sum := by
  have key : ∀ b, m.dig κ b = (bif (m.ls.map Prod.snd).contains b then 0 else 6) +
      (m.ls.map fun w => if w.2 = b then dgt κ w.1 else 0).sum := by
    intro b
    rw [Chg.dig]
    revert hs
    clear hN
    induction m.ls with
    | nil => intro _; rfl
    | cons w l ih =>
      intro hs
      rw [List.map_cons, List.nodup_cons] at hs
      by_cases hb : w.2 = b
      · have h1 : (l.map fun w => if w.2 = b then dgt κ w.1 else 0).sum = 0 := by
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
          exact ite_eq_right fun h2 => hs.1 (List.mem_map.2 ⟨v, hv, h2.trans hb.symm⟩)
        have h2 : ((w :: l).map Prod.snd).contains b = true := by simp [hb]
        rw [List.find?_cons_of_pos (by simpa using hb), h2, List.map_cons, List.sum_cons, h1,
          ite_eq_left hb]
        simp
      · have h2 : ((w :: l).map Prod.snd).contains b = (l.map Prod.snd).contains b := by
          have h3 : (b == w.2) = false := by simpa using fun h => hb h.symm
          rw [List.map_cons, List.contains_cons, h3, Bool.false_or]
        rw [List.find?_cons_of_neg (by simpa using hb), ih hs.2, h2, List.map_cons, List.sum_cons,
          ite_eq_right hb, zero_add]
  rw [packD_eq, packD_eq]
  simp only [key, add_mul, sum_add_distrib]
  congr 1
  clear hs key
  revert hN
  induction m.ls with
  | nil => intro _; simp
  | cons w l ih =>
    intro hN
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    rw [ih fun v hv => hN v (List.mem_cons_of_mem _ hv)]
    congr 1
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, hN w List.mem_cons_self, ite_true]

theorem LineC.eq_of_same {c d : LineC} (h : c.same d = true) : c = d := by
  simp only [LineC.same, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  cases c
  cases d
  simp_all

theorem bnds_add (n s : ℕ) (f g : ℕ → ℕ) :
    bnds n s f + bnds n s g = bnds n s fun a => f a + g a := by
  rw [bnds_eq, bnds_eq, bnds_eq, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => (add_mul _ _ _).symm

theorem bnds_mul (n s r : ℕ) (f : ℕ → ℕ) : r * bnds n s f = bnds n s fun a => r * f a := by
  rw [bnds_eq, bnds_eq, mul_sum]
  exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

theorem bnds_congr {N n s : ℕ} {f g : ℕ → ℕ} (h : ∀ a < N, f a = g a)
    (hn : ∀ i < n, 2 * i + s < N) : bnds n s f = bnds n s g := by
  rw [bnds_eq, bnds_eq]
  exact sum_congr rfl fun i hi => by rw [h _ (hn i (mem_range.1 hi))]

/-- The bounds of one half of the digits. -/
theorem fit_half {N n s w r x hi lo : ℕ} {ls : List ℕ} (hr : r ≤ 6) (hn : ∀ i < n, 2 * i + s < N)
    (hw : ∀ a < N, a ∈ ls → dgt w a = 0) (hx : x = bnds n s (dgt w))
    (h1 : hi = (bnds n s fun a => if a ∈ ls then 2 else 9) + x)
    (h2 : lo + r * (bnds n s fun a => if a ∈ ls then 1 else 0) =
      (bnds n s fun a => if a ∈ ls then 16 else 10) + x) :
    hi = (bnds n s fun a => if a ∈ ls then 2 else 9 + dgt w a) ∧
      lo = bnds n s fun a => if a ∈ ls then 16 - r else 10 + dgt w a := by
  constructor
  · rw [h1, hx, bnds_add]
    refine bnds_congr (N := N) (fun a ha => ?_) hn
    split_ifs with h
    · rw [hw a ha h]
    · rfl
  · refine Nat.add_right_cancel (h2.trans ?_)
    rw [hx, bnds_add, bnds_mul, bnds_add]
    refine bnds_congr (N := N) (fun a ha => ?_) hn
    split_ifs with h
    · rw [hw a ha h]
      omega
    · rfl

/-- **The comparison of the bounds is right.** -/
theorem DigC.fit_sound {N w r : ℕ} {ls : List ℕ} {c : DigC} (hr : r ≤ 6)
    (h : c.fit (LineC.make N ls) w r = true) :
    c = DigC.make ((N + 1) / 2) (N / 2) ls w r ∧ ∀ a < N, a ∈ ls → dgt w a = 0 := by
  simp only [DigC.fit, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, ⟨h6, h7⟩, h8, h9⟩ := h
  have hw : ∀ a < N, a ∈ ls → dgt w a = 0 := fun a ha h => by
    have e : dgt (w &&& (LineC.make N ls).u) a = dgt w a := by
      rw [dgt_land, LineC.make, dgt_packD N _ (fun a _ => by split_ifs <;> norm_num) a ha,
        ite_eq_left h, show 15 = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (dgt_lt w a)]
    rw [← e]
    change dgt (Nat.land w _) a = 0
    rw [h5]
    simp [dgt]
  have x1 : (rep 8 ((N + 1) / 2) * 15) &&& w = bnds ((N + 1) / 2) 0 (dgt w) := by
    rw [even_fields, bnds_eq]
    rfl
  have x2 : (rep 8 (N / 2) * 15) &&& (w >>> 4) = bnds (N / 2) 1 (dgt w) := by
    rw [odd_fields, bnds_eq]
  obtain ⟨a1, a2⟩ := fit_half (hi := c.hi) (lo := c.lo) hr (fun i h => by omega) hw x1 h6 h7
  obtain ⟨b1, b2⟩ := fit_half (hi := c.hi') (lo := c.lo') hr (fun i h => by omega) hw x2 h8 h9
  refine ⟨?_, hw⟩
  cases c
  simp only [DigC.make, DigC.mk.injEq]
  exact ⟨h1, h2, a1, a2, h3, h4, b1, b2⟩

end Digits

/-! ### The relations -/

section Main

variable {P : Prob} {N Nl B : ℕ} {fr : Bool} {m : Chg} {M : MoveMap} {l : Leaf} {κ : ℕ}

/-- The label of a seed. -/
theorem seed_label (k : ℕ) (hκ : κ < 16 ^ N) : (κ + k * 16 ^ N) / 16 ^ N = k ∧
    ∀ a < N, dgt (κ + k * 16 ^ N) a = dgt κ a :=
  ⟨by rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hκ, zero_add],
    fun a ha => by rw [add_comm, dgt_add_mul _ N _ a ha]⟩

/-- What the check tells about the terms of a leaf at an accepted seed `κ`. The list `T` is the
expansion with one term for each lowering. -/
structure LeafAt (P : Prob) (N Nl B : ℕ) (fr : Bool) (m : Chg) (M : MoveMap) (l : Leaf) (κ : ℕ)
    (T : List (ℕ × ℤ × ℤ)) : Prop where
  lt : κ < 16 ^ N
  num : ∀ a < N, Nl ≤ a → dgt κ a ≤ 6
  self : IsLab N Nl (· < B) (κ + M.F - 16 ^ N)
  F : M.F = (m.k + 1) * 16 ^ N
  b : Nat.sub (shiftDigs M.C κ M.G) κ + κ = 16 ^ N + m.base N (κ + m.k * 16 ^ N)
  w : m.num N (κ + m.k * 16 ^ N) = l.w
  r : digSum N l.w ≤ 6
  line : ∀ a < N, a ∈ m.ls.map Prod.fst → digSum N l.w ≤ dgt κ a
  other : ∀ a < N, a ∉ m.ls.map Prod.fst → dgt κ a ≤ 6
  ok : TermsOk fr l (expn m.fs l.w) T
  labs : ∀ u ∈ T, u.1 ≤ m.base N (κ + m.k * 16 ^ N) ∧
    IsLab N Nl (· < B) (m.base N (κ + m.k * 16 ^ N) - u.1)
  small : smallZ (m.D ^ digSum N l.w) 0 = true
  small' : smallZ (m.D ^ digSum N l.w - (selfT l.e T).1) (-(selfT l.e T).2) = true
  a : l.a = wordZ (m.D ^ digSum N l.w) 0
  a'' : l.a'' = wordZ (m.D ^ digSum N l.w - (selfT l.e T).1) (-(selfT l.e T).2)
  len : lenT l.t ≤ 1022

/-- The words of the first two terms. -/
theorem words_ok {q a a' a'' : ℕ} {x y : ℤ} (h : smallZ (-x) (-y) = true)
    (h1 : a' = wordZ (-x) (-y)) (h2 : a = 4611686020574904320 + q * 4294967296)
    (h3 : a'' + 4611686020574904320 = a + a') : smallZ q 0 = true ∧
      smallZ (q - x) (-y) = true ∧ a = wordZ q 0 ∧ a'' = wordZ (q - x) (-y) := by
  simp only [smallZ, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  unfold wordZ at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **The check gives these facts at every accepted seed.** -/
theorem MoveMap.leafAt (h : P.ChgOk m) (hK : (P.sec m.k).K = N) (hK' : (P.sec m.k').K = N)
    (hNl : (P.sec m.k).N = Nl) (hNl' : (P.sec m.k').N = Nl) (hM : M.ok N B fr m = true)
    (hl : l.ok N fr m.D M.c m.fs = true) (hκ : l.c.ok (4 * N) κ = true) :
    ∃ T, LeafAt P N Nl B fr m M l κ T := by
  simp only [MoveMap.ok, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.beq_eq,
    Bool.or_eq_true, List.mem_range, List.isPerm_iff, Nat.ble_eq] at hM
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, -⟩ := hM
  rw [LineC.eq_of_same m7] at hl
  simp only [Leaf.ok, force_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, Nat.add_eq,
    Nat.mul_eq, Nat.pow_eq, zeroW_eq] at hl
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hl
  obtain ⟨l3, hw0⟩ := DigC.fit_sound l1 l3
  obtain ⟨T, hT⟩ := termsOk l7
  rw [l3] at hκ
  obtain ⟨k1, k2⟩ := DigC.ok_sound l1 hκ
  have hNle : Nl ≤ N := by rw [← hNl, ← hK]; exact Nat.le_add_right _ _
  have hls : ∀ w ∈ m.ls, w.1 < Nl ∧ w.2 < Nl := fun w hw =>
    ⟨hNl ▸ (h.line w hw).1, hNl' ▸ (h.line w hw).2.1⟩
  obtain ⟨s1, s2⟩ := seed_label m.k k1
  have hnum : m.num N (κ + m.k * 16 ^ N) = l.w := by
    rw [Chg.num, packD_eq, sum_dgt N l.w l2]
    refine sum_congr rfl fun a ha => ?_
    have ha := mem_range.1 ha
    rw [s2 a ha]
    have h3 := dgt_le_digSum N l.w a ha
    split_ifs with h2
    · rw [hw0 a ha h2]
    · rw [(k2 a ha).2 h2, show 6 - (6 - dgt l.w a) = dgt l.w a by omega]
  have hbase : m.base N (κ + m.k * 16 ^ N) + 16 ^ N = shiftDigs M.C κ M.G := by
    have h2 : (m.ls.map fun p => dgt (κ + m.k * 16 ^ N) p.1 * 16 ^ p.2).sum =
        ((pairsG N M.G).map fun p => dgt κ p.1 * 16 ^ p.2).sum := by
      rw [(m6.map _).sum_eq]
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      rw [s2 p.1 ((hls p hp).1.trans_le hNle)]
    rw [Chg.base, base_digs m _ h.snd fun w hw => (hls w hw).2.trans_le hNle, h2,
      shiftDigs_eq k1 fun g hg => ⟨(m5 g hg).1, (m5 g hg).2.1, (m5 g hg).2.2⟩, m4]
    ring
  -- the digits of the label with the powers of the lines
  have hdig : ∀ b, digSum N l.w ≤ m.dig (κ + m.k * 16 ^ N) b ∧
      m.dig (κ + m.k * 16 ^ N) b ≤ 14 ∧
        (Nl ≤ b → m.dig (κ + m.k * 16 ^ N) b ≤ 6) := fun b => by
    rw [Chg.dig]
    cases h2 : m.ls.find? fun v => decide (v.2 = b) with
    | none => exact ⟨l1, by norm_num, fun _ => le_rfl⟩
    | some v =>
      have h3 := List.mem_of_find?_eq_some h2
      have h4 : v.2 = b := by simpa using List.find?_some h2
      have h5 := (hls v h3).1.trans_le hNle
      obtain ⟨h6, h7⟩ := (k2 v.1 h5).1 (List.mem_map_of_mem h3)
      simp only [s2 v.1 h5]
      exact ⟨h6, h7.trans (by norm_num), fun h8 => absurd (h4 ▸ (hls v h3).2) h8.not_gt⟩
  have hw0' : ∀ a ∈ m.ls.map Prod.fst, dgt l.w a = 0 := fun a ha => by
    obtain ⟨w, h2, rfl⟩ := List.mem_map.1 ha
    exact hw0 _ ((hls w h2).1.trans_le hNle) ha
  have hkeys := (P.expn_keys (t := 0) h hw0' (by rw [hK]; omega)).2
  rw [hK, hK'] at hkeys
  have hC : κ ≤ shiftDigs M.C κ M.G := by rw [← hbase]; omega
  have hn6 : ∀ a < N, a ∉ m.ls.map Prod.fst → dgt κ a ≤ 6 := fun a ha h2 => by
    rw [(k2 a ha).2 h2]
    exact Nat.sub_le _ _
  have hnum6 : ∀ a < N, Nl ≤ a → dgt κ a ≤ 6 := fun a ha h2 => hn6 a ha fun h3 => by
    obtain ⟨w, h4, rfl⟩ := List.mem_map.1 h3
    exact absurd (hls w h4).1 h2.not_gt
  have hF : κ + M.F - 16 ^ N = κ + m.k * 16 ^ N := by
    rw [m3, add_mul, one_mul]
    omega
  obtain ⟨w1, w2, w3, w4⟩ := words_ok hT.small hT.word l4 l5
  rw [Nat.cast_pow] at w1 w2 w3 w4
  refine ⟨T, k1, hnum6, ?_, m3, ?_, hnum, l1, fun a ha h2 => ((k2 a ha).1 h2).1, hn6, hT, ?_,
    w1, w2, w3, w4, l6⟩
  · rw [hF]
    refine ⟨by rw [s1]; exact m1, fun a ha => ?_,
      fun a ha h2 => (s2 a ha).trans_le (hnum6 a ha h2)⟩
    rw [s2 a ha]
    by_cases h2 : a ∈ m.ls.map Prod.fst
    · exact ((k2 a ha).1 h2).2.trans (by norm_num)
    · exact (hn6 a ha h2).trans (by norm_num)
  · change shiftDigs M.C κ M.G - κ + κ = _
    omega
  · refine hT.mem (fun e => e ≤ m.base N (κ + m.k * 16 ^ N) ∧
      IsLab N Nl (· < B) (m.base N (κ + m.k * 16 ^ N) - e)) fun u hu => ?_
    have h2 := hkeys u hu
    obtain ⟨h3, h4, h5⟩ := label_sub N (m.base N (κ + m.k * 16 ^ N)) (u.1 / 16)
      (by have := h2.2; rw [pow_succ'] at this; omega) fun a ha => by
        have h5 := h2.1 (a + 1) ha
        rw [dgt_succ] at h5
        rw [m.dgt_base N _ ha]
        exact h5.trans (hdig a).1
    refine ⟨h3, by rw [h4, m.base_div]; exact m2, fun a ha => ?_, fun a ha h6 => ?_⟩
    · rw [h5 a ha, m.dgt_base N _ ha]
      exact (Nat.sub_le _ _).trans (hdig a).2.1
    · rw [h5 a ha, m.dgt_base N _ ha]
      exact (Nat.sub_le _ _).trans ((hdig a).2.2 h6)

theorem Leaf.terms_eq (l : Leaf) (F C : ℕ) (G : List (ℕ × ℕ × ℕ)) (κ : ℕ) :
    l.terms F C G κ = if Nat.sub (shiftDigs C κ G) κ = F + l.e then
      .lin F l.a'' (Terms.from (Nat.sub (shiftDigs C κ G) κ) l.t)
        else .lin F l.a (.lin (Nat.sub (Nat.sub (shiftDigs C κ G) κ) l.e) l.a'
          (Terms.from (Nat.sub (shiftDigs C κ G) κ) l.t)) := by
  rw [Leaf.terms, force_eq, Leaf.at, rec_eq]
  exact if_congr (Nat.beq_eq ▸ Iff.rfl) rfl rfl

/-- **The conditions on the labels and the degrees.** -/
theorem LeafAt.fits {T : List (ℕ × ℤ × ℤ)} (h : LeafAt P N Nl B fr m M l κ T)
    {Bx : QED.Algebra.RowCert.Box} (hB : fr = true → Bx.D + 1 ≤ Bx.S) :
    (l.terms M.F M.C M.G κ).len ≤ 1024 ∧
      (l.terms M.F M.C M.G κ).All (fun s a => IsLab N Nl (· < B) (κ + s - 16 ^ N) ∧
        (digX a = 32768 ∨ Bx.D + 1 ≤ Bx.S) ∧ (digY a ≠ 32768 → κ + s - 16 ^ N = κ))
        fun s _ k => IsLab N Nl (· < B) (κ + s - 16 ^ N) ∧ Bx.D + k ≤ Bx.S := by
  have hb := h.b
  have hlt := h.lt
  rw [Leaf.terms_eq]
  generalize Nat.sub (shiftDigs M.C κ M.G) κ = b at hb ⊢
  have hT : ∀ u ∈ T, u.2.2 = 0 ∨ Bx.D + 1 ≤ Bx.S := fun u hu =>
    (h.ok.free u hu).symm.imp_right hB
  have hG : ∀ u ∈ T, IsLab N Nl (· < B) (κ + (b - u.1) - 16 ^ N) :=
    fun u hu => by
      obtain ⟨h1, h2⟩ := h.labs u hu
      rwa [show κ + (b - u.1) - 16 ^ N = m.base N (κ + m.k * 16 ^ N) - u.1 by omega]
  have h1 := from_all h.ok.same hG hT
  have hz : (selfT l.e T).2 = 0 ∨ Bx.D + 1 ≤ Bx.S := by
    cases fr with
    | true => exact .inr (hB rfl)
    | false => exact .inl (selfT_snd fun u hu => (h.ok.free u hu).resolve_left Bool.false_ne_true)
  have hz := hz.imp_left (neg_eq_zero.2 ·)
  have hlen := h.len
  split_ifs with h2
  · refine ⟨?_, fun _ => ?_, h1⟩
    · rw [Terms.len, from_len]
      omega
    · rw [h.a'']
      obtain ⟨h3, h4⟩ := wordZ_box h.small' hz
      exact ⟨h.self, h3, fun h5 => absurd h4 h5⟩
  · refine ⟨?_, fun _ => ?_, fun h0 => ?_, h1⟩
    · rw [Terms.len, Terms.len, from_len]
      omega
    · rw [h.a]
      obtain ⟨h3, h4⟩ := wordZ_box h.small (B := Bx) (.inl rfl)
      exact ⟨h.self, h3, fun h5 => absurd h4 h5⟩
    · rw [h.ok.word] at h0 ⊢
      obtain ⟨h3, h4⟩ := wordZ_box h.ok.small hz
      refine ⟨?_, h3, fun h5 => absurd h4 h5⟩
      by_cases h5 : ∃ u ∈ T, u.1 = l.e
      · obtain ⟨u, hu, h6⟩ := h5
        exact h6 ▸ hG u hu
      · refine absurd ?_ h0
        rw [selfT_zero fun u hu h6 => h5 ⟨u, hu, h6⟩]
        exact wordZ_zero

/-- **The terms are a relation between the values.** -/
theorem LeafAt.sum_eq {T : List (ℕ × ℤ × ℤ)} (h : LeafAt P N Nl B fr m M l κ T) (hc : P.ChgOk m)
    (hK : (P.sec m.k).K = N) (hK' : (P.sec m.k').K = N) {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (hFi : P.Fine d t m.k) (hFi' : P.Fine d t m.k') (y : ℂ) :
    (l.terms M.F M.C M.G κ).sum (P.packVal N d t) (t : ℂ) y (16 ^ N) κ = 0 := by
  have hb := h.b
  have hlt := h.lt
  obtain ⟨s1, s2⟩ := seed_label m.k h.lt
  have hw := h.w
  have h1 := P.move_pack hc hd ht hFi hFi' hK hK' s1
    (fun a ha h2 => by rw [hw, s2 a ha]; exact h.line a ha h2)
    (fun a ha h2 => by rw [s2 a ha]; exact h.other a ha h2) (by rw [hw]; exact h.r)
  rw [Leaf.terms_eq]
  generalize Nat.sub (shiftDigs M.C κ M.G) κ = b at hb ⊢
  rw [hw, ← h.ok.sum (t : ℂ) fun e => P.packVal N d t (m.base N (κ + m.k * 16 ^ N) - e)] at h1
  have h2 : (T.map fun u => ((u.2.1 : ℂ) + u.2.2 * t) *
      P.packVal N d t (m.base N (κ + m.k * 16 ^ N) - u.1)).sum =
      (T.map fun u => ((u.2.1 : ℂ) + u.2.2 * t) *
        P.packVal N d t (κ + (b - u.1) - 16 ^ N)).sum :=
    congrArg List.sum (List.map_congr_left fun u hu => by
      have := (h.labs u hu).1
      rw [show κ + (b - u.1) - 16 ^ N = m.base N (κ + m.k * 16 ^ N) - u.1 by omega])
  rw [h2] at h1
  have h3 := from_sum (P.packVal N d t) (t : ℂ) y (16 ^ N) κ b h.ok.same
  have h4 : κ + M.F - 16 ^ N = κ + m.k * 16 ^ N := by
    rw [h.F, add_mul, one_mul]
    omega
  split_ifs with h5
  · rw [Terms.sum, h3, h.a'', ev_wordZ h.small', h4,
      show κ + (b - l.e) - 16 ^ N = κ + m.k * 16 ^ N by omega, ← h1]
    push_cast
    ring
  · rw [Terms.sum, Terms.sum, h3, h.a, h.ok.word, ev_wordZ h.small, ev_wordZ h.ok.small, h4, ← h1]
    have h6 : κ + Nat.sub b l.e - 16 ^ N = κ + (b - l.e) - 16 ^ N := rfl
    rw [h6]
    push_cast
    ring

/-- **The table of a change**: the relations satisfy a condition `A` if it follows from three
facts, the conditions on the labels and degrees, the range of the seeds, and the relation between
the values. -/
theorem MoveMap.all {A : (ℕ → Bool) → (ℕ → Terms) → Prop} (h : P.ChgOk m)
    (hK : (P.sec m.k).K = N) (hK' : (P.sec m.k').K = N)
    (hNl : (P.sec m.k).N = Nl) (hNl' : (P.sec m.k').N = Nl) (hM : M.ok N B fr m = true)
    {Bx : QED.Algebra.RowCert.Box} (hB : fr = true → Bx.D + 1 ≤ Bx.S)
    (hA : ∀ ok T, OpFitsAt (16 ^ N) Bx (IsLab N Nl (· < B)) ok T →
      (∀ κ, ok κ = true → κ < 16 ^ N ∧ ∀ a < N, Nl ≤ a → dgt κ a ≤ 6) →
      (∀ d t : ℝ, 0 < d → 0 ≤ t → P.Fine d t m.k → P.Fine d t m.k' → ∀ y : ℂ,
        OpSound (16 ^ N) (P.packVal N d t) (t : ℂ) y ok T) → A ok T) :
    (M.t.tab (4 * N) M.F M.C M.G).All A := by
  have h0 : M.t.ok N fr m.D M.c m.fs = true := by
    have h1 := hM
    simp only [MoveMap.ok, Bool.and_eq_true] at h1
    exact h1.2.2.2.2.2.2.2
  revert h0
  induction M.t with
  | nil => exact fun _ => trivial
  | nd l r il ir =>
    intro h0
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h0
    exact ⟨il h1, ir h2⟩
  | leaf l =>
    intro h0
    have h1 := fun κ (hκ : l.c.ok (4 * N) κ = true) => M.leafAt h hK hK' hNl hNl' hM h0 hκ
    refine hA _ _ (fun κ hκ => ?_) (fun κ hκ => ?_) fun d t hd h0 hF hF' y κ hκ => ?_
    · obtain ⟨T, h2⟩ := h1 κ hκ
      exact h2.fits hB
    · obtain ⟨T, h2⟩ := h1 κ hκ
      exact ⟨h2.lt, h2.num⟩
    · obtain ⟨T, h2⟩ := h1 κ hκ
      exact h2.sum_eq h hK hK' hd h0 hF hF' y

/-- **A table of changes**: it is enough to have the condition for each change. -/
theorem MTab.all {A : (ℕ → Bool) → (ℕ → Terms) → Prop} {ms : List Chg} {v : ℕ}
    (hA : ∀ m ∈ ms, ∀ M : MoveMap, M.ok N B fr m = true → (M.t.tab v M.F M.C M.G).All A) :
    ∀ {t : MTab}, t.ok N B fr ms = true → (t.tab v).All A
  | nil, _ => trivial
  | nd l r, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨MTab.all (t := l) hA h1, MTab.all (t := r) hA h2⟩
  | mp M, h => by
    rw [MTab.ok] at h
    cases h1 : ms[M.i]? with
    | none =>
      rw [h1] at h
      exact absurd h Bool.false_ne_true
    | some m =>
      rw [h1] at h
      exact hA m (List.mem_of_getElem? h1) M h

end Main

end QED.DimReg.GaussCert
