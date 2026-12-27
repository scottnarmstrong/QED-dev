/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Route

/-!
# Kernel checks of linear combinations: the run

A certificate for `∑ p_κ(d, t) J(κ) = 0` is a list of steps (`Stp`): multiples of relations by
integration by parts, multiples of changes of routing, and the removal of labels by a change of
routing or because they vanish. `check` adds the combination and the multiples of the relations in a
tree of labels, removes labels, and tests that all coefficients of the result are zero.
`check_sound`: then the combination vanishes.

The multipliers need no other property than to be polynomials with small coefficients. A multiplier
(`Mul`) is one number whose digits of `H` bits are the coefficients, and `mulV` computes its value
at the large point.
-/

@[expose] public section

open QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussCert

/-! ### Multipliers -/

/-- **A multiplier**: a polynomial with `a` powers of the first and `b` powers of the second
variable, with coefficients between `-2^(H-1)` and `2^(H-1)`. The digits of `g` with `H` bits are
the coefficients plus `2^(H-1)`, from the highest power to the lowest. -/
structure Mul where
  /-- The number of bits. -/
  H : ℕ
  /-- The number of powers of the first variable. -/
  a : ℕ
  /-- The number of powers of the second variable. -/
  b : ℕ
  /-- The coefficients. -/
  g : ℕ

/-- Reads `a` coefficients as natural numbers. `X` is the value of the first variable, `M = 2^H`. -/
noncomputable def rowN (H M X g a : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (nat_lit 0) (fun k ih =>
    Nat.add (Nat.mul ih X) (Nat.mod (Nat.shiftRight g (Nat.mul H k)) M)) a

/-- Reads `b` rows of `a` coefficients. `Y` is the value of the second variable. -/
noncomputable def rowsN (H M X Y g a b : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (nat_lit 0) (fun j ih => Nat.add (Nat.mul ih Y)
    (force (Nat.shiftRight g (Nat.mul (Nat.mul H a) j)) fun g => rowN H M X g a)) b

/-- The number whose `a` digits at the base `X` are `1`. -/
noncomputable def oneN (X a : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (nat_lit 0) (fun _ ih => Nat.succ (Nat.mul ih X)) a

/-- The value of the polynomial with `a` times `b` coefficients `1`. -/
noncomputable def onesN (X Y a b : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (nat_lit 0) (fun _ ih => Nat.add (Nat.mul ih Y) (oneN X a)) b

/-- Continues with the value of the multiplier and a bound for its coefficients. The coefficients
are read as natural numbers, and `2^(H-1)` is subtracted from all of them at the end. -/
noncomputable def Mul.run (m : Mul) (X Y D : ℕ) (c : ℤ → ℕ → Bool) : Bool :=
  Bool.and (Nat.blt (Nat.succ m.a) D)
    (force (Nat.shiftLeft (nat_lit 1) (Nat.pred m.H)) fun h =>
      force (Nat.shiftLeft (nat_lit 1) m.H) fun M =>
        force (rowsN m.H M X Y m.g m.a m.b) fun u =>
          force (Nat.mul h (onesN X Y m.a m.b)) fun w =>
            forceZ (Int.subNatNat u w) fun v =>
              force (Nat.mul (Nat.mul m.a m.b) h) fun n => c v n)

section Mul

variable {K : Type*} [CommRing K] {W D : ℕ} {x y : K}

theorem Good.of_le {e n n' : ℕ} {v : ℤ} {a : K} (h : Good W D e x y v n a) (hn : n ≤ n') :
    Good W D e x y v n' a := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, h2.trans hn, h3⟩

theorem Good.cast {e n n' : ℕ} {v v' : ℤ} {a : K} (h : Good W D e x y v n a) (hv : v = v')
    (hn : n = n') : Good W D e x y v' n' a := by
  subst hv hn
  exact h

theorem Good.mulX {e n : ℕ} {v : ℤ} {a : K} (h : Good W D e x y v n a) :
    Good W D (e + 1) x y (v * (bs W : ℤ)) n (a * x) := by
  simpa using h.mul (Good.intX (W := W) (D := D) (x := x) (y := y) 1)

theorem Good.mulY {e n : ℕ} {v : ℤ} {a : K} (h : Good W D e x y v n a) :
    Good W D e x y (v * (bs W : ℤ) ^ D) n (a * y) := by
  simpa using h.mul (Good.intY (W := W) (D := D) (e := 0) (x := x) (y := y) 1)

theorem digit_le {H : ℕ} (hH : 0 < H) (g : ℕ) :
    ((g % 2 ^ H : ℕ) - (2 ^ (H - 1) : ℕ) : ℤ).natAbs ≤ 2 ^ (H - 1) := by
  have h1 : g % 2 ^ H < 2 ^ H := Nat.mod_lt _ (by positivity)
  have h2 : 2 ^ H = 2 * 2 ^ (H - 1) := by rw [← pow_succ', Nat.sub_add_cancel hH]
  omega

theorem rowN_good {H : ℕ} (hH : 0 < H) (g : ℕ) : ∀ a : ℕ, ∃ u : K, Good W D a x y
    ((rowN H (2 ^ H) (bs W) g a : ℤ) - (2 ^ (H - 1) : ℕ) * (oneN (bs W) a : ℤ))
      (a * 2 ^ (H - 1)) u
  | 0 => ⟨0, by simpa [rowN, oneN] using Good.zero (x := x) (y := y) 0⟩
  | a + 1 => by
    obtain ⟨u, h⟩ := rowN_good hH g a
    have h1 := h.mulX.add (Good.int (W := W) (D := D) (e := a + 1) (x := x) (y := y)
      (((g >>> (H * a)) % 2 ^ H : ℕ) - (2 ^ (H - 1) : ℕ) : ℤ))
    have h2 := h1.of_le (Nat.add_le_add_left (digit_le hH (g >>> (H * a))) _)
    have h3 : rowN H (2 ^ H) (bs W) g (a + 1) =
      rowN H (2 ^ H) (bs W) g a * bs W + (g >>> (H * a)) % 2 ^ H := rfl
    have h4 : oneN (bs W) (a + 1) = oneN (bs W) a * bs W + 1 := rfl
    refine ⟨_, h2.cast ?_ ?_⟩
    · rw [h3, h4]
      push_cast
      ring
    · ring

theorem rowsN_good {H : ℕ} (hH : 0 < H) (g a : ℕ) : ∀ b : ℕ, ∃ u : K, Good W D a x y
    ((rowsN H (2 ^ H) (bs W) (bs W ^ D) g a b : ℤ) -
      (2 ^ (H - 1) : ℕ) * (onesN (bs W) (bs W ^ D) a b : ℤ)) (a * b * 2 ^ (H - 1)) u
  | 0 => ⟨0, by simpa [rowsN, onesN] using Good.zero (x := x) (y := y) 0⟩
  | b + 1 => by
    obtain ⟨u, h⟩ := rowsN_good hH g a b
    obtain ⟨u', h'⟩ := rowN_good (W := W) (D := D) (x := x) (y := y) hH (g >>> (H * a * b)) a
    have h3 : rowsN H (2 ^ H) (bs W) (bs W ^ D) g a (b + 1) =
        rowsN H (2 ^ H) (bs W) (bs W ^ D) g a b * bs W ^ D +
          force (g >>> (H * a * b)) fun g => rowN H (2 ^ H) (bs W) g a := rfl
    have h4 : onesN (bs W) (bs W ^ D) a (b + 1) =
      onesN (bs W) (bs W ^ D) a b * bs W ^ D + oneN (bs W) a := rfl
    refine ⟨_, (h.mulY.add h').cast ?_ ?_⟩
    · rw [h3, h4, force_eq]
      push_cast
      ring
    · ring

theorem Mul.sound {m : Mul} (hH : 0 < m.H) {c : ℤ → ℕ → Bool}
    (h : m.run (bs W) (bs W ^ D) D c = true) :
    ∃ v n u, c v n = true ∧ m.a + 1 < D ∧ Good W D m.a x y v n (u : K) := by
  have h' : (Nat.blt (m.a + 1) D && force (1 <<< (m.H - 1)) fun h => force (1 <<< m.H) fun M =>
      force (rowsN m.H M (bs W) (bs W ^ D) m.g m.a m.b) fun u =>
        force (h * onesN (bs W) (bs W ^ D) m.a m.b) fun w =>
          forceZ (Int.subNatNat u w) fun v => force (m.a * m.b * h) fun n => c v n) = true := h
  simp only [force_eq, forceZ_eq, Nat.one_shiftLeft, Bool.and_eq_true] at h'
  obtain ⟨u, h1⟩ := rowsN_good (W := W) (D := D) (x := x) (y := y) hH m.g m.a m.b
  refine ⟨_, _, u, h'.2, by simpa using h'.1, ?_⟩
  rw [Int.subNatNat_eq_coe]
  push_cast at h1 ⊢
  exact h1

end Mul

/-! ### Rows -/

/-- Adds a multiple of the sum of the changes of the variables, times the powers. -/
noncomputable def rowK (Y : ℕ) (P : Prob) (ls : List Lin) : ℕ → Step :=
  List.rec (motive := fun _ => ℕ → Step) (fun _ _ _ _ T c => c T)
    (fun ℓ _ ih h v n κ T c => force (digit κ h) fun g => force (Nat.succ h) fun h' =>
      cif Nat.beq g (nat_lit 6) then ih h' v n κ T c else
      cif Nat.ble g (nat_lit 14) then
        forceZ (Int.subNatNat g (nat_lit 6)) fun z => forceZ (Int.mul v z) fun v' =>
        force (Nat.mul n z.natAbs) fun n' =>
        force (Nat.add κ (Nat.shiftLeft (nat_lit 1) (Nat.mul (nat_lit 4) h))) fun κ' =>
          linE Y (ℓ.c₀ P) (ℓ.c₁ P) ℓ.cs addS v' n' κ' T fun T => ih h' v n κ T c
      else false) ls

/-- The powers from the number `h` on are at most `0`, for `M` variables. -/
noncomputable def numLe (κ N M : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun h ih => Bool.and (Nat.ble (digit κ (Nat.add N h)) (nat_lit 6)) ih) M

/-- The powers from the number `h` on are `0`, for `M` variables. -/
noncomputable def numEq (κ N M : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun h ih => Bool.and (Nat.beq (digit κ (Nat.add N h)) (nat_lit 6)) ih) M

/-- The number of the sector of a label. -/
def secOf (κ : ℕ) : ℕ := Nat.shiftRight κ (nat_lit 36)

/-- The labels `κ` and `κ'` fit to the entries. -/
noncomputable def fits (κ κ' : ℕ) (es : List Ent) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun e _ ih h => Bool.and (Ent.rec (motive := fun _ => Bool)
      (fun b => Nat.beq (digit κ h) (digit κ' b)) (fun _ => Nat.ble (digit κ h) (nat_lit 6)) e)
        (ih (Nat.succ h))) es

theorem numLe_iff {κ N : ℕ} : ∀ {M : ℕ}, numLe κ N M = true → ∀ h < M, dgt κ (N + h) ≤ 6
  | M + 1, H, h, hh => by
    have h' : (Nat.ble (digit κ (N + M)) 6 && numLe κ N M) = true := H
    rw [Bool.and_eq_true, Nat.ble_eq, digit_eq] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hh | rfl
    · exact numLe_iff h'.2 h hh
    · exact h'.1

theorem numEq_iff {κ N : ℕ} : ∀ {M : ℕ}, numEq κ N M = true → ∀ h < M, dgt κ (N + h) = 6
  | M + 1, H, h, hh => by
    have h' : (Nat.beq (digit κ (N + M)) 6 && numEq κ N M) = true := H
    rw [Bool.and_eq_true, Nat.beq_eq, digit_eq] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hh | rfl
    · exact numEq_iff h'.2 h hh
    · exact h'.1

theorem secOf_eq (κ : ℕ) : secOf κ = κ / 16 ^ 9 := by
  change κ >>> 36 = _
  rw [Nat.shiftRight_eq_div_pow]
  norm_num

theorem fits_iff {κ κ' : ℕ} : ∀ {es : List Ent} {h : ℕ}, fits κ κ' es h = true → Fits κ κ' es h
  | [], _, _ => trivial
  | .kept b :: es, h, H => by
    have h' : (Nat.beq (digit κ h) (digit κ' b) && fits κ κ' es (h + 1)) = true := H
    rw [Bool.and_eq_true, Nat.beq_eq, digit_eq, digit_eq] at h'
    exact ⟨h'.1, fits_iff h'.2⟩
  | .lin _ :: es, h, H => by
    have h' : (Nat.ble (digit κ h) 6 && fits κ κ' es (h + 1)) = true := H
    rw [Bool.and_eq_true, Nat.ble_eq, digit_eq] at h'
    exact ⟨h'.1, fits_iff h'.2⟩

section Sound

variable {P : Prob} {W D e : ℕ} {x : ℂ} {d t : ℝ}

theorem rowK_ok (κ v n b) : ∀ (ls : List Lin) (h T c a),
    rowK (bs W ^ D) P ls h v n κ T c = true → Good W D e x (t : ℂ) v n b →
      T.Rep W D e x (t : ℂ) (P.value d t) a → RowDom ls h κ ∧
        ∃ T', c T' = true ∧
          T'.Rep W D e x (t : ℂ) (P.value d t) (a + b * rowV P d t ls h κ)
  | [], h, T, c, a, H, _, hT => ⟨trivial, T, H, by simpa [rowV] using hT⟩
  | ℓ :: ls, h, T, c, a, H, hb, hT => by
    have h' : (force (digit κ h) fun g => force (h + 1) fun h' =>
        cif Nat.beq g 6 then rowK (bs W ^ D) P ls h' v n κ T c else
        cif Nat.ble g 14 then
          forceZ (Int.subNatNat g 6) fun z => forceZ (v * z) fun v' =>
          force (n * z.natAbs) fun n' => force (κ + 1 <<< (4 * h)) fun κ' =>
            linE (bs W ^ D) (ℓ.c₀ P) (ℓ.c₁ P) ℓ.cs addS v' n' κ' T fun T =>
              rowK (bs W ^ D) P ls h' v n κ T c
        else false : Bool) = true := H
    simp only [force_eq, forceZ_eq] at h'
    rw [digit_eq] at h'
    rcases cond_true h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · replace h1 := Nat.eq_of_beq_eq_true h1
      obtain ⟨h3, T', h4, h5⟩ := rowK_ok κ v n b ls (h + 1) T c a h2 hb hT
      exact ⟨⟨fun h6 => absurd h1 h6, h3⟩, T', h4, by simpa [rowV, h1] using h5⟩
    · rcases cond_true h2 with ⟨h3, h4⟩ | ⟨-, h4⟩
      · have h5 : κ + 1 <<< (4 * h) = κ + 16 ^ h := by
          rw [Nat.one_shiftLeft, pow_mul]; norm_num
        rw [h5] at h4
        obtain ⟨⟨h6, -⟩, T₁, h7, h8⟩ := linE_ok addS_ok _ _ _ _ _ _ _ _ _ _ h4
          (hb.mul (Good.int (e := 0) _)) hT
        obtain ⟨h9, T', h10, h11⟩ := rowK_ok κ v n b ls (h + 1) T₁ c _ h7 hb h8
        refine ⟨⟨fun _ => ⟨Nat.le_of_ble_eq_true h3, fun u hu => (h6 u hu).1⟩, h9⟩, T', h10, ?_⟩
        rw [Int.subNatNat_eq_coe] at h11
        convert h11 using 1
        rw [rowV, linV]
        push_cast
        ring
      · exact absurd h4 Bool.false_ne_true

/-! ### Steps -/

/-- A checked move. -/
abbrev Prob.Mov (P : Prob) := {m : GaussCert.Mov // m.ok P = true}

/-- A checked change of routing. -/
abbrev Prob.Route (P : Prob) := {r : GaussCert.Route // r.ok P = true}

/-- A checked set of vanishing labels. -/
abbrev Prob.Zer (P : Prob) := {z : GaussCert.Zer // z.ok P = true}

/-- **A step of a certificate.** -/
inductive Stp (P : Prob) where
  /-- Multiples of the relations of a move, for a list of labels. -/
  | mov (m : P.Mov) (l : List (ℕ × Mul))
  /-- Multiples of a change of routing, from the first to the second label. -/
  | sym (r : P.Route) (l : List (ℕ × ℕ × Mul))
  /-- Labels which are replaced by a change of routing. -/
  | sub (r : P.Route) (l : List (ℕ × ℕ))
  /-- Labels which vanish. -/
  | zer (z : P.Zer) (l : List ℕ)

/-- A step of the check: from a tree to a new tree. -/
abbrev Act := T → (T → Bool) → Bool

/-- One after the other. -/
noncomputable def acts {α : Type} (f : α → Act) (l : List α) : Act :=
  List.rec (motive := fun _ => Act) (fun T c => c T) (fun a _ ih T c => f a T fun T => ih T c) l

/-- Adds a multiple of the relation of a move. -/
noncomputable def movK (X Y D : ℕ) (P : Prob) (m : Mov) (p : ℕ × Mul) : Act := fun T c =>
  Bool.and (Nat.beq (secOf p.1) m.k) (Bool.and (numLe p.1 (P.sec m.k).N (P.sec m.k).M)
    (Bool.and (Nat.blt (nat_lit 0) p.2.H) (p.2.run X Y D fun v n =>
      rowK Y P m.ls (nat_lit 0) v n p.1 T fun T =>
        cif Nat.beq m.i m.j then T.add p.1 (Int.neg (Int.mul v (Int.ofNat X))) n c else c T)))

/-- The label `κ'` belongs to the change of routing of the label `κ`. -/
noncomputable def goes (P : Prob) (r : Route) (κ κ' : ℕ) : Bool :=
  Bool.and (Nat.beq (secOf κ) r.k) (Bool.and (Nat.beq (secOf κ') r.k')
    (Bool.and (numEq κ' (P.sec r.k').N (P.sec r.k').M) (fits κ κ' r.es (nat_lit 0))))

/-- Adds a multiple of a change of routing. -/
noncomputable def symK (X Y D : ℕ) (P : Prob) (r : Route) (p : ℕ × ℕ × Mul) : Act := fun T c =>
  Bool.and (goes P r p.1 p.2.1) (Bool.and (Nat.blt (nat_lit 0) p.2.2.H)
    (p.2.2.run X Y D fun v n => T.add p.1 (Int.neg v) n fun T =>
      expand Y P (powers p.1 r.es (nat_lit 0)) v n p.2.1 T c))

/-- Replaces a label by a change of routing. -/
noncomputable def subK (Y : ℕ) (P : Prob) (r : Route) (p : ℕ × ℕ) : Act := fun T c =>
  Bool.and (goes P r p.1 p.2) (T.take p.1 fun v n T =>
    expand Y P (powers p.1 r.es (nat_lit 0)) v n p.2 T c)

/-- Removes a label which vanishes. -/
noncomputable def zerK (z : Zer) (κ : ℕ) : Act := fun T c =>
  Bool.and (Nat.beq (secOf κ) z.k)
    (Bool.and (List.rec true (fun h _ ih => Bool.and (Nat.ble (digit κ h) (nat_lit 6)) ih) z.rest)
      (T.take κ fun _ _ T => c T))

/-- A step. -/
noncomputable def Stp.run (X Y D : ℕ) {P : Prob} : Stp P → Act
  | .mov m l => acts (movK X Y D P m.1) l
  | .sym r l => acts (symK X Y D P r.1) l
  | .sub r l => acts (subK Y P r.1) l
  | .zer z l => acts (zerK z.1) l

/-- What an action does to the sum of a tree: nothing. -/
def ActOk (W D e : ℕ) (x : ℂ) (t : ℝ) (I : ℕ → ℂ) (A : Act) : Prop :=
  ∀ T c a, A T c = true → T.Rep W D e x (t : ℂ) I a →
    ∃ T', c T' = true ∧ T'.Rep W D e x (t : ℂ) I a

theorem acts_ok {α : Type} {f : α → Act} {I : ℕ → ℂ} (h : ∀ a, ActOk W D e x t I (f a)) :
    ∀ l : List α, ActOk W D e x t I (acts f l)
  | [], T, _, _, H, hT => ⟨T, H, hT⟩
  | a :: l, T, c, b, H, hT => by
    have h' : f a T (fun T => acts f l T c) = true := H
    obtain ⟨T', h1, h2⟩ := h a _ _ _ h' hT
    exact acts_ok h l _ _ _ h1 h2

theorem goes_iff {r : Route} {κ κ' : ℕ} (h : goes P r κ κ' = true) : κ / 16 ^ 9 = r.k ∧
    κ' / 16 ^ 9 = r.k' ∧ (∀ i < (P.sec r.k').M, dgt κ' ((P.sec r.k').N + i) = 6) ∧
      Fits κ κ' r.es 0 := by
  simp only [goes, Bool.and_eq_true, Nat.beq_eq, secOf_eq] at h
  exact ⟨h.1, h.2.1, numEq_iff h.2.2.1, fits_iff h.2.2.2⟩

/-- What has to be known about the parameters and the sectors. -/
structure Prob.Good (P : Prob) (d t : ℝ) : Prop where
  pos : 0 < d
  irr : Irr d
  nonneg : 0 ≤ t
  le : ∀ k, (P.sec k).N + (P.sec k).M ≤ 9
  fine : ∀ k < P.secs.length, P.Fine d t k

variable (hP : P.Good d t)
include hP

theorem movK_ok (m : P.Mov) (p : ℕ × Mul) :
    ActOk W D (D - 1) (d : ℂ) t (P.value d t) (movK (bs W) (bs W ^ D) D P m.1 p) := by
  intro T c a h hT
  simp only [movK, Bool.and_eq_true, Nat.beq_eq, secOf_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨v, n, u, h5, h6, h7⟩ := Mul.sound (x := (d : ℂ)) (y := (t : ℂ)) (by simpa using h3) h4
  obtain ⟨h8, T₁, h9, h10⟩ := rowK_ok _ _ _ _ _ _ _ _ _ h5 (h7.mono (by omega)) hT
  have hm := m.2
  simp only [Mov.ok, Bool.and_eq_true, decide_eq_true_eq] at hm
  have h11 := m.1.relation m.2 (hP.fine _ hm.1) ⟨h1, numLe_iff h2⟩ h8
  rcases cond_true h9 with ⟨h12, h13⟩ | ⟨h12, h13⟩
  · rw [ite_eq_left (Nat.eq_of_beq_eq_true h12)] at h11
    have h14 : GaussCert.Good W D (D - 1) (d : ℂ) (t : ℂ) (-(v * ((bs W : ℕ) : ℤ))) n
        (-(u * d)) := by
      have h15 := (h7.mulX.mul (Good.int (W := W) (D := D) (e := 0) (x := (d : ℂ))
        (y := (t : ℂ)) (-1))).mono (e' := D - 1) (by omega)
      simpa using h15
    obtain ⟨T', h16, h17⟩ := T₁.add_sound h14 h13 h10
    refine ⟨T', h16, ?_⟩
    rw [← h11] at h17
    convert h17 using 1
    ring
  · rw [ite_eq_right fun h => by
      rw [h] at h12; exact absurd (Nat.beq_refl _) (by rw [h12]; exact Bool.false_ne_true)] at h11
    refine ⟨T₁, h13, ?_⟩
    rw [← h11] at h10
    simpa using h10

theorem route_ok {r : Route} (hr : r.ok P = true) {κ κ' : ℕ} (h : goes P r κ κ' = true)
    {v n T c a b}
    (h1 : expand (bs W ^ D) P (powers κ r.es 0) v n κ' T c = true)
    (hb : GaussCert.Good W D e (d : ℂ) (t : ℂ) v n b)
    (hT : T.Rep W D e (d : ℂ) (t : ℂ) (P.value d t) a) :
    ∃ T', c T' = true ∧ T'.Rep W D e (d : ℂ) (t : ℂ) (P.value d t) (a + b * P.value d t κ) := by
  obtain ⟨h2, h3, h4, h5⟩ := goes_iff h
  have hr' := hr
  simp only [Route.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hr'
  rw [Route.relation hr hP.pos (hP.fine _ hr'.1) (hP.fine _ hr'.2.1) h2 h3 h4 h5]
  refine expand_ok hP.le (fun ℓ hℓ => ?_) _ _ _ _ _ _ _ h3 h1 hb hT
  obtain ⟨i, hi, h6⟩ := List.mem_iff_getElem.1 (mem_powers hℓ)
  have h7 := (hr'.2.2.2.2.2.2.2.2.2 i (by rw [← hr'.2.2.1]; exact hi)).2.1
  have h8 : r.es' i = .lin ℓ := by simp [Route.es', hi, h6]
  rw [h8] at h7
  exact h7

theorem symK_ok (r : P.Route) (p : ℕ × ℕ × Mul) :
    ActOk W D (D - 1) (d : ℂ) t (P.value d t) (symK (bs W) (bs W ^ D) D P r.1 p) := by
  intro T c a h hT
  simp only [symK, Bool.and_eq_true] at h
  obtain ⟨h1, h3, h4⟩ := h
  obtain ⟨v, n, u, h5, h6, h7⟩ := Mul.sound (x := (d : ℂ)) (y := (t : ℂ)) (by simpa using h3) h4
  replace h7 := h7.mono (e' := D - 1) (by omega)
  have h8 : GaussCert.Good W D (D - 1) (d : ℂ) (t : ℂ) (-v) n (-u) := by
    simpa using h7.mul (Good.int (W := W) (D := D) (e := 0) (x := (d : ℂ)) (y := (t : ℂ)) (-1))
  obtain ⟨T₁, h9, h10⟩ := T.add_sound h8 h5 hT
  obtain ⟨T', h11, h12⟩ := route_ok hP r.2 h1 h9 h7 h10
  refine ⟨T', h11, ?_⟩
  convert h12 using 1
  ring

theorem subK_ok (r : P.Route) (p : ℕ × ℕ) :
    ActOk W D e (d : ℂ) t (P.value d t) (subK (bs W ^ D) P r.1 p) := by
  intro T c a h hT
  simp only [subK, Bool.and_eq_true] at h
  obtain ⟨v, n, T₁, b, a', h1, h2, h3, rfl⟩ := T.take_sound h.2 hT
  exact route_ok hP r.2 h.1 h1 h2 h3

theorem zerK_ok (z : P.Zer) (κ : ℕ) :
    ActOk W D e (d : ℂ) t (P.value d t) (zerK z.1 κ) := by
  intro T c a h hT
  simp only [zerK, Bool.and_eq_true, Nat.beq_eq, secOf_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨v, n, T₁, b, a', h4, -, h5, rfl⟩ := T.take_sound h3 hT
  have hz := z.2
  simp only [Zer.ok, Bool.and_eq_true, decide_eq_true_eq] at hz
  have h6 : ∀ h ∈ z.1.rest, dgt κ h ≤ 6 := by
    generalize z.1.rest = l at h2
    induction l with
    | nil => simp
    | cons h l ih =>
      have h7 : (Nat.ble (digit κ h) 6 && _) = true := h2
      rw [Bool.and_eq_true, Nat.ble_eq, digit_eq] at h7
      intro h' hh
      rcases List.mem_cons.1 hh with rfl | hh
      · exact h7.1
      · exact ih h7.2 h' hh
  rw [z.1.relation z.2 hP.pos hP.irr hP.nonneg (hP.fine _ hz.1) h1 h6]
  exact ⟨T₁, h4, by simpa using h5⟩

theorem Stp.run_ok (s : Stp P) :
    ActOk W D (D - 1) (d : ℂ) t (P.value d t) (s.run (bs W) (bs W ^ D) D) := by
  cases s with
  | mov m l => exact acts_ok (movK_ok hP m) l
  | sym r l => exact acts_ok (symK_ok hP r) l
  | sub r l => exact acts_ok (subK_ok hP r) l
  | zer z l => exact acts_ok (zerK_ok hP z) l

end Sound

/-! ### The certificate -/

/-- The value of a polynomial with the monomials `(i, j, c)` at the large point. -/
noncomputable def polyZ (W D : ℕ) (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  List.rec (motive := fun _ => ℤ) (Int.ofNat (nat_lit 0)) (fun u _ ih =>
    Int.add (Int.mul u.2.2 (Int.ofNat (Nat.pow
      (Nat.add (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1000003))
      (Nat.add u.1 (Nat.mul D u.2.1))))) ih) l

/-- The sum of the absolute values of the coefficients. -/
noncomputable def polyN (l : List (ℕ × ℕ × ℤ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) (nat_lit 0) (fun u _ ih => Nat.add (Int.natAbs u.2.2) ih) l

/-- The first exponents are below `D`. -/
noncomputable def polyD (D : ℕ) (l : List (ℕ × ℕ × ℤ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun u _ ih => Bool.and (Nat.blt u.1 D) ih) l

/-- Adds a term of the combination. -/
noncomputable def termK (W D : ℕ) (p : ℕ × List (ℕ × ℕ × ℤ)) : Act := fun T c =>
  Bool.and (polyD D p.2) (forceZ (polyZ W D p.2) fun v => force (polyN p.2) fun n =>
    T.add p.1 v n c)

/-- The coefficients in the tree are zero. -/
noncomputable def T.empty (q : T) : Bool :=
  T.rec (motive := fun _ => Bool) (fun _ v n => Bool.and (izero v) (Nat.beq n (nat_lit 0)))
    (fun _ _ _ il ir => Bool.and il ir) q

/-- **The check** that the combination `E` vanishes, with the tree `T` of all labels. -/
noncomputable def check {P : Prob} (W D : ℕ) (T : T) (E : List (ℕ × List (ℕ × ℕ × ℤ)))
    (l : List (Stp P)) : Bool :=
  Bool.and (Nat.blt (nat_lit 0) D) (Bool.and T.empty
    (force (Nat.add (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1000003)) fun X =>
      force (Nat.pow X D) fun Y =>
        force (Nat.shiftLeft (nat_lit 1) (Nat.pred W)) fun B =>
          acts (termK W D) E T fun T => acts (Stp.run X Y D) l T fun T =>
            Bool.and (Nat.blt (nat_lit 0) W) (T.zeros B)))

section Final

variable {P : Prob} {W D : ℕ} {d t : ℝ}

theorem polyZ_eq (l : List (ℕ × ℕ × ℤ)) : polyZ W D l = evL l (bs W : ℤ) ((bs W : ℤ) ^ D) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have h1 : polyZ W D (u :: l) =
      u.2.2 * (((1 <<< W + 1000003) ^ (u.1 + D * u.2.1) : ℕ) : ℤ) + polyZ W D l := rfl
    rw [h1, ih, evL_cons, Nat.one_shiftLeft, bs_eq]
    push_cast
    rw [← pow_mul, mul_assoc, ← pow_add]

theorem polyN_eq (l : List (ℕ × ℕ × ℤ)) : polyN l = nrm l := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [nrm_cons, ← ih]; rfl

theorem polyD_iff {l : List (ℕ × ℕ × ℤ)} (h : polyD D l = true) : ∀ u ∈ l, u.1 ≤ D - 1 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    have h' : (Nat.blt u.1 D && polyD D l) = true := h
    rw [Bool.and_eq_true] at h'
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · have : w.1 < D := by simpa using h'.1
      omega
    · exact ih h'.2 w hw

theorem T.start_of_empty : ∀ {T : T}, T.empty = true → T.start
  | .lf _ v n, h => by
    have h' : (izero v && Nat.beq n 0) = true := h
    rw [Bool.and_eq_true, izero_iff, Nat.beq_eq] at h'
    exact h'
  | .nd _ l r, h => by
    have h' : (l.empty && r.empty) = true := h
    rw [Bool.and_eq_true] at h'
    exact ⟨T.start_of_empty h'.1, T.start_of_empty h'.2⟩

/-- **A certificate that passes the check proves that the combination vanishes.** -/
theorem check_sound (hP : P.Good d t) {T : T} {E : List (ℕ × List (ℕ × ℕ × ℤ))} {l : List (Stp P)}
    (h : check W D T E l = true) :
    (E.map fun p => evL p.2 (d : ℂ) (t : ℂ) * P.value d t p.1).sum = 0 := by
  have h' : (Nat.blt 0 D && (T.empty && force (1 <<< W + 1000003) fun X => force (X ^ D) fun Y =>
      force (1 <<< (W - 1)) fun B => acts (termK W D) E T fun T =>
        acts (Stp.run X Y D) l T fun T => (Nat.blt 0 W && T.zeros B))) = true := h
  simp only [force_eq, Nat.one_shiftLeft, bs_eq, Bool.and_eq_true] at h'
  obtain ⟨h0, h1, h2⟩ := h'
  have hD : 0 < D := by simpa using h0
  have key : ∀ (E : List (ℕ × List (ℕ × ℕ × ℤ))) (T : GaussCert.T) (c : GaussCert.T → Bool) (a : ℂ),
      acts (termK W D) E T c = true → T.Rep W D (D - 1) (d : ℂ) (t : ℂ) (P.value d t) a →
        ∃ T', c T' = true ∧ T'.Rep W D (D - 1) (d : ℂ) (t : ℂ) (P.value d t)
          (a + (E.map fun p => evL p.2 (d : ℂ) (t : ℂ) * P.value d t p.1).sum) := by
    intro E
    induction E with
    | nil => exact fun T c a H hT => ⟨T, H, by simpa using hT⟩
    | cons p E ih =>
      intro T c a H hT
      have H' : (polyD D p.2 && forceZ (polyZ W D p.2) fun v => force (polyN p.2) fun n =>
        T.add p.1 v n fun T => acts (termK W D) E T c) = true := H
      rw [Bool.and_eq_true, forceZ_eq, force_eq, polyZ_eq, polyN_eq] at H'
      obtain ⟨T₁, h3, h4⟩ := T.add_sound
        (Good.of_list (x := (d : ℂ)) (y := (t : ℂ)) p.2 (polyD_iff H'.1)) H'.2 hT
      obtain ⟨T', h5, h6⟩ := ih _ _ _ h3 h4
      refine ⟨T', h5, ?_⟩
      rwa [List.map_cons, List.sum_cons, ← add_assoc]
  obtain ⟨T₁, h3, h4⟩ := key E T _ 0 h2 (T.start_sound (T.start_of_empty h1))
  obtain ⟨T₂, h5, h6⟩ := acts_ok (Stp.run_ok hP) l _ _ _ h3 h4
  rw [Bool.and_eq_true] at h5
  have hW : 0 < W := by simpa using h5.1
  have h7 := T₂.zeros_sound (b := 2 ^ (W - 1)) (by rw [← pow_succ', Nat.sub_add_cancel hW])
    (by omega) h5.2 h6
  rwa [zero_add] at h7

end Final

end QED.DimReg.GaussCert
