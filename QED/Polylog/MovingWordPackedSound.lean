/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordPacked
public import QED.Polylog.MovingWordSeries
public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Soundness of the check by derivatives

Every sum of packed keys has a series of words (`Sum.eval`), for given series `V` of the moving
words and values `A` of the atoms. If the table is correct for `V` and `A` (`Table.Ok`), the
checks of `MovingWordPacked` prove equality of series.
-/

@[expose] public section

namespace QED.Polylog.MwordPacked

open WordSeries

theorem beq_ne {j k : ℕ} (h : j ≠ k) : Nat.beq j k = false := by
  cases e : Nat.beq j k with
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h
  | false => rfl

theorem mwpForce_eq {R : Type} (n : ℕ) (k : ℕ → R) : mwpForce n k = k n := by
  cases n <;> exact rfl

theorem natMod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem natDiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl
theorem natAdd_eq (a b : ℕ) : Nat.add a b = a + b := rfl
theorem natMul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl

section Eval

variable {R : Type} [CommRing R] (φ : ℕ → R)

/-- Value of a formal sum. -/
def Sum.eval : Sum → R
  | .nil => 0
  | .cons key a b t => ((a : R) - b) * φ key + Sum.eval t

/-- Value of a search tree. -/
def Tree.eval : Tree → R
  | .nil => 0
  | .node l key a b r => Tree.eval l + ((a : R) - b) * φ key + Tree.eval r

/-- Value of the derivative along `k`. -/
def Diff.eval (V : ℕ → R) (k : ℕ) : Diff → R
  | .nil => 0
  | .cons j id a b t => (if k = j then ((a : R) - b) * V id else 0) + Diff.eval V k t

/-- The indices are digits. -/
def Diff.small : Diff → Prop
  | .nil => True
  | .cons _ id _ _ t => id < 4096 ∧ Diff.small t

theorem Tree.ins_eval (key a b : ℕ) (t : Tree) (K : Tree → Bool) (h : t.ins key a b K = true) :
    ∃ t', K t' = true ∧ t'.eval φ = t.eval φ + ((a : R) - b) * φ key := by
  induction t generalizing K with
  | nil => exact ⟨_, h, by simp [Tree.eval]⟩
  | node l q c d r il ir =>
    change cond (Nat.beq key q) (K (.node l q (a + c) (b + d) r)) (cond (Nat.ble key q)
      (l.ins key a b fun l => K (.node l q c d r)) (r.ins key a b fun r => K (.node l q c d r)))
      = true at h
    cases h1 : Nat.beq key q with
    | true =>
      rw [h1] at h
      refine ⟨_, h, ?_⟩
      rw [Nat.eq_of_beq_eq_true h1]
      simp only [Tree.eval]; push_cast; ring
    | false =>
      rw [h1] at h
      cases h2 : Nat.ble key q with
      | true =>
        rw [h2] at h
        obtain ⟨t', h3, h4⟩ := il _ h
        exact ⟨_, h3, by simp only [Tree.eval, h4]; ring⟩
      | false =>
        rw [h2] at h
        obtain ⟨t', h3, h4⟩ := ir _ h
        exact ⟨_, h3, by simp only [Tree.eval, h4]; ring⟩

theorem Tree.toSum_eval (t : Tree) (S : Sum) : (t.toSum S).eval φ = t.eval φ + S.eval φ := by
  induction t generalizing S with
  | nil => simp [Tree.eval, Tree.toSum]
  | node l q a b r il ir =>
    change (cond (Nat.beq a b) (l.toSum (r.toSum S)) (.cons q a b (l.toSum (r.toSum S)))).eval φ = _
    cases h : Nat.beq a b with
    | true =>
      rw [Bool.cond_true, il, ir, Tree.eval, Nat.eq_of_beq_eq_true h]; ring
    | false => rw [Bool.cond_false, Sum.eval, il, ir, Tree.eval]; ring

theorem Tree.eval_of_isNil {t : Tree} (h : (t.toSum .nil).isNil = true) : t.eval φ = 0 := by
  have := t.toSum_eval φ .nil
  cases h' : t.toSum .nil with
  | nil => rw [h'] at this; simpa [Sum.eval] using this.symm
  | cons => rw [h'] at h; exact absurd h (by simp [Sum.isNil])

theorem Sum.sub_eval (E : Sum) (t : Tree) (K : Tree → Bool) (h : E.sub t K = true) :
    ∃ t', K t' = true ∧ t'.eval φ = t.eval φ - E.eval φ := by
  induction E generalizing t with
  | nil => exact ⟨t, h, by simp [Sum.eval]⟩
  | cons key a b E ih =>
    obtain ⟨t1, h1, e1⟩ := Tree.ins_eval φ key b a t _ h
    obtain ⟨t2, h2, e2⟩ := ih _ h1
    exact ⟨t2, h2, by rw [e2, e1, Sum.eval]; ring⟩

theorem Tree.eval_of_isSum {t : Tree} {m : Sum} (h : t.isSum m = true) :
    t.eval φ = m.eval φ := by
  obtain ⟨t', h1, h2⟩ := m.sub_eval φ t _ h
  rw [Tree.eval_of_isNil φ h1] at h2
  exact (sub_eq_zero.1 h2.symm)

theorem Forest.get_node (j k : ℕ) (l r : Forest) (t : Tree) : (Forest.node l k t r).get j =
    cond (Nat.beq j k) t (cond (Nat.ble j k) (l.get j) (r.get j)) := rfl

theorem Forest.ins_eval (k key a b : ℕ) (f : Forest) (K : Forest → Bool)
    (h : f.ins k key a b K = true) : ∃ f', K f' = true ∧ ∀ j,
      (f'.get j).eval φ = (f.get j).eval φ + if j = k then ((a : R) - b) * φ key else 0 := by
  induction f generalizing K with
  | nil =>
    refine ⟨_, h, fun j => ?_⟩
    rw [Forest.get_node]
    by_cases hj : j = k
    · subst hj; simp [Tree.eval, Forest.get]
    · have : Nat.beq j k = false := beq_ne hj
      rw [this]
      cases Nat.ble j k <;> simp [Tree.eval, Forest.get, hj]
  | node l q t r il ir =>
    change cond (Nat.beq k q) (t.ins key a b fun t => K (.node l q t r)) (cond (Nat.ble k q)
      (l.ins k key a b fun l => K (.node l q t r)) (r.ins k key a b fun r => K (.node l q t r)))
      = true at h
    cases h1 : Nat.beq k q with
    | true =>
      rw [h1] at h
      obtain ⟨t', h2, e⟩ := t.ins_eval φ key a b _ h
      obtain rfl := Nat.eq_of_beq_eq_true h1
      refine ⟨_, h2, fun j => ?_⟩
      rw [Forest.get_node, Forest.get_node]
      by_cases hj : j = k
      · subst hj; simp [e]
      · have : Nat.beq j k = false := beq_ne hj
        simp [this, hj]
    | false =>
      have hkq : k ≠ q := Nat.ne_of_beq_eq_false h1
      rw [h1] at h
      cases h2 : Nat.ble k q with
      | true =>
        rw [h2] at h
        obtain ⟨l', h3, e⟩ := il _ h
        refine ⟨_, h3, fun j => ?_⟩
        rw [Forest.get_node, Forest.get_node]
        cases h4 : Nat.beq j q with
        | true =>
          have : j ≠ k := fun e => hkq (e ▸ Nat.eq_of_beq_eq_true h4)
          simp [this]
        | false =>
          cases h5 : Nat.ble j q with
          | true => simpa using e j
          | false =>
            have : j ≠ k := fun e => by rw [e, h2] at h5; exact absurd h5 (by simp)
            simp [this]
      | false =>
        rw [h2] at h
        obtain ⟨r', h3, e⟩ := ir _ h
        refine ⟨_, h3, fun j => ?_⟩
        rw [Forest.get_node, Forest.get_node]
        cases h4 : Nat.beq j q with
        | true =>
          have : j ≠ k := fun e => hkq (e ▸ Nat.eq_of_beq_eq_true h4)
          simp [this]
        | false =>
          cases h5 : Nat.ble j q with
          | true =>
            have : j ≠ k := fun e => by rw [e, h2] at h5; exact absurd h5 (by simp)
            simp [this]
          | false => simpa using e j

end Eval

section Digits

variable {R : Type} [CommRing R] (V : ℕ → R)

/-- Product over the digits of a packed list. -/
def digitProd (p : ℕ) : R := ((Nat.digits 4096 p).map V).prod

@[simp] theorem digitProd_zero : digitProd V 0 = 1 := by simp [digitProd]

variable {V} (hV : V 0 = 1)
include hV

theorem digitProd_step (p : ℕ) : digitProd V p = V (p % 4096) * digitProd V (p / 4096) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [hV]
  · rw [digitProd, Nat.digits_def' (by norm_num) hp, List.map_cons, List.prod_cons, digitProd]

theorem digitProd_cons (p : ℕ) {v : ℕ} (hv : v < 4096) :
    digitProd V (p * 4096 + v) = V v * digitProd V p := by
  rw [digitProd_step hV, show (p * 4096 + v) % 4096 = v by omega,
    show (p * 4096 + v) / 4096 = p by omega]

theorem digitProd_split (j a : ℕ) {b : ℕ} (hb : b < 4096 ^ j) :
    digitProd V (a * 4096 ^ j + b) = digitProd V a * digitProd V b := by
  induction j generalizing b with
  | zero => obtain rfl : b = 0 := by simpa using hb
            simp
  | succ j ih =>
    have h1 : (a * 4096 ^ (j + 1) + b) % 4096 = b % 4096 := by
      rw [pow_succ, ← mul_assoc]; omega
    have h2 : (a * 4096 ^ (j + 1) + b) / 4096 = a * 4096 ^ j + b / 4096 := by
      rw [pow_succ, ← mul_assoc]; omega
    rw [digitProd_step hV, h1, h2, ih (Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at hb)),
      digitProd_step hV b]
    ring

theorem insDigit_prod (f p : ℕ) {v : ℕ} (hv : v < 4096) :
    digitProd V (insDigit f v p) = V v * digitProd V p := by
  induction f generalizing p with
  | zero => exact digitProd_cons hV p hv
  | succ f ih =>
    change digitProd V (cond (Nat.ble (p % 4096) v) (p * 4096 + v)
      (insDigit f v (p / 4096) * 4096 + p % 4096)) = _
    cases Nat.ble (p % 4096) v with
    | true => exact digitProd_cons hV p hv
    | false =>
      rw [Bool.cond_false, digitProd_cons hV _ (Nat.mod_lt _ (by norm_num)), ih,
        digitProd_step hV p]
      ring

theorem insDigits_prod (f v p : ℕ) (K : ℕ → Bool) (h : insDigits f v p K = true) :
    ∃ p', K p' = true ∧ digitProd V p' = digitProd V v * digitProd V p := by
  induction f generalizing v p with
  | zero =>
    change cond (Nat.beq v 0) (K p) false = true at h
    cases h1 : Nat.beq v 0 with
    | true =>
      rw [h1] at h
      obtain rfl := Nat.eq_of_beq_eq_true h1
      exact ⟨p, h, by simp⟩
    | false => rw [h1] at h; exact absurd h (by simp)
  | succ f ih =>
    change cond (Nat.beq v 0) (K p) (insDigits f (v / 4096) (insDigit 5 (v % 4096) p) K)
      = true at h
    cases h1 : Nat.beq v 0 with
    | true =>
      rw [h1] at h
      obtain rfl := Nat.eq_of_beq_eq_true h1
      exact ⟨p, h, by simp⟩
    | false =>
      rw [h1] at h
      obtain ⟨p', h2, e⟩ := ih _ _ h
      refine ⟨p', h2, ?_⟩
      rw [e, insDigit_prod hV _ _ (Nat.mod_lt _ (by norm_num)), digitProd_step hV v]
      ring

end Digits

section Check

variable {V : ℕ → WordSeries} {A : ℕ → ℝ} {W : Table}

/-- The word of the current variable in a packed key, as raw letters. -/
def keyWord (y : ℕ) : List ℕ := Nat.digits 64 y

/-- Series of a packed key. -/
noncomputable def keySeries (V : ℕ → WordSeries) (key : ℕ) : WordSeries :=
  word (keyWord (key % 16777216)) * digitProd V (key / 16777216)

theorem keySeries_mk (V : ℕ → WordSeries) {y : ℕ} (hy : y < 16777216) (p : ℕ) :
    keySeries V (y + 16777216 * p) = word (keyWord y) * digitProd V p := by
  rw [keySeries, show (y + 16777216 * p) % 16777216 = y by omega,
    show (y + 16777216 * p) / 16777216 = p by omega]

/-- The table is correct for the series `V` of the moving words and the values `A` of the atoms:
derivatives and constant terms. -/
structure Table.Ok (W : Table) (V : ℕ → WordSeries) (A : ℕ → ℝ) : Prop where
  /-- Index `0` is the empty word. -/
  zero : V 0 = 1
  /-- Atom `0` is the empty word. -/
  atom : A 0 = 1
  /-- Every row is correct. -/
  row : ∀ id, W.get id fun _ d m =>
    (∀ k, der k (V id) = d.eval V k) ∧ d.small ∧ V id [] = m.eval (digitProd A)

theorem Table.get_eq {R : Type} (W : Table) (id : ℕ) (K : ℕ → Diff → Sum → R) :
    W.get id K = K (W.get id fun w _ _ => w) (W.get id fun _ d _ => d)
      (W.get id fun _ _ m => m) := by
  induction W generalizing id with
  | leaf => rfl
  | node w d m l r il ir =>
    change cond (Nat.beq id 1) (K w d m) (cond (Nat.beq (id % 2) 0) (l.get (id / 2) K)
      (r.get (id / 2) K)) = K (cond (Nat.beq id 1) w (cond (Nat.beq (id % 2) 0) _ _))
        (cond (Nat.beq id 1) d (cond (Nat.beq (id % 2) 0) _ _))
        (cond (Nat.beq id 1) m (cond (Nat.beq (id % 2) 0) _ _))
    cases Nat.beq id 1 <;> cases Nat.beq (id % 2) 0
    · exact ir _
    · exact il _
    · rfl
    · rfl

/-- The derivatives along `j` are computed. -/
def Sel (sel j : ℕ) : Prop := sel = 0 ∨ sel = j

theorem sel_true {sel k : ℕ} (h : cond (Nat.beq sel 0) true (Nat.beq sel k) = true) :
    Sel sel k := by
  cases h1 : Nat.beq sel 0 with
  | true => exact .inl (Nat.eq_of_beq_eq_true h1)
  | false => rw [h1] at h; exact .inr (Nat.eq_of_beq_eq_true h)

theorem sel_false {sel k j : ℕ} (h : cond (Nat.beq sel 0) true (Nat.beq sel k) = false)
    (hj : Sel sel j) : j ≠ k := by
  rintro rfl
  rcases hj with rfl | rfl <;> simp at h

variable (hW : W.Ok V A)

theorem Diff.add_eval (hV : V 0 = 1) (sel : ℕ) {y : ℕ} (hy : y < 16777216) (rest a b : ℕ)
    (d : Diff) (hd : d.small) (f : Forest) (K : Forest → Bool)
    (h : d.add sel y rest a b f K = true) : ∃ f', K f' = true ∧ ∀ j, Sel sel j →
      (f'.get j).eval (keySeries V) = (f.get j).eval (keySeries V) +
        ((a : WordSeries) - b) * (word (keyWord y) * (d.eval V j * digitProd V rest)) := by
  induction d generalizing f with
  | nil => exact ⟨f, h, fun j _ => by simp [Diff.eval]⟩
  | cons k id p n d ih =>
    change cond (cond (Nat.beq sel 0) true (Nat.beq sel k))
      (f.ins k (y + 16777216 * cond (Nat.beq id 0) rest (insDigit 5 id rest)) (a * p + b * n)
        (a * n + b * p) fun f => d.add sel y rest a b f K) (d.add sel y rest a b f K) = true at h
    cases h1 : cond (Nat.beq sel 0) true (Nat.beq sel k) with
    | false =>
      rw [h1] at h
      obtain ⟨f', h2, e⟩ := ih hd.2 f h
      refine ⟨f', h2, fun j hj => ?_⟩
      rw [e j hj, Diff.eval, ite_eq_right (sel_false h1 hj), zero_add]
    | true =>
      rw [h1] at h
      obtain ⟨f1, h2, e1⟩ := f.ins_eval (keySeries V) _ _ _ _ _ h
      obtain ⟨f', h3, e⟩ := ih hd.2 f1 h2
      refine ⟨f', h3, fun j hj => ?_⟩
      have hp : digitProd V (cond (Nat.beq id 0) rest (insDigit 5 id rest)) =
          V id * digitProd V rest := by
        cases h4 : Nat.beq id 0 with
        | true => rw [Nat.eq_of_beq_eq_true h4, hV, one_mul, Bool.cond_true]
        | false => rw [Bool.cond_false]; exact insDigit_prod hV _ _ hd.1
      rw [e j hj, e1, keySeries_mk V hy, hp, Diff.eval]
      split_ifs <;> push_cast <;> ring

include hW

theorem addFactors_eval (sel : ℕ) {y : ℕ} (hy : y < 16777216) (p a b fuel i : ℕ) (f : Forest)
    (K : Forest → Bool) (h : addFactors W sel y p a b fuel (4096 ^ i) f K = true) :
    ∃ f', K f' = true ∧ ∀ j, Sel sel j →
      (f'.get j).eval (keySeries V) = (f.get j).eval (keySeries V) +
        ((a : WordSeries) - b) * (word (keyWord y) *
          (der j (digitProd V (p / 4096 ^ i)) * digitProd V (p % 4096 ^ i))) := by
  have done {f : Forest} (h1 : Nat.beq (p / 4096 ^ i) 0 = true) (j : ℕ) :
      (f.get j).eval (keySeries V) = (f.get j).eval (keySeries V) +
        ((a : WordSeries) - b) * (word (keyWord y) *
          (der j (digitProd V (p / 4096 ^ i)) * digitProd V (p % 4096 ^ i))) := by
    rw [Nat.eq_of_beq_eq_true h1, digitProd_zero, der_one]; ring
  induction fuel generalizing i f with
  | zero =>
    change cond (Nat.beq (p / 4096 ^ i) 0) (K f) false = true at h
    cases h1 : Nat.beq (p / 4096 ^ i) 0 with
    | true => rw [h1] at h; exact ⟨f, h, fun j _ => done h1 j⟩
    | false => rw [h1] at h; exact absurd h (by simp)
  | succ fuel ih =>
    change cond (Nat.beq (p / 4096 ^ i) 0) (K f) (W.get (p / 4096 ^ i % 4096) fun _ d _ =>
      d.add sel y (p / 4096 ^ i / 4096 * 4096 ^ i + p % 4096 ^ i) a b f fun f =>
        addFactors W sel y p a b fuel (4096 ^ i * 4096) f K) = true at h
    cases h1 : Nat.beq (p / 4096 ^ i) 0 with
    | true => rw [h1] at h; exact ⟨f, h, fun j _ => done h1 j⟩
    | false =>
      have hr := hW.row (p / 4096 ^ i % 4096)
      rw [h1, Bool.cond_false, Table.get_eq] at h
      rw [Table.get_eq] at hr
      obtain ⟨f1, h2, e1⟩ := Diff.add_eval hW.zero sel hy _ a b _ hr.2.1 f _ h
      rw [← pow_succ] at h2
      have hq : 0 < 4096 ^ i := by positivity
      have hdiv : p / 4096 ^ (i + 1) = p / 4096 ^ i / 4096 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      have hmod : p % 4096 ^ (i + 1) = p / 4096 ^ i % 4096 * 4096 ^ i + p % 4096 ^ i := by
        rw [pow_succ, Nat.mod_mul]; ring
      obtain ⟨f', h3, e⟩ := ih (i + 1) f1 h2 fun {f} h4 j => by
        rw [Nat.eq_of_beq_eq_true h4, digitProd_zero, der_one]; ring
      refine ⟨f', h3, fun j hj => ?_⟩
      rw [e j hj, e1 j hj, ← hr.1 j, hdiv, hmod, digitProd_split hW.zero _ _ (Nat.mod_lt _ hq),
        digitProd_split hW.zero _ _ (Nat.mod_lt _ hq), digitProd_step hW.zero (p / 4096 ^ i),
        der_mul, digitProd_step hW.zero (p / 4096 ^ i % 4096),
        Nat.mod_mod, Nat.div_eq_of_lt (Nat.mod_lt _ (by norm_num)), digitProd_zero]
      ring

theorem addLimit_eval (fuel p c a b : ℕ) (t : Tree) (K : Tree → Bool)
    (h : addLimit W fuel p c a b t K = true) : ∃ t', K t' = true ∧
      t'.eval (digitProd A) = t.eval (digitProd A) +
        ((a : ℝ) - b) * (digitProd A c * digitProd V p []) := by
  induction fuel generalizing p c a b t K with
  | zero =>
    change cond (Nat.beq p 0) (t.ins c a b K) false = true at h
    cases h1 : Nat.beq p 0 with
    | true =>
      rw [h1] at h
      obtain ⟨t', h2, e⟩ := t.ins_eval (digitProd A) _ _ _ _ h
      exact ⟨t', h2, by rw [e, Nat.eq_of_beq_eq_true h1]; simp⟩
    | false => rw [h1] at h; exact absurd h (by simp)
  | succ fuel ih =>
    change cond (Nat.beq p 0) (t.ins c a b K) (W.get (p % 4096) fun _ _ m =>
      Sum.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t K => K t)
          (fun v u d _ ih' t K => insDigits 5 v c fun c =>
            addLimit W fuel (p / 4096) c (a * u + b * d)
              ((a * d + b * u)) t fun t => ih' t K) m t K) = true at h
    cases h1 : Nat.beq p 0 with
    | true =>
      rw [h1] at h
      obtain ⟨t', h2, e⟩ := t.ins_eval (digitProd A) _ _ _ _ h
      exact ⟨t', h2, by rw [e, Nat.eq_of_beq_eq_true h1]; simp⟩
    | false =>
      have hr := hW.row (p % 4096)
      rw [h1, Bool.cond_false, Table.get_eq] at h
      rw [Table.get_eq] at hr
      rw [digitProd_step hW.zero p, mul_nil, hr.2.2]
      generalize (W.get (p % 4096) fun _ _ m => m) = m at h
      clear hr h1
      induction m generalizing t with
      | nil => exact ⟨t, h, by simp [Sum.eval]⟩
      | cons v u d m ihm =>
        obtain ⟨c', h2, e2⟩ := insDigits_prod hW.atom _ _ _ _ h
        obtain ⟨t1, h3, e3⟩ := ih _ _ _ _ _ _ h2
        obtain ⟨t', h4, e4⟩ := ihm _ h3
        refine ⟨t', h4, ?_⟩
        rw [e4, e3, e2, Sum.eval]; push_cast; ring

omit hW in
theorem buildStep_eq (N M : ℕ) (sel key a b : ℕ)
    (ih : Forest → Tree → (Forest → Tree → Bool) → Bool) (f : Forest) (t : Tree)
    (K : Forest → Tree → Bool) : buildStep N M W sel key a b ih f t K =
      addFactors W sel (key % N) (key / N) a b 5 1 f fun f =>
        cond (Nat.beq (key % N) 0)
          (cond (Nat.beq sel 0) (addLimit W 5 (key / N) 0 a b t fun t => ih f t K) (ih f t K))
          (cond (cond (Nat.beq sel 0) true (Nat.beq sel (key % N % M)))
            (f.ins (key % N % M) (key % N / M + N * (key / N)) a b fun f => ih f t K)
            (ih f t K)) := by
  simp only [buildStep, mwpForce_eq, natMod_eq, natDiv_eq, natAdd_eq, natMul_eq]

omit hW in
theorem Sum.build_cons (sel key a b : ℕ) (E : Sum) (f : Forest) (t : Tree)
    (K : Forest → Tree → Bool) : (Sum.cons key a b E).build W sel f t K =
      buildStep 16777216 64 W sel key a b (E.build W sel) f t K := rfl

theorem Sum.build_eval (sel : ℕ) (E : Sum) (f : Forest) (t : Tree) (K : Forest → Tree → Bool)
    (h : E.build W sel f t K = true) : ∃ f' t', K f' t' = true ∧ (∀ j, Sel sel j →
      (f'.get j).eval (keySeries V) =
        (f.get j).eval (keySeries V) + der j (E.eval (keySeries V))) ∧
      (sel = 0 → t'.eval (digitProd A) = t.eval (digitProd A) + E.eval (keySeries V) []) := by
  induction E generalizing f t with
  | nil => exact ⟨f, t, h, fun j _ => by simp [Sum.eval], fun _ => by simp [Sum.eval]⟩
  | cons key a b E ih =>
    set y := key % 16777216 with hy0
    set p := key / 16777216 with hp0
    have hy : y < 16777216 := Nat.mod_lt _ (by norm_num)
    have hkey : keySeries V key = word (keyWord y) * digitProd V p := rfl
    have hint (n : ℕ) (j : ℕ) : der j (n : WordSeries) = 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, der_add, ih, der_one, add_zero]
    have hint0 (n : ℕ) : (n : WordSeries) [] = n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, WordSeries.add_apply, ih, one_nil, Nat.cast_succ]
    have hsub (j : ℕ) (x : WordSeries) :
        der j (((a : WordSeries) - b) * x) = ((a : WordSeries) - b) * der j x := by
      rw [sub_eq_add_neg, der_mul, der_add, der_neg, hint, hint]; ring
    have hsub0 (x : WordSeries) : (((a : WordSeries) - b) * x) [] = ((a : ℝ) - b) * x [] := by
      rw [sub_eq_add_neg, mul_nil, WordSeries.add_apply, neg_apply, hint0, hint0]; ring
    rw [Sum.build_cons, buildStep_eq, ← hy0, ← hp0] at h
    obtain ⟨f1, h1, e1⟩ := addFactors_eval hW sel hy p a b 5 0 f _ h
    simp only [pow_zero, Nat.div_one, Nat.mod_one, digitProd_zero, mul_one] at e1
    cases h2 : Nat.beq y 0 with
    | true =>
      have hw : word (keyWord y) = 1 := by
        rw [Nat.eq_of_beq_eq_true h2]; simp [keyWord, word_nil]
      rw [h2, Bool.cond_true] at h1
      cases h3 : Nat.beq sel 0 with
      | true =>
        rw [h3, Bool.cond_true] at h1
        obtain ⟨t1, h4, e4⟩ := addLimit_eval hW _ _ _ _ _ _ _ h1
        obtain ⟨f', t', h5, e5, e6⟩ := ih _ _ h4
        refine ⟨f', t', h5, fun j hj => ?_, fun hs => ?_⟩
        · rw [e5 j hj, e1 j hj, Sum.eval, der_add, hsub, hkey, hw, one_mul, one_mul]; ring
        · rw [e6 hs, e4, Sum.eval, WordSeries.add_apply, hsub0, hkey, hw, one_mul,
            digitProd_zero]
          ring
      | false =>
        rw [h3] at h1
        obtain ⟨f', t', h5, e5, e6⟩ := ih _ _ h1
        refine ⟨f', t', h5, fun j hj => ?_, fun hs => ?_⟩
        · rw [e5 j hj, e1 j hj, Sum.eval, der_add, hsub, hkey, hw, one_mul, one_mul]; ring
        · rw [hs] at h3; exact absurd h3 (by simp)
    | false =>
      have hy1 : 0 < y := Nat.pos_of_ne_zero fun e => by simp [e] at h2
      have hd : keyWord y = y % 64 :: keyWord (y / 64) := Nat.digits_def' (by norm_num) hy1
      have hdw (j : ℕ) : der j (word (keyWord y)) =
          if j = y % 64 then word (keyWord (y / 64)) else 0 := by rw [hd, der_word_cons]
      have hw0 : (((a : WordSeries) - b) * keySeries V key) [] = 0 := by
        rw [hsub0, hkey, mul_nil, hd, word_cons_nil]; ring
      rw [h2, Bool.cond_false] at h1
      cases h3 : cond (Nat.beq sel 0) true (Nat.beq sel (y % 64)) with
      | true =>
        rw [h3] at h1
        obtain ⟨f2, h4, e4⟩ := f1.ins_eval (keySeries V) _ _ _ _ _ h1
        obtain ⟨f', t', h5, e5, e6⟩ := ih _ _ h4
        refine ⟨f', t', h5, fun j hj => ?_, fun hs => ?_⟩
        · rw [e5 j hj, e4, e1 j hj, Sum.eval, der_add, hsub, hkey, der_mul,
            keySeries_mk V (by omega), hdw]
          split_ifs <;> ring
        · rw [e6 hs, Sum.eval, WordSeries.add_apply, hw0, zero_add]
      | false =>
        rw [h3] at h1
        obtain ⟨f', t', h5, e5, e6⟩ := ih _ _ h1
        refine ⟨f', t', h5, fun j hj => ?_, fun hs => ?_⟩
        · rw [e5 j hj, e1 j hj, Sum.eval, der_add, hsub, hkey, der_mul, hdw,
            ite_eq_right (sel_false h3 hj)]
          ring
        · rw [e6 hs, Sum.eval, WordSeries.add_apply, hw0, zero_add]

/-- Value of a target: the words with their constants. -/
noncomputable def Target.eval (A : ℕ → ℝ) : Target → WordSeries
  | .nil => 0
  | .node k m s n => pre k (const (m.eval (digitProd A)) + Target.eval A s) + Target.eval A n

/-- `x` has the derivatives given by the rows of the target, whose first letters increase from
`lo`. -/
def Target.Holds (A : ℕ → ℝ) (x : ℕ → WordSeries) : ℕ → Target → Prop
  | _, .nil => True
  | lo, .node k m s n => lo ≤ k ∧ x k = const (m.eval (digitProd A)) + s.eval A ∧
      Target.Holds A x (k + 1) n

omit hW in
theorem Target.has_node (j k : ℕ) (m : Sum) (s n : Target) :
    (Target.node k m s n).has j = cond (Nat.beq j k) true (n.has j) := rfl

omit hW in
theorem Target.eval_nil_apply (F : Target) : F.eval A [] = 0 := by
  induction F with
  | nil => rfl
  | node k m s n _ ih => rw [Target.eval, WordSeries.add_apply, pre_nil, ih, add_zero]

omit hW in
theorem Target.der_eval_of_not (j : ℕ) (F : Target) (h : F.has j = false) :
    der j (F.eval A) = 0 := by
  induction F with
  | nil => rfl
  | node k m s n _ ih =>
    rw [Target.has_node] at h
    cases h1 : Nat.beq j k with
    | true => rw [h1] at h; exact absurd h (by simp)
    | false =>
      rw [h1] at h
      rw [Target.eval, der_add, der_pre, ite_eq_right (Nat.ne_of_beq_eq_false h1), ih h, zero_add]

omit hW in
theorem Target.Holds.der_eval {x : ℕ → WordSeries} {lo : ℕ} {F : Target} (h : F.Holds A x lo) :
    ∀ j, F.has j = true → lo ≤ j ∧ der j (F.eval A) = x j := by
  induction F generalizing lo with
  | nil => intro j hj; exact absurd hj (by simp [Target.has])
  | node k m s n _ ih =>
    intro j hj
    rw [Target.has_node] at hj
    rw [Target.eval, der_add, der_pre]
    cases h1 : Nat.beq j k with
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true h1
      have h2 : n.has j = false := by
        cases h3 : n.has j with
        | false => rfl
        | true => exact absurd (ih h.2.2 j h3).1 (by omega)
      rw [ite_eq_left rfl, der_eval_of_not j n h2, add_zero]
      exact ⟨h.1, h.2.1.symm⟩
    | false =>
      rw [h1] at hj
      obtain ⟨h3, h4⟩ := ih h.2.2 j hj
      rw [ite_eq_right (Nat.ne_of_beq_eq_false h1), h4, zero_add]
      exact ⟨by have := h.1; omega, rfl⟩

omit hW in
/-- Assembly: constant term, rows, and nothing else. -/
theorem Target.eq_of_holds {x : WordSeries} {m : Sum} {F : Target}
    (h0 : x [] = m.eval (digitProd A)) (h1 : ∀ j, F.has j = false → der j x = 0)
    (h2 : F.Holds A (der · x) 0) : x = const (m.eval (digitProd A)) + F.eval A := by
  refine ext_der ?_ fun j => ?_
  · rw [h0, WordSeries.add_apply, const_nil, F.eval_nil_apply, add_zero]
  · rw [der_add, der_const, zero_add]
    cases h3 : F.has j with
    | false => rw [h1 j h3, F.der_eval_of_not j h3]
    | true => exact (h2.der_eval j h3).2.symm

omit hW in
theorem Forest.covered_eval {φ : ℕ → WordSeries} {F : Target} {f : Forest}
    (h : f.covered F = true) (j : ℕ) (hj : F.has j = false) : (f.get j).eval φ = 0 := by
  induction f with
  | nil => rfl
  | node l k t r il ir =>
    change cond (l.covered F) (cond (r.covered F) (cond (F.has k) true (t.toSum .nil).isNil)
      false) false = true at h
    cases h1 : l.covered F with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      cases h2 : r.covered F with
      | false => rw [h1, h2] at h; exact absurd h (by simp)
      | true =>
        rw [h1, h2, Bool.cond_true, Bool.cond_true] at h
        rw [Forest.get_node]
        cases h3 : Nat.beq j k with
        | true =>
          rw [← Nat.eq_of_beq_eq_true h3, hj] at h
          exact Tree.eval_of_isNil φ h
        | false =>
          cases Nat.ble j k with
          | true => exact il h1
          | false => exact ir h2

/-- One step of the check. -/
theorem checkTop_eval {E m : Sum} {F : Target} (h : checkTop W E m F = true) :
    (E.eval (keySeries V)) [] = m.eval (digitProd A) ∧
      ∀ j, F.has j = false → der j (E.eval (keySeries V)) = 0 := by
  obtain ⟨f, t, h1, e1, e2⟩ := Sum.build_eval hW 0 E .nil .nil _ h
  cases h2 : t.isSum m with
  | false => rw [h2] at h1; exact absurd h1 (by simp)
  | true =>
    rw [h2, Bool.cond_true] at h1
    refine ⟨?_, fun j hj => ?_⟩
    · rw [← Tree.eval_of_isSum (digitProd A) h2, e2 rfl]; simp [Tree.eval]
    · have := e1 j (.inl rfl)
      rw [Forest.covered_eval h1 j hj] at this
      rw [this]; simp [Forest.get, Tree.eval]

/-- **Soundness of the check.** -/
theorem check_eval (fuel : ℕ) {E m : Sum} {F : Target} (h : check W fuel E m F = true) :
    E.eval (keySeries V) = const (m.eval (digitProd A)) + F.eval A := by
  induction fuel generalizing E m F with
  | zero => exact absurd h (by simp [check])
  | succ fuel ih =>
    obtain ⟨f, t, h1, e1, e2⟩ := Sum.build_eval hW 0 E .nil .nil _ h
    cases h2 : t.isSum m with
    | false => rw [h2] at h1; exact absurd h1 (by simp)
    | true =>
      cases h3 : f.covered F with
      | false => rw [h2, h3] at h1; exact absurd h1 (by simp)
      | true =>
        rw [h2, h3, Bool.cond_true, Bool.cond_true] at h1
        have e3 (j : ℕ) : der j (E.eval (keySeries V)) = (f.get j).eval (keySeries V) := by
          rw [e1 j (.inl rfl)]; simp [Forest.get, Tree.eval]
        refine Target.eq_of_holds ?_ (fun j hj => ?_) ?_
        · rw [← Tree.eval_of_isSum (digitProd A) h2, e2 rfl]; simp [Tree.eval]
        · rw [e3, Forest.covered_eval h3 j hj]
        · have key (G : Target) (lo : ℕ) (h : Target.rec (motive := fun _ => ℕ → Bool)
              (fun _ => true) (fun k m s _ _ ih' lo => cond (Nat.ble lo k)
                (cond (check W fuel ((f.get k).toSum .nil) m s) (ih' (Nat.succ k)) false) false)
              G lo = true) : G.Holds A (fun j => der j (E.eval (keySeries V))) lo := by
            induction G generalizing lo with
            | nil => trivial
            | node k m s n _ ihn =>
              change cond (Nat.ble lo k) (cond (check W fuel ((f.get k).toSum .nil) m s) _ false)
                false = true at h
              cases h4 : Nat.ble lo k with
              | false => rw [h4] at h; exact absurd h (by simp)
              | true =>
                cases h5 : check W fuel ((f.get k).toSum .nil) m s with
                | false => rw [h4, h5] at h; exact absurd h (by simp)
                | true =>
                  rw [h4, h5, Bool.cond_true, Bool.cond_true] at h
                  refine ⟨Nat.le_of_ble_eq_true h4, ?_, ihn _ h⟩
                  change der k (E.eval (keySeries V)) = _
                  rw [e3, ← ih h5, Tree.toSum_eval, Sum.eval, add_zero]
          exact key F 0 h1

/-- Derivatives along a list of kernels. -/
theorem along_eval (l : List ℕ) {E : Sum} {K : Sum → Bool} (h : along W l E K = true) :
    ∃ E', K E' = true ∧
      E'.eval (keySeries V) = l.foldl (fun x k => der k x) (E.eval (keySeries V)) := by
  induction l generalizing E with
  | nil => exact ⟨E, h, rfl⟩
  | cons k l ih =>
    obtain ⟨f, t, h1, e1, -⟩ := Sum.build_eval hW k E .nil .nil _ h
    obtain ⟨E', h2, e2⟩ := ih h1
    refine ⟨E', h2, ?_⟩
    rw [e2, Tree.toSum_eval, e1 k (.inr rfl)]
    simp [Forest.get, Tree.eval, Sum.eval]

end Check

end QED.Polylog.MwordPacked

end
