/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordPack
public import QED.FourLoop.SetOneD.Num.WordPoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomials with numbers for the monomials: values

`V w p` is the value of a polynomial for arbitrary values `w` of the monomials. The functions of
`WordPack` pass a tree or a list to the next step, whose value is computed here for every `w`.
`cod_dig`: the powers of the variables can be read off from the number of a monomial.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR.Fast (ns is ns_eq is_eq)

namespace QED.FourLoop.QuenchedLoop

open Sparse (Tree)

namespace Cod

noncomputable section

/-! ### Numbers of monomials -/

theorem cod_append (a b : List ℕ) : cod (a ++ b) = cod a + cod b := by
  induction a with
  | nil => simp [cod]
  | cons i a ih =>
    change pw i + cod (a ++ b) = pw i + cod a + cod b
    rw [ih, add_assoc]

/-- The parts of the number of a monomial. -/
theorem cod_split (i : ℕ) : ∀ l : List ℕ, ∃ lo up r, cod l =
    18446744073709551616 * (lo + l.count i * 65536 ^ i + 65536 ^ (i + 1) * up) + r ∧
      lo * 65536 ≤ l.length * 65536 ^ i ∧ r ≤ l.length * 140737488355328
  | [] => ⟨0, 0, 0, by simp [cod], by simp, by simp⟩
  | j :: l => by
    obtain ⟨lo, up, r, h, h1, h2⟩ := cod_split i l
    have e : cod (j :: l) = 18446744073709551616 * 65536 ^ j +
        100003 ^ (j + 1) % 140737488355328 + cod l := rfl
    have hr : 100003 ^ (j + 1) % 140737488355328 < 140737488355328 := Nat.mod_lt _ (by norm_num)
    have h3 : r + 100003 ^ (j + 1) % 140737488355328 ≤ (j :: l).length * 140737488355328 := by
      rw [List.length_cons, add_mul]
      omega
    rcases lt_trichotomy j i with hj | hj | hj
    · refine ⟨lo + 65536 ^ j, up, r + 100003 ^ (j + 1) % 140737488355328, ?_, ?_, h3⟩
      · rw [e, h, List.count_cons_of_ne hj.ne]
        ring
      · have h4 : 65536 ^ (j + 1) ≤ 65536 ^ i := Nat.pow_le_pow_right (by norm_num) hj
        rw [List.length_cons, add_mul, add_mul, ← pow_succ, one_mul]
        exact add_le_add h1 h4
    · subst hj
      refine ⟨lo, up, r + 100003 ^ (j + 1) % 140737488355328, ?_,
        h1.trans (Nat.mul_le_mul_right _ (by simp)), h3⟩
      rw [e, h, List.count_cons_self]
      ring
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hj
      refine ⟨lo, up + 65536 ^ c, r + 100003 ^ (i + c + 1 + 1) % 140737488355328, ?_,
        h1.trans (Nat.mul_le_mul_right _ (by simp)), h3⟩
      rw [e, h, List.count_cons_of_ne hj.ne']
      ring

/-- **The power of a variable** from the number of the monomial. -/
theorem cod_dig {l : List ℕ} (h : l.length < 65536) (i : ℕ) : dig (cod l) i = l.count i := by
  obtain ⟨lo, up, r, e, h1, h2⟩ := cod_split i l
  have p : 0 < 65536 ^ i := by positivity
  have h3 : lo < 65536 ^ i := by nlinarith
  have h4 : r < 18446744073709551616 := by omega
  have h5 : l.count i < 65536 := List.count_le_length.trans_lt h
  change cod l / (18446744073709551616 * 65536 ^ i) % 65536 = _
  rw [← Nat.div_div_eq_div_mul, e, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt h4, add_zero]
  have h6 : lo + l.count i * 65536 ^ i + 65536 ^ (i + 1) * up =
      lo + 65536 ^ i * (l.count i + 65536 * up) := by ring
  rw [h6, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt h3, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h5]

theorem cod_inj {l l' : List ℕ} (h : l.length < 65536) (h' : l'.length < 65536)
    (e : cod l = cod l') : l.Perm l' :=
  List.perm_iff_count.mpr fun a => by rw [← cod_dig h, ← cod_dig h', e]

theorem pw_le {l : List ℕ} {i : ℕ} (h : i ∈ l) : pw i ≤ cod l := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    change _ ≤ pw j + cod l
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem cod_erase {l : List ℕ} {i : ℕ} (h : i ∈ l) : cod l - pw i = cod (l.erase i) := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    by_cases hj : j = i
    · subst hj
      rw [List.erase_cons_head]
      exact Nat.add_sub_cancel_left _ _
    · have h1 : i ∈ l := (List.mem_cons.1 h).resolve_left (Ne.symm hj)
      rw [List.erase_cons_tail (by simpa using hj)]
      change pw j + cod l - pw i = pw j + cod (l.erase i)
      rw [← ih h1, Nat.add_sub_assoc (pw_le h1)]

/-! ### Values -/

/-- The value of a polynomial, if the monomial `k` has the value `w k`. -/
def V (w : ℕ → ℝ) (p : Cod) : ℝ := (p.map fun m => (m.1 : ℝ) * w m.2).sum

@[simp] theorem V_nil (w : ℕ → ℝ) : V w [] = 0 := rfl

@[simp] theorem V_cons (w : ℕ → ℝ) (m : ℤ × ℕ) (p : Cod) :
    V w (m :: p) = m.1 * w m.2 + V w p := by simp [V]

@[simp] theorem V_append (w : ℕ → ℝ) (p q : Cod) : V w (p ++ q) = V w p + V w q := by simp [V]

theorem V_congr {w w' : ℕ → ℝ} {p : Cod} (h : ∀ m ∈ p, w m.2 = w' m.2) : V w p = V w' p := by
  unfold V
  congr 1
  exact List.map_congr_left fun m hm => by rw [h m hm]

theorem V_add (w w' : ℕ → ℝ) (p : Cod) : V (fun k => w k + w' k) p = V w p + V w' p := by
  induction p with
  | nil => simp
  | cons m p ih => simp only [V_cons, ih]; ring

theorem V_mul (c : ℝ) (w : ℕ → ℝ) (p : Cod) : V (fun k => c * w k) p = c * V w p := by
  induction p with
  | nil => simp
  | cons m p ih => simp only [V_cons, ih]; ring

/-- The function `F` passes a tree, whose value is that of `t` plus `v`. -/
def Adds (F : (Tree → Bool) → Bool) (t : Tree) (v : (ℕ → ℝ) → ℝ) : Prop :=
  ∃ t', (∀ f, F f = f t') ∧ ∀ w, t'.val w = t.val w + v w

/-- The function `F` passes a polynomial with the value `v`. -/
def Gives (F : (Cod → Bool) → Bool) (v : (ℕ → ℝ) → ℝ) : Prop :=
  ∃ p, (∀ f, F f = f p) ∧ ∀ w, V w p = v w

theorem Adds.congr {F : (Tree → Bool) → Bool} {t : Tree} {v v' : (ℕ → ℝ) → ℝ} (h : Adds F t v)
    (e : ∀ w, v w = v' w) : Adds F t v' := by
  obtain ⟨t', h1, h2⟩ := h
  exact ⟨t', h1, fun w => by rw [h2, e]⟩

theorem Gives.congr {F : (Cod → Bool) → Bool} {v v' : (ℕ → ℝ) → ℝ} (h : Gives F v)
    (e : ∀ w, v w = v' w) : Gives F v' := by
  obtain ⟨t', h1, h2⟩ := h
  exact ⟨t', h1, fun w => by rw [h2, e]⟩

theorem Adds.refl (t : Tree) : Adds (fun f => f t) t fun _ => 0 :=
  ⟨t, fun _ => rfl, fun _ => by simp⟩

/-- One step after the other. -/
theorem Adds.comp {F : (Tree → Bool) → Bool} {G : Tree → (Tree → Bool) → Bool} {t : Tree}
    {v v' : (ℕ → ℝ) → ℝ} (h : Adds F t v) (h' : ∀ t, Adds (G t) t v') :
    Adds (fun f => F fun t => G t f) t fun w => v w + v' w := by
  obtain ⟨t', h1, h2⟩ := h
  obtain ⟨t'', h3, h4⟩ := h' t'
  exact ⟨t'', fun f => (h1 _).trans (h3 f), fun w => by rw [h4, h2]; ring⟩

/-- A step with a polynomial that is passed. -/
theorem Gives.adds {F : (Cod → Bool) → Bool} {G : Cod → (Tree → Bool) → Bool} {t : Tree}
    {v v' : (ℕ → ℝ) → ℝ} (h : Gives F v) (h' : ∀ p, (∀ w, V w p = v w) → Adds (G p) t v') :
    Adds (fun f => F fun p => G p f) t v' := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨t'', h3, h4⟩ := h' p h2
  exact ⟨t'', fun f => (h1 _).trans (h3 f), h4⟩

theorem Gives.comp {F : (Cod → Bool) → Bool} {G : Cod → (Cod → Bool) → Bool}
    {v v' : (ℕ → ℝ) → ℝ} (h : Gives F v) (h' : ∀ p, (∀ w, V w p = v w) → Gives (G p) v') :
    Gives (fun f => F fun p => G p f) v' := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨t'', h3, h4⟩ := h' p h2
  exact ⟨t'', fun f => (h1 _).trans (h3 f), h4⟩

/-! ### The trees -/

theorem beq'_iff (a b : ℤ) : Int.beq' a b = true ↔ a = b := by
  rw [Int.beq'_eq]

theorem addS_eq (h k : ℕ) (c : ℤ) : ∀ t : Tree, Adds (addS h k c t) t fun w => c * w k
  | .leaf => ⟨.node k c .leaf .leaf, fun _ => rfl, fun w => by simp [Tree.val]⟩
  | .node k' c' l r => by
    have e (f : Tree → Bool) : addS h k c (.node k' c' l r) f =
      bif Nat.beq k k' then is (Int.add c' c) fun s => f (.node k' s l r)
      else bif Nat.ble h (mix k') then addS h k c l fun l' => f (.node k' c' l' r)
      else addS h k c r fun r' => f (.node k' c' l r') := rfl
    by_cases h1 : k = k'
    · subst h1
      refine ⟨.node k (c' + c) l r, fun f => ?_, fun w => ?_⟩
      · rw [e, show Nat.beq k k = true from Nat.beq_refl k, Bool.cond_true, is_eq]
        rfl
      · simp only [Tree.val, Int.cast_add]
        ring
    · have h2 : Nat.beq k k' = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]
        exact h1
      cases h3 : Nat.ble h (mix k')
      · obtain ⟨r', a1, a2⟩ := addS_eq h k c r
        refine ⟨.node k' c' l r', fun f => ?_, fun w => ?_⟩
        · rw [e, h2, h3, Bool.cond_false, Bool.cond_false, a1]
        simp only [Tree.val, a2]
        ring
      · obtain ⟨l', a1, a2⟩ := addS_eq h k c l
        refine ⟨.node k' c' l' r, fun f => ?_, fun w => ?_⟩
        · rw [e, h2, h3, Bool.cond_false, Bool.cond_true, a1]
        simp only [Tree.val, a2]
        ring

theorem addQ_eq (c : ℤ) (b : ℕ) : ∀ (q : Cod) (t : Tree),
    Adds (addQ c b q t) t fun w => c * V (fun k => w (b + k)) q
  | [], t => (Adds.refl t).congr fun w => by simp
  | m :: q, t => by
    have e : addQ c b (m :: q) t = fun f => addS (mix (b + m.2)) (b + m.2) (c * m.1) t fun t =>
        addQ c b q t f := by
      funext f
      change ns (b + m.2) (fun k => ns (mix k) fun h => is (c * m.1) fun c' =>
        addS h k c' t fun t' => addQ c b q t' f) = _
      rw [ns_eq, ns_eq, is_eq]
    rw [e]
    refine ((addS_eq _ _ _ t).comp fun t => addQ_eq c b q t).congr fun w => ?_
    rw [V_cons]
    push_cast
    ring

/-- The value of a linear operation: the monomial `k` has the image with the value `φ k w`. -/
def IsOp (g : Op) (φ : ℕ → (ℕ → ℝ) → ℝ) : Prop :=
  ∀ c k t, Adds (g c k t) t fun w => c * φ k w

theorem bindT_eq {g : Op} {φ : ℕ → (ℕ → ℝ) → ℝ} (hg : IsOp g φ) : ∀ (p : Cod) (t : Tree),
    Adds (bindT g p t) t fun w => V (fun k => φ k w) p
  | [], t => (Adds.refl t).congr fun w => by simp
  | m :: p, t => by
    have e : bindT g (m :: p) t = fun f => g m.1 m.2 t fun t => bindT g p t f := by
      funext f
      change is m.1 (fun c => ns m.2 fun k => g c k t fun t' => bindT g p t' f) = _
      rw [is_eq, ns_eq]
    rw [e]
    exact ((hg _ _ t).comp fun t => bindT_eq hg p t).congr fun w => by rw [V_cons]

theorem flat_eq : ∀ (t : Tree) (q : Cod), Gives (flat t q) fun w => t.val w + V w q
  | .leaf, q => ⟨q, fun _ => rfl, fun w => by simp [Tree.val]⟩
  | .node k c l r, q => by
    obtain ⟨q1, a1, a2⟩ := flat_eq r q
    obtain ⟨q2, b1, b2⟩ := flat_eq l q1
    have e (f : Cod → Bool) : flat (.node k c l r) q f =
        bif Int.beq' c 0 then f q2 else f ((c, k) :: q2) := by
      change flat r q (fun q => flat l q fun q =>
        bif Int.beq' c 0 then f q else f ((c, k) :: q)) = _
      rw [a1, b1]
    cases h : Int.beq' c 0
    · refine ⟨(c, k) :: q2, fun f => by rw [e, h, Bool.cond_false], fun w => ?_⟩
      have := a2 w
      have := b2 w
      rw [V_cons]
      simp only [Tree.val] at *
      linarith
    · have h1 : c = 0 := (beq'_iff c 0).1 h
      refine ⟨q2, fun f => by rw [e, h, Bool.cond_true], fun w => ?_⟩
      have := a2 w
      have := b2 w
      simp only [Tree.val, h1, Int.cast_zero, zero_mul, zero_add] at *
      linarith

theorem Adds.flat {F : (Tree → Bool) → Bool} {v : (ℕ → ℝ) → ℝ} (h : Adds F .leaf v) :
    Gives (fun f => F fun t => Cod.flat t [] f) v := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨q, h3, h4⟩ := flat_eq t []
  refine ⟨q, fun f => (h1 _).trans (h3 f), fun w => (h4 w).trans ?_⟩
  simp [h2, Tree.val]

theorem bindF_eq {g : Op} {φ : ℕ → (ℕ → ℝ) → ℝ} (hg : IsOp g φ) (p : Cod) :
    Gives (bindF g p) fun w => V (fun k => φ k w) p := (bindT_eq hg p .leaf).flat

theorem zeroT_eq : ∀ t : Tree, zeroT t = true → ∀ w, t.val w = 0
  | .leaf, _, _ => rfl
  | .node k c l r, h, w => by
    have e : zeroT (.node k c l r) = bif Int.beq' c 0 then
      (bif zeroT l then zeroT r else false) else false := rfl
    rw [e] at h
    cases h1 : Int.beq' c 0
    · simp [h1] at h
    · cases h2 : zeroT l
      · simp [h1, h2] at h
      · simp only [h1, h2, Bool.cond_true] at h
        rw [Tree.val, (beq'_iff c 0).1 h1, zeroT_eq l h2, zeroT_eq r h]
        simp

theorem Adds.zero {F : (Tree → Bool) → Bool} {v : (ℕ → ℝ) → ℝ} (h : Adds F .leaf v)
    (h0 : F zeroT = true) (w : ℕ → ℝ) : v w = 0 := by
  obtain ⟨t, h1, h2⟩ := h
  rw [h1] at h0
  have := h2 w
  rw [zeroT_eq t h0] at this
  simpa [Tree.val] using this.symm

/-! ### Evaluated operands -/

theorem evC_eq : ∀ (p : Cod) (f : Cod → Bool), evC p f = f p
  | [], _ => rfl
  | m :: p, f => by
    change is m.1 (fun c => ns m.2 fun k => evC p fun q => f ((c, k) :: q)) = _
    rw [is_eq, ns_eq, evC_eq p]

theorem evD_eq : ∀ (l : List (ℕ × ℕ × Cod)) (f : List (ℕ × ℕ × Cod) → Bool), evD l f = f l
  | [], _ => rfl
  | i :: l, f => by rw [evD, ns_eq, ns_eq, evC_eq, evD_eq l]

theorem evT_eq (g : ℕ → ℕ → WickStep) : ∀ (l : List (ℕ × ℕ)) (f : List WickStep → Bool),
    evT g l f = f (l.map fun p => g p.1 p.2)
  | [], _ => rfl
  | p :: l, f => by rw [evT, evC_eq, evD_eq, evT_eq g l]; rfl

theorem look_eq (g : ℕ → ℕ → WickStep) (a b : ℕ) :
    look g (prods.map fun p => g p.1 p.2) a b = g a b := by
  unfold look
  split
  · next h =>
    obtain ⟨h1, h2⟩ := h
    interval_cases a <;> interval_cases b <;> rfl
  · rfl

/-! ### The operations -/

theorem mulS_op (q : Cod) : IsOp (mulS q) fun k w => V (fun j => w (k + j)) q :=
  fun c k t => addQ_eq c k q t

/-- The value of `diffT`. -/
def diffV (δ : List (ℕ × ℕ × Cod)) (k : ℕ) (w : ℕ → ℝ) : ℝ := (δ.map fun i =>
  ((k / i.1 % 65536 : ℕ) : ℝ) * V (fun j => w (k - i.2.1 + j)) i.2.2).sum

theorem diffT_op : ∀ δ : List (ℕ × ℕ × Cod), IsOp (diffT δ) (diffV δ)
  | [], c, k, t => (Adds.refl t).congr fun w => by simp [diffV]
  | i :: δ, c, k, t => by
    have e (f : Tree → Bool) : diffT (i :: δ) c k t f =
        ns (k / i.1 % 65536) fun e => bif Nat.beq e 0 then diffT δ c k t f else
          is (c * Int.ofNat e) fun c' => ns (k - i.2.1) fun k' => addQ c' k' i.2.2 t fun t =>
            diffT δ c k t f := rfl
    cases h : Nat.beq (k / i.1 % 65536) 0
    · have e' : diffT (i :: δ) c k t = fun f => addQ (c * Int.ofNat (k / i.1 % 65536)) (k - i.2.1)
          i.2.2 t fun t => diffT δ c k t f := by
        funext f
        rw [e, ns_eq, h, Bool.cond_false, is_eq, ns_eq]
      rw [e']
      refine ((addQ_eq _ _ _ t).comp fun t => diffT_op δ c k t).congr fun w => ?_
      rw [diffV, diffV, List.map_cons, List.sum_cons, Int.ofNat_eq_natCast, Int.cast_mul,
        Int.cast_natCast]
      ring
    · have e' : diffT (i :: δ) c k t = diffT δ c k t := by
        funext f
        rw [e, ns_eq, h, Bool.cond_true]
      rw [e']
      refine (diffT_op δ c k t).congr fun w => ?_
      have h1 : k / i.1 % 65536 = 0 := Nat.eq_of_beq_eq_true h
      rw [diffV, diffV, List.map_cons, List.sum_cons, h1]
      simp

theorem wickS_op (E : WickStep) : IsOp (wickS E) fun k w =>
    V (fun j => w (k + j)) E.1 + diffV E.2 k w := fun c k t =>
  ((addQ_eq c k E.1 t).comp fun t => diffT_op E.2 c k t).congr fun w => by ring

theorem slopeS_op : IsOp slopeS fun k w =>
    diffV [(hi 9, pw 9, [(1, 0)])] k w - w (k + pw 11) := fun c k t =>
  ((diffT_op _ c k t).comp fun t => addQ_eq c k _ t).congr fun w => by simp; ring

theorem zeroS_op (q : Cod) : IsOp (zeroS q) fun k w =>
    if dig k 9 = 0 then V (fun j => w (k + j)) q else 0 := fun c k t => by
  cases h : Nat.beq (dig k 9) 0
  · have h1 : dig k 9 ≠ 0 := by
      intro h1
      rw [h1] at h
      cases h
    have e : zeroS q c k t = fun f => f t := by
      funext f
      rw [zeroS, h, Bool.cond_false]
    rw [e]
    exact (Adds.refl t).congr fun w => by simp [h1]
  · have h1 : dig k 9 = 0 := Nat.eq_of_beq_eq_true h
    have e : zeroS q c k t = addQ c k q t := by
      funext f
      rw [zeroS, h, Bool.cond_true]
    rw [e]
    exact (addQ_eq c k q t).congr fun w => by simp [h1]

/-- The value of `substS`. -/
def substV : List (ℕ × ℕ × Cod) → ℕ → (ℕ → ℝ) → ℝ
  | [], k, w => w k
  | i :: R, k, w => if k / i.1 % 65536 = 0 then substV R k w else
      V (fun j => substV R (k - i.2.1 + j) w) i.2.2

theorem substS_op : ∀ R : List (ℕ × ℕ × Cod), IsOp (substS R) (substV R)
  | [], c, k, t => (addQ_eq c k [(1, 0)] t : Adds (substS [] c k t) t _).congr fun w => by
      simp [substV]
  | i :: R, c, k, t => by
    have e (f : Tree → Bool) : substS (i :: R) c k t f =
        (bif Nat.beq (k / i.1 % 65536) 0 then substS R c k else
          ns (k - i.2.1) fun k => bindT (fun c' j => is (c * c') fun c =>
            ns (k + j) fun k => substS R c k) i.2.2) t f := rfl
    cases h : Nat.beq (k / i.1 % 65536) 0
    · have h1 : k / i.1 % 65536 ≠ 0 := by
        intro h1
        rw [h1] at h
        cases h
      have e' : substS (i :: R) c k t = bindT (fun c' j => substS R (c * c') (k - i.2.1 + j))
          i.2.2 t := by
        funext f
        rw [e, h, Bool.cond_false, ns_eq]
        congr 2
        funext c' j
        rw [is_eq, ns_eq]
      rw [e']
      have h2 : IsOp (fun c' j => substS R (c * c') (k - i.2.1 + j))
          fun j w => c * substV R (k - i.2.1 + j) w := fun c' j t =>
        (substS_op R _ _ t).congr fun w => by push_cast; ring
      refine (bindT_eq h2 _ t).congr fun w => ?_
      rw [V_mul, substV, ite_eq_right h1]
    · have h1 : k / i.1 % 65536 = 0 := Nat.eq_of_beq_eq_true h
      have e' : substS (i :: R) c k t = substS R c k t := by
        funext f
        rw [e, h, Bool.cond_true]
      rw [e']
      exact (substS_op R c k t).congr fun w => by rw [substV, ite_eq_left h1]

end

end Cod

end QED.FourLoop.QuenchedLoop
end
