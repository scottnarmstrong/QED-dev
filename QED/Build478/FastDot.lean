/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FastTree
public import QED.FourLoop.GroupV.Path.FormC.Arithmetic

/-! # A sparse dot product checks a polynomial identity through a given order -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

open QED.Algebra.RowCert (Pol2 py)

noncomputable section

/-- Look up the tag and magnitude of a key. Missing entries are zero. -/
def get : Tree → Nat → Nat × Nat
  | .empty, _ => (0, 0)
  | .tip t y, i => if i = 1 then (t, y) else (0, 0)
  | .fork a b, i => if i < 2 then (0, 0)
    else if i % 2 = 0 then get a (i / 2) else get b (i / 2)

/-- Extend all keys by one binary digit. -/
def down (k : Nat) (p : Nat × Nat) : Nat × Nat := (2 * p.1 + k, p.2)

/-- The left operands use the unshifted magnitude at each tip. -/
def entries : Tree → List (Nat × Nat)
  | .empty => []
  | .tip _ x => [(1, x)]
  | .fork a b => (entries a).map (down 0) ++ (entries b).map (down 1)

theorem entries_pos (a : Tree) : ∀ p ∈ entries a, 0 < p.1 := by
  induction a with
  | empty => simp [entries]
  | tip => simp [entries]
  | fork a b ha hb =>
    simp only [entries, List.mem_append, List.mem_map]
    rintro p (⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩) <;> simp only [down]
    · have := ha v hv
      omega
    · omega

def term (m mask : Nat) (b : Tree) (p : Nat × Nat) : Nat :=
  mul m mask p.2 (get b p.1).1 (get b p.1).2

private theorem dot_empty (m mask : Nat) (a : Tree) : dot m mask a .empty = 0 := by
  cases a <;> rfl

private theorem dot_zero (m mask : Nat) (a b : Tree)
    (hb : ∀ i, 2 ≤ i → get b i = (0,0)) (k : Nat) :
    ((entries a).map (term m mask b ∘ down k)).sum = 0 := by
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
  have := entries_pos a p hp
  simp [term, down, hb (2 * p.1 + k) (by omega), mul]

private theorem dot_fork (m mask : Nat) (t a b : Tree) (k : Nat)
    (hk : k = 0 ∨ k = 1) :
    ((entries t).map (term m mask (.fork a b) ∘ down k)).sum =
      ((entries t).map (term m mask (if k = 0 then a else b))).sum := by
  apply congrArg List.sum
  refine List.map_congr_left fun p hp => ?_
  have := entries_pos t p hp
  have eq : get (.fork a b) (2*p.1+k) = get (if k = 0 then a else b) p.1 := by
    rw [get, ite_eq_right (by omega), show (2*p.1+k)/2 = p.1 by omega,
      show (2*p.1+k)%2 = k by omega]
    split <;> rfl
  simp only [Function.comp_def, term, down, eq]

/-- The computation includes exactly the products with matching keys. -/
theorem dot_eq (m mask : Nat) (a b : Tree) :
    dot m mask a b = ((entries a).map (term m mask b)).sum := by
  induction a generalizing b with
  | empty => rfl
  | tip t x =>
    cases b <;> simp [dot, entries, term, get, mul]
  | fork a c ha hc =>
    simp only [entries, List.map_append, List.map_map, List.sum_append]
    cases b with
    | empty =>
      rw [dot_empty, dot_zero m mask a .empty (by intros; rfl),
        dot_zero m mask c .empty (by intros; rfl), add_zero]
    | tip t x =>
      have he : ∀ i, 2 ≤ i → get (.tip t x) i = (0,0) := by
        intro i hi
        simp [get, show i ≠ 1 by omega]
      rw [dot_zero m mask a _ he, dot_zero m mask c _ he, add_zero]
      rfl
    | fork l r =>
      rw [dot_fork m mask a l r 0 (.inl rfl), dot_fork m mask c l r 1 (.inr rfl),
        ite_eq_left rfl, ite_eq_right (by decide : (1 : Nat) ≠ 0), ← ha, ← hc]
      rfl

/-- The ordinary unsigned residue represented by a signed tip. -/
def residue (g : Grid) (p : Nat × Nat) : Nat :=
  let u := g.low (Nat.shiftLeft p.2 (Nat.shiftRight p.1 1))
  if Nat.land p.1 1 = 0 then u else g.modulus - u

theorem low_eq (g : Grid) {a b : Nat} (h : a ≡ b [MOD g.modulus]) :
    g.low a = g.low b := by
  rw [g.low_eq, g.low_eq]
  exact h

theorem reduce_mod (g : Grid) (x : Nat) : g.low x ≡ x [MOD g.modulus] := by
  rw [g.low_eq]
  exact Nat.mod_modEq _ _

theorem negative_mod (g : Grid) (x : Nat) :
    g.modulus - g.low x + x ≡ 0 [MOD g.modulus] := by
  have hm : 0 < g.modulus := by
    change 0 < 1 <<< g.size
    rw [Nat.one_shiftLeft]
    positivity
  have hl : g.low x ≤ g.modulus := by rw [g.low_eq]; exact (Nat.mod_lt _ hm).le
  refine ((reduce_mod g x).symm.add_left _).trans ?_
  rw [Nat.sub_add_cancel hl]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)

/-- Moving the right shift and sign to the left operand preserves the residue. -/
theorem mod_mul (g : Grid) (x t b : Nat) :
    mul g.modulus (g.modulus - 1) x t b ≡ x * residue g (t,b) [MOD g.modulus] := by
  let a := t >>> 1
  have he : (x <<< a) * b = x * (b <<< a) := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    ac_rfl
  cases h : Nat.beq (Nat.land t 1) 0 with
  | false =>
    have hn : Nat.land t 1 ≠ 0 := fun hz => by rw [hz] at h; contradiction
    simp only [mul, h, residue, ite_eq_right hn]
    change (g.modulus - g.low (x <<< a)) * b ≡
      x * (g.modulus - g.low (b <<< a)) [MOD g.modulus]
    apply Nat.ModEq.add_right_cancel' ((x <<< a) * b)
    rw [← add_mul, he, ← mul_add]
    exact ((negative_mod g _).mul_right b).trans (by
      simpa using ((negative_mod g _).mul_left x).symm)
  | true =>
    have hp : Nat.land t 1 = 0 := Nat.eq_of_beq_eq_true h
    simp only [mul, h, residue, ite_eq_left hp]
    change g.low (x <<< a) * b ≡ x * g.low (b <<< a) [MOD g.modulus]
    exact ((reduce_mod g _).mul_right b).trans (he ▸ ((reduce_mod g _).mul_left x).symm)

/-- A uniform bound for the absolute coefficients and the number of z digits. -/
structure Bound where
  B : Nat
  z : Nat

def Bound.code (b : Bound) (x : Nat) : Code := ⟨x, b.B, b.z, true⟩

def Bound.times (a b : Bound) (q : Nat) : Bound :=
  ⟨q * min a.z b.z * a.B * b.B, a.z + b.z - 1⟩

/-- Replacing a code by another representative of the same residue preserves its reading. -/
theorem read_mod {g : Grid} {u : Bound} {x y : Nat} {p : Pol2}
    (h : Reads g (u.code x) p) (e : x ≡ y [MOD g.modulus]) :
    Reads g (u.code y) p := by
  intro hq hok
  obtain ⟨a,ha,hb,hc⟩ := h hq hok
  refine ⟨a,ha,hb,?_⟩
  change (g.modulus : ℤ) ∣ g.eval a - (x : ℤ) at hc
  change (g.modulus : ℤ) ∣ g.eval a - (y : ℤ)
  simpa only [sub_add_sub_cancel] using dvd_add hc (Nat.modEq_iff_dvd.mp e.symm)

theorem read_wire {g : Grid} {a b : Bound} {x t y : Nat} {p q : Pol2}
    (hp : Reads g (a.code x) p) (hq : Reads g (b.code (residue g (t,y))) q) :
    Reads g ((a.times b g.q).code (mul g.modulus (g.modulus - 1) x t y)) (p*q) :=
  read_mod (x := g.low (x * residue g (t,y))) (library.mul_reads hp hq)
    ((reduce_mod g _).trans (mod_mul g x t y).symm)

/-- Use one bound for all terms and reduce only after summation. -/
theorem read_total {α : Type} {g : Grid} (b : Bound) (l : List α)
    (x : α → Nat) (p : α → Pol2) (h : ∀ t ∈ l, Reads g (b.code (x t)) (p t)) :
    Reads g (Bound.code ⟨l.length * b.B, b.z⟩ (l.map x).sum) (l.map p).sum := by
  induction l with
  | nil =>
    intro _ _
    refine ⟨0, by simp, QED.Algebra.RatCert.Bd.zero _ _ _, ?_⟩
    simp [Grid.eval, Bound.code]
  | cons a l ih =>
    have ha := add_reads (h a List.mem_cons_self)
      (ih fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [Code.add, Bound.code, max_self] at ha
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
      Nat.add_comm (l.length * b.B)]
    exact read_mod (x := g.low (x a + (l.map x).sum)) ha (reduce_mod g _)

def room (g : Grid) (a b c : Bound) (n : Nat) : Bool :=
  0 < g.w && 0 < g.n && 0 < g.q && max (a.times b g.q).z c.z ≤ g.n &&
    n * (a.times b g.q).B + c.B < Nat.shiftLeft 1 g.w

/-- A successful dot product implies the polynomial congruence at every tested order. -/
theorem dot_sound {α : Type} {g : Grid} {a b c : Bound} {l : List α}
    {left right : Tree} {key x : α → Nat} {p r : α → Pol2} {y : Nat} {u : Pol2}
    (layout : entries left = l.map fun t => (key t, x t))
    (hl : ∀ t ∈ l, Reads g (a.code (x t)) (p t))
    (hr : ∀ t ∈ l, Reads g (b.code (residue g (get right (key t)))) (r t))
    (hy : Reads g (c.code y) u)
    (bound : room g a b c l.length = true)
    (test : check left ⟨g.size, right, y⟩ = true) :
    py ^ g.q ∣ (l.map fun t => p t * r t).sum - u := by
  let s := term g.modulus (g.modulus - 1) right
  have ht := read_total (g := g) (a.times b g.q) l (fun t => s (key t, x t))
    (fun t => p t * r t) (fun t h => read_wire (hl t h) (hr t h))
  have he : g.low (dot g.modulus (g.modulus - 1) left right) = y :=
    Nat.eq_of_beq_eq_true test
  rw [dot_eq, layout, List.map_map] at he
  apply library.equal_sound ht hy
  simp only [Grid.equal, Bound.code, room, Bool.and_eq_true, and_true, beq_iff_eq] at bound ⊢
  refine ⟨bound, ?_⟩
  rw [← he, g.low_eq, g.low_eq, g.low_eq, Nat.mod_mod]
  rfl

theorem check_of_run {t : Tree} {cs : List Column} (h : run t cs = true) :
    ∀ c ∈ cs, check t c = true := by
  induction cs with
  | nil => simp
  | cons a l ih =>
    change (check t a && run t l) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact ha
    · exact ih hb c hmem

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
