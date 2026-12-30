/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Circuit

/-!
# Checking factors directly on exponent words

Insert one factor only if its five-bit exponent has room for an increment.
The permutation of expanded powers follows by induction on the gap.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

noncomputable section

private theorem insert_order (i : ℕ) (xs : List ℕ) (h : xs.Pairwise (· ≤ ·)) :
    (addId i xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [addId]
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    rw [addId]
    split
    · rename_i hi
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨ha, ht⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hi
      · exact le_trans hi (ha x hx)
    · rename_i hi
      refine List.pairwise_cons.mpr ⟨?_, ih ht⟩
      intro x hx
      rcases List.mem_cons.mp ((addId_perm _ _).mem_iff.mp hx) with rfl | hx
      · exact (lt_of_not_ge hi).le
      · exact ha x hx

private theorem ordered (xs : List ℕ) : (sortedIds xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insert_order x _ ih

theorem fit_of_perm {d g h : Den} (e : d.k * g.k = h.k)
    (p : (d.ids ++ g.ids).Perm h.ids) : d.fits g h = true := by
  have he := ((sorted_perm _).trans p).trans (sorted_perm h.ids).symm
  have hh := he.eq_of_pairwise' (ordered _) (ordered _)
  simp [Den.fits, e, hh]

theorem good_left {A : Bank} {d g h : Den} (e : d.k * g.k = h.k)
    (p : (d.ids ++ g.ids).Perm h.ids) (hh : h.good A = true) : d.good A = true := by
  simp only [Den.good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hh ⊢
  exact ⟨Nat.pos_of_mul_pos_right (e.symm ▸ hh.1),
    fun x hx => hh.2 x (p.mem_iff.mp (List.mem_append_left _ hx))⟩

def digit (w i : Nat) := w / 32 ^ i % 32

theorem digit_add {w i : Nat} (h : digit w i < 31) (j : Nat) :
    digit (w + 32 ^ i) j = if j = i then digit w j + 1 else digit w j := by
  unfold digit at *
  rcases lt_trichotomy j i with hj | hj | hj
  · have e : 32 ^ i = 32 ^ j * (32 * 32 ^ (i - (j+1))) := by
      rw [← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_of_le hj]
    rw [ite_eq_right hj.ne, e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  · subst j
    rw [ite_eq_left rfl, Nat.add_div_right _ (by positivity)]
    omega
  · have hx : (w + 32 ^ i) / 32 ^ (i+1) = w / 32 ^ (i+1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_div_right _ (by positivity)]
      omega
    have e : 32 ^ j = 32 ^ (i+1) * 32 ^ (j-(i+1)) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    rw [ite_eq_right (ne_of_gt hj), e, ← Nat.div_div_eq_div_mul, hx, Nat.div_div_eq_div_mul]

def expand (c : Nat → Nat) (w : Nat) (ns : List Nat) :=
  ns.flatMap fun j => List.replicate (digit w j) (c j)

private theorem unchanged_digits (c : Nat → Nat) {i w : Nat} (h : digit w i < 31)
    {ns : List Nat} (hn : i ∉ ns) : expand c (w + 32 ^ i) ns = expand c w ns := by
  apply List.flatMap_congr
  intro x hx
  rw [digit_add h, ite_eq_right (show x ≠ i from fun e => hn (e ▸ hx))]

private theorem inc_perm (c : Nat → Nat) {i w : Nat} (h : digit w i < 31)
    {ns : List Nat} (hn : ns.Nodup) (hi : i ∈ ns) :
    (expand c (w + 32 ^ i) ns).Perm (c i :: expand c w ns) := by
  induction ns with
  | nil => simp at hi
  | cons j ns ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    simp only [expand, List.flatMap_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [digit_add h, ite_eq_left rfl, List.replicate_succ, List.cons_append]
      simp only [expand] at *
      have e := unchanged_digits c h h1
      unfold expand at e
      rw [e]
    · have e : j ≠ i := fun e => h1 (e.symm ▸ hi)
      rw [digit_add h, ite_eq_right e]
      exact ((List.Perm.refl _).append (ih h2 hi)).trans List.perm_middle

def grow (w i : Nat) := Nat.add w (Nat.shiftLeft 1 (Nat.mul 5 i))

def extend (w u : Nat) (is : List Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun v => Nat.beq v u)
    (fun i _ next v =>
      Nat.blt i 64 && Nat.blt (Nat.mod (Nat.shiftRight v (Nat.mul 5 i)) 32) 31 &&
      next (grow v i)) is w

theorem extend_perm (c : Nat → Nat) {w u : Nat} {is : List Nat} (he : extend w u is = true) :
    (expand c w (List.range 64) ++ is.map c).Perm (expand c u (List.range 64)) := by
  induction is generalizing w with
  | nil =>
    change Nat.beq w u = true at he
    rw [Nat.beq_eq.mp he, List.map_nil, List.append_nil]
  | cons i is ih =>
    change (_ && _ && extend (grow w i) u is) = true at he
    simp only [Bool.and_eq_true, Nat.blt_eq] at he
    have h : digit w i < 31 := by
      have e : 32 ^ i = 2 ^ (5 * i) := by rw [pow_mul]; rfl
      rw [digit, e, ← Nat.shiftRight_eq_div_pow]
      exact he.1.2
    have e : grow w i = w + 32 ^ i := by
      change w + (1 <<< (5 * i)) = _
      rw [Nat.one_shiftLeft, pow_mul]
      rfl
    have p := ih he.2
    rw [e] at p
    have t := inc_perm c h List.nodup_range (List.mem_range.mpr he.1.1)
    rw [List.map_cons]
    refine List.perm_middle.trans ?_
    exact (t.symm.append (List.Perm.refl _)).trans p

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
