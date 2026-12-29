/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.FastRowTests
public import QED.FourLoop.GroupV.Relations.RelationSeeds

/-!
# Relation Template Packing

Splits the packed fields of a relation template into contributions from its terms and factors.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.RelationTemplateProof

variable {α β : Type*} {γ : Type*}

/-- A lane mask whose addition is bitwise union. -/
@[ext] structure Mask where
  bits : ℕ

/-- The empty lane mask. -/
instance : Zero Mask := ⟨⟨0⟩⟩
/-- Combines lane masks by taking the bitwise union. -/
instance : Add Mask := ⟨fun a b => ⟨a.bits ||| b.bits⟩⟩

/-- Lane masks form a commutative monoid under bitwise union. -/
instance : AddCommMonoid Mask where
  zero := 0
  add := (· + ·)
  zero_add a := Mask.ext (Nat.zero_or a.bits)
  add_zero a := Mask.ext (Nat.or_zero a.bits)
  add_assoc a b c := Mask.ext (Nat.lor_assoc a.bits b.bits c.bits)
  add_comm a b := Mask.ext (Nat.lor_comm a.bits b.bits)
  nsmul := nsmulRec

/-- The zero mask has no bits. -/
@[simp] theorem mask_zero : (0 : Mask).bits = 0 := rfl
/-- The mask with no bits is the zero mask. -/
@[simp] theorem mask_mk_zero : Mask.mk 0 = 0 := rfl
/-- The bits of a sum of masks are the bitwise "or" of the bits. -/
@[simp] theorem mask_add (a b : Mask) : (a + b).bits = a.bits ||| b.bits := rfl

/-- The four fields used during the packing of a relation segment. -/
abbrev Parts := ℕ × Mask × ℕ × ℕ

/-- The sum of a list of four-component contributions is taken componentwise. -/
theorem sum_parts (l : List α) (f : α → Parts) :
    (l.map f).sum =
      ((l.map fun u => (f u).1).sum, (l.map fun u => (f u).2.1).sum,
        (l.map fun u => (f u).2.2.1).sum, (l.map fun u => (f u).2.2.2).sum) := by
  induction l with
  | nil => rfl
  | cons u l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl

private theorem mask_fold (l : List α) (f : α → ℕ) (m : Mask) :
    m + (l.map fun u => Mask.mk (f u)).sum =
      Mask.mk ((l.map f).foldl Nat.lor m.bits) := by
  induction l generalizing m with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons, ← add_assoc]
    exact ih _

private theorem mask_sum (l : List α) (f : α → ℕ) :
    (l.map fun u => Mask.mk (f u)).sum = Mask.mk ((l.map f).foldl Nat.lor 0) := by
  simpa only [zero_add, mask_zero] using mask_fold l f 0

/-- A double sum over two lists can be taken in either order. -/
theorem sum_swap (l : List α) (m : List β) [AddCommMonoid γ] (f : α → β → γ) :
    (l.map fun a => (m.map (f a)).sum).sum =
      (m.map fun b => (l.map fun a => f a b).sum).sum := by
  have h (f g : β → γ) :
      (m.map fun b => f b + g b).sum = (m.map f).sum + (m.map g).sum :=
    List.sum_map_add
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, h, ih]

/-- Selects the four contributions of a variable in the given sector. -/
def select (s a : ℕ) (v : Va) : Parts :=
  if s.testBit a then (v.kp, ⟨v.mp⟩, v.x, 0) else (v.kn, ⟨v.mn⟩, 0, v.y)

/-- Applies the segment constructor to the four packed fields. -/
def applyParts (f : ℕ → ℕ → ℕ → ℕ → Sg) (p : Parts) : Sg :=
  f p.1 p.2.1.bits p.2.2.1 p.2.2.2

private theorem va_parts_shift (l : List Va) (s a : ℕ) (p : Parts)
    (f : ℕ → ℕ → ℕ → ℕ → Sg) :
    vaS l (s >>> a) p.1 p.2.1.bits p.2.2.1 p.2.2.2 f =
      applyParts f (p + ((l.zipIdx a).map fun u => select s u.2 u.1).sum) := by
  induction l generalizing a p with
  | nil => simp [vaS, applyParts]
  | cons v l ih =>
    obtain ⟨kp, mp, x, kn, mn, y⟩ := v
    have hb : Nat.beq (Nat.land (s >>> a) 1) 1 = s.testBit a := by
      change (((s >>> a) &&& 1) == 1) = _
      rw [Nat.and_one_is_mod, show s.testBit a = (s >>> a).testBit 0 by simp]
      apply Bool.eq_iff_iff.mpr
      simp only [Nat.testBit_zero, beq_iff_eq, decide_eq_true_eq]
    have hright : Nat.shiftRight (s >>> a) 1 = s >>> (a + 1) :=
      (Nat.shiftRight_add ..).symm
    change Bool.rec (motive := fun _ => Sg)
      (vaS l (Nat.shiftRight (s >>> a) 1) (p.1 + kn) (p.2.1.bits ||| mn)
        p.2.2.1 (p.2.2.2 + y) f)
      (vaS l (Nat.shiftRight (s >>> a) 1) (p.1 + kp) (p.2.1.bits ||| mp)
        (p.2.2.1 + x) p.2.2.2 f) (Nat.beq (Nat.land (s >>> a) 1) 1) = _
    rw [hb, hright]
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ← add_assoc]
    obtain ⟨k, m, x₀, y₀⟩ := p
    cases ht : s.testBit a
    · simpa only [select, ht, Bool.false_eq_true, ite_false, Prod.mk_add_mk, Prod.fst, Prod.snd,
      mask_add, add_zero] using
        ih (a + 1) (k + kn, m + ⟨mn⟩, x₀, y₀ + y)
    · simpa only [select, ht, ite_true, Prod.mk_add_mk, Prod.fst, Prod.snd, mask_add,
      add_zero] using
        ih (a + 1) (k + kp, m + ⟨mp⟩, x₀ + x, y₀)

/-- The function `vaS` applies `f` to the contributions of all variables added to the base. -/
theorem va_parts (l : List Va) (s : ℕ) (p : Parts) (f : ℕ → ℕ → ℕ → ℕ → Sg) :
    vaS l s p.1 p.2.1.bits p.2.2.1 p.2.2.2 f =
      applyParts f (p + (l.zipIdx.map fun u => select s u.2 u.1).sum) := by
  simpa only [Nat.shiftRight_zero] using va_parts_shift l s 0 p f

/-- Counts the lanes contributed by a relation term. -/
def width : RelTerm → ℕ
  | .img .. => 1
  | .own .. => 2

/-- Pairs each relation term with the starting index of its lanes. -/
def numbered : ℕ → List RelTerm → List (ℕ × RelTerm)
  | _, [] => []
  | t, u :: l => (t, u) :: numbered (t + width u) l

private theorem numbered_fold (l : List RelTerm) (t : ℕ) (acc : List (ℕ × RelTerm)) :
    (l.foldl (fun p u => (p.1 + width u, p.2 ++ [(p.1, u)])) (t, acc)).2 =
      acc ++ numbered t l := by
  induction l generalizing t acc with
  | nil => simp [numbered]
  | cons u l ih => simp only [List.foldl_cons, ih, numbered, List.append_assoc,
    List.singleton_append]

/-- Selects the low byte of a lane at the given index. -/
def laneMask (t : ℕ) : ℕ := 255 * 2 ^ (192 * t)

/-- Encodes the label contribution of an image lane. -/
def label (g t up c : ℕ) : ℕ :=
  (up * 2 ^ 16 + (32 * g + t - 1) * 2 ^ 133 + c) * 2 ^ (192 * t)

/-- Contributes the sector-independent fields of a relation term. -/
def base (g : ℕ) (p : ℕ × RelTerm) : Parts :=
  match p.2 with
  | .img up _ _ => (label g p.1 up 0, ⟨laneMask p.1⟩, 0, 0)
  | .own c _ => (label g p.1 up0 0 + label g (p.1 + 1) up0 (c + 2 ^ 190), 0, 0, 0)

/-- Sums the sector-independent fields over all the terms of a segment. -/
def baseParts (g : ℕ) (l : List RelTerm) : Parts :=
  (((numbered 1 l).map fun p => (base g p).1).sum,
    ⟨((numbered 1 l).map fun p => (base g p).2.1.bits).sum⟩, 0, 0)

/-- Shifts a variable contribution to its position in a packed lane. -/
def weight (t a v : ℕ) : ℕ := v * 2 ^ (192 * t - 16 - 8 * a)

/-- Contributes the image factor selected by a sector and a lane mask. -/
def factor (s t : ℕ) (m : Mask) (w : ℕ × ℕ) : Parts :=
  if s.testBit w.1 then (0, m, weight t w.1 w.2, 0) else (0, m, 0, weight t w.1 w.2)

/-- Returns the lane index for a factor at the source label in the given sector. -/
def ownIndex (s t : ℕ) (w : ℕ × ℤ) : ℕ := if sg0 s w.1 w.2 then t + 1 else t

/-- Contributes the packed coefficient for a factor at the source label. -/
def ownFactor (s t : ℕ) (w : ℕ × ℤ) : Parts :=
  factor s (ownIndex s t w) ⟨laneMask (ownIndex s t w)⟩ (w.1, w.2.natAbs)

/-- Contributes the sign field of a lane. -/
def signPart (t : ℕ) (neg : Bool) : Parts :=
  (if neg then 2 ^ (192 * t + 190) else 0, 0, 0, 0)

/-- Contributes the packed fields for one variable of a relation term. -/
def piece (s a : ℕ) (p : ℕ × RelTerm) : Parts :=
  match p.2 with
  | .img _ b z =>
    if a = b then signPart p.1 (sg0 s b z) + factor s p.1 0 (b, z.natAbs) else 0
  | .own _ l => (l.map fun w => if w.1 = a then ownFactor s p.1 w else 0).sum

/-- The word of ones of a segment has a one in each of its lanes. -/
theorem rsg_o (g : ℕ) (l : List RelTerm) :
    (rsgOf g l).o = ((List.range ((l.map width).sum + 1)).map fun t => 2 ^ (192 * t)).sum :=
  rfl

/-- The base, mask and remaining words of a segment are the base contributions of its terms. -/
theorem rsg_base (g : ℕ) (l : List RelTerm) :
    ((rsgOf g l).k, Mask.mk (rsgOf g l).m, (0 : ℕ), (0 : ℕ)) = baseParts g l := by
  have h := numbered_fold l 1 []
  simp only [List.nil_append] at h
  have hk (p : ℕ × RelTerm) : (base g p).1 =
      match p.2 with
      | .img up _ _ => label g p.1 up 0
      | .own c _ => label g p.1 up0 0 + label g (p.1 + 1) up0 (c + 2 ^ 190) := by
    obtain ⟨t, u⟩ := p
    cases u <;> rfl
  have hm (p : ℕ × RelTerm) : (base g p).2.1.bits =
      match p.2 with | .img .. => laneMask p.1 | .own .. => 0 := by
    obtain ⟨t, u⟩ := p
    cases u <;> rfl
  simp only [baseParts, hk, hm, ← h]
  rfl

private theorem sum_map_eq_zero [AddMonoid α] (l : List β) (f : β → α)
    (h : ∀ w ∈ l, f w = 0) : (l.map f).sum = 0 := by
  apply List.sum_eq_zero
  intro w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact h v hv

-- The per-variable sums use ordinary addition, with bitwise OR for the mask.
/-- Sums the variable contributions to the packed fields of a segment. -/
theorem rsg_variables (g s : ℕ) (l : List RelTerm) :
    (((rsgOf g l).v.zipIdx).map fun u => select s u.2 u.1).sum =
      ((List.range 14).map fun a => ((numbered 1 l).map (piece s a)).sum).sum := by
  have hn := numbered_fold l 1 []
  simp only [List.nil_append] at hn
  change (l.foldl (fun p u =>
    (p.1 + (match u with | .img .. => 1 | .own .. => 2), p.2 ++ [(p.1, u)])) (1, [])).2
      = numbered 1 l at hn
  rw [← hn]
  simp only [rsgOf, List.zipIdx_map, List.map_map]
  have hidx : (List.range 14).zipIdx = (List.range 14).map fun a => (a, a) := by rfl
  rw [hidx, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  generalize (l.foldl (fun p u =>
    (p.1 + (match u with | .img .. => 1 | .own .. => 2), p.2 ++ [(p.1, u)])) (1, [])).2 = ps
  clear hn
  rw [sum_parts]
  cases hb : s.testBit a
  all_goals
    simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, select, hb,
      Bool.false_eq_true, ite_false, ite_true]
    simp only [← mask_sum]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals
    first
    | (apply congrArg List.sum; apply List.map_congr_left)
    | (symm; apply sum_map_eq_zero)
  all_goals
    intro p hp
    obtain ⟨t, u⟩ := p
    cases u with
    | img up b z =>
      by_cases hab : a = b
      · subst b
        by_cases hz : z < 0 <;> simp [piece, signPart, factor, weight, sg0, hb, hz]
      · simp [piece, hab]
    | own c ws =>
      simp only [piece, sum_parts, ← mask_sum]
      first
      | (apply congrArg List.sum; apply List.map_congr_left)
      | (apply sum_map_eq_zero)
      | (symm; apply sum_map_eq_zero)
      all_goals
        intro w hw
        by_cases hwa : w.1 = a
        · have hbit : s.testBit w.1 = s.testBit a := congrArg (Nat.testBit s) hwa
          by_cases hz : w.2 < 0 <;>
            simp [ownFactor, ownIndex, factor, sg0, hwa, hb, hz, weight, laneMask]
        · simp [hwa]

end QED.FourLoop.GroupV.Relations.RelationTemplateProof
