/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RelationTemplateForm
public import QED.FourLoop.GroupV.Relations.RelationTemplatePacking

/-!
# Relation Template Encoding

Identifies the packed segment calculated from a relation template with the encoding of its lanes.
-/

@[expose] public section

open Finset
namespace QED.FourLoop.GroupV.Relations.RelationTemplateProof

variable {α : Type*}

private theorem mask_add_self (m : Mask) : m + m = m :=
  Mask.ext (Nat.or_self m.bits)

private theorem zero_or_lane (t bound : ℕ) (b : Bool) (h : t < bound) :
    (if b then laneMask t else 0) < 2 ^ (192 * bound) := by
  split
  · unfold laneMask
    calc
      255 * 2 ^ (192 * t) < 2 ^ 8 * 2 ^ (192 * t) :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
      _ = 2 ^ (8 + 192 * t) := (pow_add ..).symm
      _ ≤ 2 ^ (192 * bound) := Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.two_pow_pos _

private theorem sum_mask_dvd (l : List α) (idx : α → ℕ) (use : α → Bool) (t : ℕ)
    (h : ∀ u ∈ l, t ≤ idx u) :
    2 ^ (192 * t) ∣ (l.map fun u => if use u then laneMask (idx u) else 0).sum := by
  induction l with
  | nil => exact dvd_zero _
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Nat.dvd_add _ (ih fun v hv => h v (List.mem_cons_of_mem _ hv))
    split
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.mul_le_mul_left _ (h u (by simp)))) _
    · exact dvd_zero _

private theorem ordered_mask (l : List α) (idx : α → ℕ) (use : α → Bool)
    (h : l.Pairwise (fun u v => idx u < idx v)) :
    ((l.map fun u => Mask.mk (if use u then laneMask (idx u) else 0)).sum).bits =
      (l.map fun u => if use u then laneMask (idx u) else 0).sum := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨hlt, hl⟩ := List.pairwise_cons.mp h
    simp only [List.map_cons, List.sum_cons, mask_add, ih hl]
    obtain ⟨a, ha⟩ := sum_mask_dvd l idx use (idx u + 1) hlt
    rw [ha, Nat.or_comm, add_comm (if use u then laneMask (idx u) else 0)]
    exact (Nat.two_pow_add_eq_or_of_lt (zero_or_lane (idx u) (idx u + 1) (use u)
      (Nat.lt_succ_self _)) a).symm

private theorem numbered_lower (l : List RelTerm) (t : ℕ) :
    ∀ p ∈ numbered t l, t ≤ p.1 := by
  induction l generalizing t with
  | nil => simp [numbered]
  | cons u l ih =>
    intro p hp
    simp only [numbered, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact le_rfl
    · exact (Nat.le_add_right _ _).trans (ih _ _ hp)

private theorem numbered_order (l : List RelTerm) (t : ℕ) :
    (numbered t l).Pairwise (fun u v => u.1 < v.1) := by
  induction l generalizing t with
  | nil => exact List.Pairwise.nil
  | cons u l ih =>
    apply List.Pairwise.cons _ (ih _)
    intro p hp
    have h := numbered_lower l (t + width u) p hp
    cases u <;> simp only [width] at h <;> omega

private theorem baseParts_sum (g : ℕ) (l : List RelTerm) :
    baseParts g l = ((numbered 1 l).map (base g)).sum := by
  let use : ℕ × RelTerm → Bool := fun p => match p.2 with | .img .. => true | .own .. => false
  have h (p : ℕ × RelTerm) : (base g p).2.1 = Mask.mk (if use p then laneMask p.1 else 0) := by
    obtain ⟨t, u⟩ := p
    cases u <;> rfl
  have hx (p : ℕ × RelTerm) : (base g p).2.2.1 = 0 := by
    obtain ⟨t, u⟩ := p
    cases u <;> rfl
  have hy (p : ℕ × RelTerm) : (base g p).2.2.2 = 0 := by
    obtain ⟨t, u⟩ := p
    cases u <;> rfl
  have hm := ordered_mask (numbered 1 l) Prod.fst use (numbered_order l 1)
  rw [sum_parts]
  simp only [baseParts, h, hx, hy, List.sum_map_zero]
  rw [← hm]

private theorem sum_indicator [AddCommMonoid α] (b : ℕ) (hb : b < 14) (x : α) :
    ((List.range 14).map fun a => if a = b then x else 0).sum = x := by
  rw [RelationRowProof.list_range_sum]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ ha
    simp [ha]
  · simp [hb]

private theorem sum_own_pieces (s t : ℕ) (l : List (ℕ × ℤ))
    (h : ∀ w ∈ l, w.1 < 14) :
    ((List.range 14).map fun a => (l.map fun w => if w.1 = a then ownFactor s t w else 0).sum).sum
      = (l.map (ownFactor s t)).sum := by
  rw [sum_swap]
  congr 1
  apply List.map_congr_left
  intro w hw
  simpa only [eq_comm (a := w.1)] using sum_indicator w.1 (h w hw) (ownFactor s t w)

/-- Requires every variable index used by a relation term to be below fourteen. -/
def termAxes : RelTerm → Prop
  | .img _ a _ => a < 14
  | .own _ l => ∀ w ∈ l, w.1 < 14

private theorem termOk_axes {u : RelTerm} (h : termOk u = true) : termAxes u := by
  cases u <;>
    simp only [termOk, termAxes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  · exact h.1.1.1.2
  · exact fun w hw => (h.2 w hw).1

/-- Contributes the packed fields of an enumerated lane. -/
def lanePart (s g : ℕ) (p : Ln × ℕ) : Parts :=
  (label g p.2 p.1.up (p.1.c + if p.1.neg then 2 ^ 190 else 0), 0, 0, 0) +
    (p.1.f.map (factor s p.2 ⟨laneMask p.2⟩)).sum

private theorem own_factor_partition (s t : ℕ) (l : List (ℕ × ℤ)) :
    (l.map (ownFactor s t)).sum =
      (((l.filter fun w => !sg0 s w.1 w.2).map fun w => (w.1, w.2.natAbs)).map
        (factor s t ⟨laneMask t⟩)).sum +
      (((l.filter fun w => sg0 s w.1 w.2).map fun w => (w.1, w.2.natAbs)).map
        (factor s (t + 1) ⟨laneMask (t + 1)⟩)).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    cases h : sg0 s w.1 w.2 <;>
      simp only [List.map_cons, List.sum_cons, ih, List.filter_cons, h, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ite_false, ite_true, ownFactor, ownIndex] <;> ac_rfl

private theorem image_label (g t up : ℕ) (neg : Bool) :
    label g t up 0 + (if neg then 2 ^ (192 * t + 190) else 0) =
      label g t up (if neg then 2 ^ 190 else 0) := by
  cases neg
  · simp only [Bool.false_eq_true, ite_false, add_zero]
  · simp only [ite_true, label, add_zero, add_mul, pow_add,
      mul_comm (2 ^ 190) (2 ^ (192 * t))]

private theorem term_parts (s g t : ℕ) (u : RelTerm) (hu : termAxes u) :
    base g (t, u) + ((List.range 14).map fun a => piece s a (t, u)).sum =
      (((u.at s).zipIdx t).map (lanePart s g)).sum := by
  cases u with
  | img up b z =>
    change b < 14 at hu
    simp only [piece, sum_indicator b hu, base, RelTerm.at, List.zipIdx_cons, List.zipIdx_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, lanePart, zero_add]
    cases hb : s.testBit b <;>
      simp only [hb, signPart, factor, Bool.false_eq_true, ite_false, ite_true,
        Prod.mk_add_mk, add_zero, zero_add, image_label]
  | own c l =>
    change (∀ w ∈ l, w.1 < 14) at hu
    simp only [piece, sum_own_pieces s t l hu, own_factor_partition, base, RelTerm.at,
      List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, lanePart, Bool.false_eq_true, ite_false, ite_true]
    have hhead (x y : ℕ) :
        ((x + y, 0, 0, 0) : Parts) = ((x, 0, 0, 0) : Parts) + ((y, 0, 0, 0) : Parts) := by
      simp only [Prod.mk_add_mk, zero_add]
    rw [hhead]
    exact add_add_add_comm
      ((label g t up0 0, 0, 0, 0) : Parts)
      ((label g (t + 1) up0 (c + 2 ^ 190), 0, 0, 0) : Parts)
      ((((l.filter fun w => !sg0 s w.1 w.2).map fun w => (w.1, w.2.natAbs)).map
        (factor s t ⟨laneMask t⟩)).sum)
      ((((l.filter fun w => sg0 s w.1 w.2).map fun w => (w.1, w.2.natAbs)).map
        (factor s (t + 1) ⟨laneMask (t + 1)⟩)).sum)

private theorem lanes_parts (s g t : ℕ) (l : List RelTerm) (h : ∀ u ∈ l, termAxes u) :
    ((numbered t l).map fun p => base g p + ((List.range 14).map fun a => piece s a p).sum).sum =
      ((((l.flatMap (RelTerm.at s)).zipIdx t).map (lanePart s g))).sum := by
  induction l generalizing t with
  | nil => rfl
  | cons u l ih =>
    simp only [numbered, List.map_cons, List.sum_cons, List.flatMap_cons, List.zipIdx_append,
      List.map_append, List.sum_append, term_parts s g t u (h u (by simp))]
    rw [show (u.at s).length = width u by cases u <;> rfl,
      ih _ (fun v hv => h v (List.mem_cons_of_mem _ hv))]

private theorem factors_mask (s t : ℕ) (m : Mask) (l : List (ℕ × ℕ)) :
    ((l.map (factor s t m)).sum).2.1 = if l.isEmpty then 0 else m := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    have h : (factor s t m w).2.1 = m := by simp [factor]; split <;> rfl
    simp only [List.map_cons, List.sum_cons, Prod.snd_add, Prod.fst_add, h, ih,
      List.isEmpty_cons, Bool.false_eq_true, ite_false]
    cases l <;> simp [mask_add_self]

private theorem lanePart_fields (s g : ℕ) (p : Ln × ℕ) :
    lanePart s g p =
      (label g p.2 p.1.up (p.1.c + if p.1.neg then 2 ^ 190 else 0),
       Mask.mk (if p.1.f.isEmpty then 0 else laneMask p.2),
       (p.1.f.map fun w => if s.testBit w.1 then weight p.2 w.1 w.2 else 0).sum,
       (p.1.f.map fun w => if s.testBit w.1 then 0 else weight p.2 w.1 w.2).sum) := by
  have hk (w : ℕ × ℕ) : (factor s p.2 ⟨laneMask p.2⟩ w).1 = 0 := by
    simp only [factor]; split <;> rfl
  have hx (w : ℕ × ℕ) : (factor s p.2 ⟨laneMask p.2⟩ w).2.2.1 =
      if s.testBit w.1 then weight p.2 w.1 w.2 else 0 := by
    simp only [factor]; split <;> rfl
  have hy (w : ℕ × ℕ) : (factor s p.2 ⟨laneMask p.2⟩ w).2.2.2 =
      if s.testBit w.1 then 0 else weight p.2 w.1 w.2 := by
    simp only [factor]; split <;> rfl
  have hm :
      (p.1.f.map fun w => (factor s p.2 ⟨laneMask p.2⟩ w).2.1).sum =
        Mask.mk (if p.1.f.isEmpty then 0 else laneMask p.2) := by
    have h := factors_mask s p.2 ⟨laneMask p.2⟩ p.1.f
    rw [sum_parts p.1.f (factor s p.2 _)] at h
    cases he : p.1.f.isEmpty <;>
      simpa only [he, Bool.false_eq_true, ite_false, ite_true, mask_mk_zero] using h
  rw [lanePart, sum_parts p.1.f (factor s p.2 _)]
  simp only [hk, hx, hy, hm, Prod.mk_add_mk, List.sum_map_zero, zero_add, add_zero]

private theorem zipIdx_order (l : List α) (t : ℕ) :
    (l.zipIdx t).Pairwise (fun u v => u.2 < v.2) := by
  induction l generalizing t with
  | nil => exact List.Pairwise.nil
  | cons u l ih =>
    rw [List.zipIdx_cons]
    exact List.Pairwise.cons (fun p hp => List.le_snd_of_mem_zipIdx hp) (ih _)

private theorem laneMask_eq_sum (s g : ℕ) (l : List Ln) :
    (((l.zipIdx 1).map (lanePart s g)).sum).2.1.bits =
      ((l.zipIdx 1).map fun p => if p.1.f.isEmpty then 0 else laneMask p.2).sum := by
  rw [sum_parts]
  have hnot (p : Ln × ℕ) :
      (if !p.1.f.isEmpty then laneMask p.2 else 0) =
        (if p.1.f.isEmpty then 0 else laneMask p.2) := by
    cases p.1.f.isEmpty <;> rfl
  simpa only [lanePart_fields, hnot] using ordered_mask (l.zipIdx 1) Prod.snd
    (fun p => !p.1.f.isEmpty) (zipIdx_order l 1)

private theorem encI_parts (s st g : ℕ) (l : List Ln) :
    encI s st (32 * g) l =
      applyParts (fun k m x y => Sg.I
        (((List.range (l.length + 1)).map fun t => 2 ^ (192 * t)).sum)
        (ones (192 * st) 32 * k) x y (ones (192 * st) 32 * m))
        (((l.zipIdx 1).map (lanePart s g)).sum) := by
  have hr : (((List.range (l.length + 1)).map fun t => 2 ^ (192 * t)).sum) =
      1 + ((l.zipIdx 1).map fun p => 2 ^ (192 * p.2)).sum := by
    rw [List.range_eq_range', List.range'_succ]
    simp only [List.map_cons, List.sum_cons, Nat.mul_zero, pow_zero, Nat.zero_add]
    rw [← List.zipIdx_map_snd 1 l, List.map_map]
    rfl
  have hm := laneMask_eq_sum s g l
  unfold encI applyParts
  rw [hr, hm, sum_parts]
  simp only [lanePart_fields, List.zipIdx_succ, List.map_map, Function.comp_def,
    label, weight, laneMask]
  have h (p : Ln × ℕ) : 32 * g + (p.2 + 1) - 1 = 32 * g + p.2 := by omega
  simp only [h, add_assoc]

/-- Identifies a packed segment with the encoding of the lanes from its relation terms. -/
theorem segment_eq (s st g : ℕ) (l : List RelTerm) (h : ∀ u ∈ l, termOk u = true) :
    vaS (rsgOf g l).v s (rsgOf g l).k (rsgOf g l).m 0 0
      (fun k m x y => Sg.I (rsgOf g l).o (ones (192 * st) 32 * k) x y (ones (192 * st) 32 * m)) =
      encI s st (32 * g) (l.flatMap (RelTerm.at s)) := by
  let R := rsgOf g l
  change vaS R.v s _ _ _ _ _ = _
  have hv := va_parts R.v s (R.k, ⟨R.m⟩, 0, 0)
    (fun k m x y => Sg.I R.o (ones (192 * st) 32 * k) x y (ones (192 * st) 32 * m))
  change vaS R.v s R.k R.m 0 0 _ = _ at hv
  rw [hv, encI_parts]
  have ho : R.o = (((List.range ((l.flatMap (RelTerm.at s)).length + 1)).map
      fun t => 2 ^ (192 * t)).sum) := by
    rw [lanes_length, rsg_o]
    rfl
  rw [ho, rsg_base, rsg_variables, baseParts_sum, sum_swap, ← List.sum_map_add,
    lanes_parts s g 1 l (fun u hu => termOk_axes (h u hu))]

end QED.FourLoop.GroupV.Relations.RelationTemplateProof
