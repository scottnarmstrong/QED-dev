/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.FastRowTests

/-!
# Relation Template Form

Relates the entries of a relation template to its lanes and checks their bounds.
-/

@[expose] public section

open QED.DimReg.GaussCert
namespace QED.FourLoop.GroupV.Relations.RelationTemplateProof

private theorem up0_lt : up0 < 2 ^ 112 := of_decide_eq_true rfl

private theorem up0_at {a : ℕ} (ha : a < 14) : upAt up0 a = 0 := by
  interval_cases a <;> rfl

private theorem up0_shift :
    (List.range 14).map (upAt up0) = List.replicate 14 0 := rfl

/-- Counts the lanes in a segment before packing it. -/
def laneCount (l : List RelTerm) : ℕ :=
  (l.map fun u => match u with | .img .. => 1 | .own .. => 2).sum

/-- The number of lanes of a list of terms is `laneCount`. -/
theorem lanes_length (s : ℕ) (l : List RelTerm) :
    (l.flatMap (RelTerm.at s)).length = laneCount l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    cases u <;> simp [RelTerm.at, laneCount]

/-- Returns the signed contribution of an entry to one shift, variable, and sign. -/
private def score (sh : List ℤ) (a : ℕ) (e : Bool) (u : Ent) : ℤ :=
  if (u.1 == sh && u.2.1 == a && u.2.2.1 == e) then u.2.2.2 else 0

private theorem total_eq (l : List Ent) (sh : List ℤ) (a : ℕ) (e : Bool) :
    total l sh a e = (l.map (score sh a e)).sum := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    by_cases h : (u.1 == sh && u.2.1 == a && u.2.2.1 == e) = true <;>
      simp [total, score, h, ← ih]

private theorem total_append (l m : List Ent) (sh : List ℤ) (a : ℕ) (e : Bool) :
    total (l ++ m) sh a e = total l sh a e + total m sh a e := by
  simp only [total_eq, List.map_append, List.sum_append]

private theorem total_eq_zero (l : List Ent) (sh : List ℤ) (a : ℕ) (e : Bool)
    (h : ∀ u ∈ l, u.1 ≠ sh ∨ u.2.1 ≠ a ∨ u.2.2.1 ≠ e) :
    total l sh a e = 0 := by
  rw [total_eq]
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.map_cons, List.sum_cons, ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    rcases h u (by simp) with hu | hu | hu <;> simp [score, hu]

private theorem sameL_of_total_eq {A B : ℤ} {l l' m : List Ent}
    (h : sameL A B l m = true)
    (he : ∀ sh a e, total l' sh a e = total l sh a e) :
    sameL A B l' m = true := by
  simp only [sameL, List.all_eq_true, beq_iff_eq] at h ⊢
  intro u _
  rw [he]
  by_cases hm : ∃ v ∈ l ++ m, v.1 = u.1 ∧ v.2.1 = u.2.1 ∧ v.2.2.1 = u.2.2.1
  · obtain ⟨v, hv, hs, ha, hb⟩ := hm
    simpa only [hs, ha, hb] using h v hv
  · have hz : ∀ v ∈ l ++ m, v.1 ≠ u.1 ∨ v.2.1 ≠ u.2.1 ∨ v.2.2.1 ≠ u.2.2.1 := by
      intro v hv
      by_contra! hkeys
      exact hm ⟨v, hv, hkeys⟩
    rw [total_eq_zero l _ _ _ (fun v hv => hz v (List.mem_append_left _ hv)),
      total_eq_zero m _ _ _ (fun v hv => hz v (List.mem_append_right _ hv)),
      mul_zero, mul_zero]

private theorem signed_factor (s a : ℕ) (z : ℤ) :
    sgn (sg0 s a z) * (z.natAbs : ℤ) * (if s.testBit a then 1 else -1) = z := by
  by_cases hz : z < 0
  · have h := Int.ofNat_natAbs_of_nonpos (show z ≤ 0 by omega)
    cases hb : s.testBit a <;> simp [sg0, sgn, hb, hz, h]
  · have h := Int.natAbs_of_nonneg (show 0 ≤ z by omega)
    cases hb : s.testBit a <;> simp [sg0, sgn, hb, hz, h]

/-- Expands a relation lane into entries of the linear form. -/
private def laneEntries (s : ℕ) (l : Ln) : List Ent :=
  let sh := (List.range 14).map (upAt l.up)
  (sh, 14, false, sgn l.neg * l.c) :: l.f.map fun w =>
    (sh, w.1, false, sgn l.neg * w.2 * (if s.testBit w.1 then 1 else -1))

/-- Expands a relation term into entries of the linear form. -/
private def termEntries : RelTerm → List Ent
  | .img up a z => [((List.range 14).map (upAt up), a, false, z)]
  | .own c l => (List.replicate 14 0, 14, false, -(c : ℤ)) ::
      l.map fun w => (List.replicate 14 0, w.1, false, w.2)

private theorem own_factors (s : ℕ) (l : List (ℕ × ℤ)) (sh : List ℤ) (a : ℕ)
    (e : Bool) :
    total ((l.filter fun w => !sg0 s w.1 w.2).map fun w =>
      (List.replicate 14 0, w.1, false, (w.2.natAbs : ℤ) * (if s.testBit w.1 then 1 else -1)))
      sh a e +
    total ((l.filter fun w => sg0 s w.1 w.2).map fun w =>
      (List.replicate 14 0, w.1, false, -(w.2.natAbs : ℤ) * (if s.testBit w.1 then 1 else -1)))
      sh a e =
    total (l.map fun w => (List.replicate 14 0, w.1, false, w.2)) sh a e := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    have h := signed_factor s w.1 w.2
    cases hb : sg0 s w.1 w.2 <;>
      simp only [hb, sgn, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul] at h
    all_goals
      simp only [total_eq] at ih ⊢
      simp only [List.filter_cons, hb, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_false, ite_true, List.map_cons, List.sum_cons, h]
      omega

private theorem term_total (s : ℕ) (u : RelTerm) (sh : List ℤ) (a : ℕ) (e : Bool) :
    total ((u.at s).flatMap (laneEntries s)) sh a e = total (termEntries u) sh a e := by
  cases u with
  | img up b z =>
    simp only [RelTerm.at, laneEntries, termEntries, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Nat.cast_zero, mul_zero, List.map_cons, List.map_nil, signed_factor,
      total_eq, List.sum_cons, List.sum_nil, add_zero]
    have hz : score sh a e ((List.range 14).map (upAt up), 14, false, 0) = 0 := by simp [score]
    rw [hz, zero_add]
  | own c l =>
    have h := own_factors s l sh a e
    simp only [total_eq] at h
    simp only [RelTerm.at, laneEntries, termEntries, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append, up0_shift, sgn, Bool.false_eq_true, ite_false, ite_true,
      Nat.cast_zero, mul_zero, one_mul, neg_one_mul, total_eq, List.map_cons,
      List.map_map, List.map_append, List.sum_append, List.sum_cons, Function.comp_def] at h ⊢
    have hz : score sh a e (List.replicate 14 0, 14, false, 0) = 0 := by simp [score]
    rw [hz]
    omega

private theorem totals_flatMap {α : Type} (l : List α) (f g : α → List Ent)
    (sh : List ℤ) (a : ℕ) (e : Bool)
    (h : ∀ u ∈ l, total (f u) sh a e = total (g u) sh a e) :
    total (l.flatMap f) sh a e = total (l.flatMap g) sh a e := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [List.flatMap_cons, total_append]
    rw [h u (by simp), ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

/-- Shows that replacing the terms by their lanes preserves the coefficients of the relation. -/
theorem sameL_lanes {A B : ℤ} {C : List (List RelTerm)} {cE s : ℕ} {m : List Ent}
    (h : sameL A B (ent0 cE C) m = true) :
    sameL A B (entI s cE (gsS C s)) m = true := by
  apply sameL_of_total_eq h
  intro sh a e
  unfold ent0 entI gsS
  change total (((C.map fun l => l.flatMap (RelTerm.at s)).flatten.flatMap (laneEntries s)) ++ _)
      sh a e = total ((C.flatten.flatMap termEntries) ++ _) sh a e
  simp only [total_append, List.flatten_eq_flatMap, List.flatMap_map, List.flatMap_assoc,
    Function.id_def]
  congr 1
  apply totals_flatMap
  intro l _
  apply totals_flatMap
  intro u _
  exact term_total s u sh a e

/-- Tests the exponent and coefficient bounds for a lane. -/
def laneOk (u : Ln) : Bool :=
  decide (u.up < 2 ^ 112) && decide (u.c + 7 * (u.f.map Prod.snd).sum < 2 ^ 16) &&
    decide ((u.f.map Prod.snd).sum ≤ 32) && (u.f.all fun w => decide (w.1 < 14)) &&
    (List.range 14).all fun a => decide (-1 ≤ upAt u.up a ∧ upAt u.up a ≤ 1)

/-- Tests the shift bounds for a lane at a valid label. -/
def laneLab (u : Ln) : Bool :=
  (List.range 14).all fun a => decide (a < 11) || decide (upAt u.up a ≤ 0) ||
    (decide (u.c = 0) && u.f.all fun w => decide (w.1 = a))

/-- Tests the conditions on a relation term before forming lanes in a sector. -/
def termOk : RelTerm → Bool
  | .img up a z => decide (up < 2 ^ 112) && decide (a < 14) && decide (z ≠ 0) &&
      decide (z.natAbs ≤ 32) && ((List.range 14).all fun b =>
        decide (-1 ≤ upAt up b ∧ upAt up b ≤ 1) &&
          (decide (b < 11) || decide (upAt up b ≤ 0) || decide (a = b)))
  | .own c l => decide (c + 7 * (l.map fun w => w.2.natAbs).sum < 2 ^ 16) &&
      decide ((l.map fun w => w.2.natAbs).sum ≤ 32) &&
      l.all fun w => decide (w.1 < 14) && decide (w.2 ≠ 0)

private theorem sum_filter_le {α : Type} (f : α → ℕ) (p : α → Bool) (l : List α) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp only [List.filter_cons, h, Bool.false_eq_true, ite_false, ite_true,
      List.map_cons, List.sum_cons] <;> omega

private theorem own_lane_ok (l : List (ℕ × ℤ)) (p : ℕ × ℤ → Bool)
    (neg : Bool) (c : ℕ)
    (hc : c + 7 * (l.map fun w => w.2.natAbs).sum < 2 ^ 16)
    (hz : (l.map fun w => w.2.natAbs).sum ≤ 32)
    (ha : ∀ w ∈ l, w.1 < 14) :
    laneOk ⟨neg, c, up0, (l.filter p).map fun w => (w.1, w.2.natAbs)⟩ = true ∧
    laneLab ⟨neg, c, up0, (l.filter p).map fun w => (w.1, w.2.natAbs)⟩ = true := by
  have hsum := sum_filter_le (fun w : ℕ × ℤ => w.2.natAbs) p l
  simp only [laneOk, laneLab, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.map_map, Function.comp_def]
  refine ⟨⟨⟨⟨⟨up0_lt, ?_⟩, hsum.trans hz⟩, ?_⟩, ?_⟩, ?_⟩
  · omega
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ha v (List.mem_of_mem_filter hv)
  · intro a h
    rw [up0_at (List.mem_range.mp h)]
    decide
  · intro a h
    rw [up0_at (List.mem_range.mp h)]
    simp

/-- Transfers the tests on a relation term to every lane that it contributes. -/
theorem term_lanes_ok {u : RelTerm} (h : termOk u = true) (s : ℕ) :
    ∀ v ∈ u.at s, laneOk v = true ∧ laneLab v = true := by
  cases u with
  | img up a z =>
    simp only [termOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with ⟨⟨⟨⟨hu, ha⟩, _⟩, hz⟩, hsh⟩
    intro v hv
    simp only [RelTerm.at, List.mem_singleton] at hv
    subst v
    simp only [laneOk, laneLab, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
    refine ⟨⟨⟨⟨⟨hu, ?_⟩, hz⟩, ?_⟩, fun b hb => (hsh b hb).1⟩, ?_⟩
    · omega
    · intro w hw
      rw [List.mem_singleton.mp hw]
      exact ha
    · intro b hb
      simpa using (hsh b hb).2
  | own c l =>
    simp only [termOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with ⟨⟨hc, hz⟩, ha⟩
    intro v hv
    simp only [RelTerm.at, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact own_lane_ok l _ false 0 (by omega) hz (fun w hw => (ha w hw).1)
    · exact own_lane_ok l _ true c hc hz (fun w hw => (ha w hw).1)

end QED.FourLoop.GroupV.Relations.RelationTemplateProof
