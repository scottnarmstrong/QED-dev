/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ChangeForms

/-!
# Change Lines

Soundness of line checks and the packed masks that record which lines are present.
-/

@[expose] public section

open Finset
namespace QED.FourLoop.GroupV.Relations.ChangeProof

/-- The positional sum with a unit byte for each listed index. -/
def mask (l : List ℕ) : ℕ := (l.map (256 ^ ·)).sum

/-- The membership indicator for a line index. -/
def memberBit (l : List ℕ) (a : ℕ) : ℕ := if a ∈ l then 1 else 0

/-- The membership indicator is at most `1`. -/
theorem memberBit_le (l : List ℕ) (a : ℕ) : memberBit l a ≤ 1 := by
  unfold memberBit
  split <;> decide

/-- Distinct in-range indices give a packed membership mask. -/
theorem mask_eq_pack {n : ℕ} {l : List ℕ} (hl : l.Nodup) (hb : ∀ a ∈ l, a < n) :
    mask l = pack 256 (fun j : Fin n => memberBit l j) := by
  classical
  induction l with
  | nil => simp [mask, pack, memberBit]
  | cons a l ih =>
    have ⟨ha, hl⟩ := List.nodup_cons.1 hl
    let j : Fin n := ⟨a, hb a List.mem_cons_self⟩
    have heq (i : Fin n) : memberBit (a :: l) i =
        (if i = j then 1 else 0) + memberBit l i := by
      by_cases hi : i = j
      · subst i
        simp [memberBit, j, ha]
      · have he : i.val ≠ a := fun h => hi (Fin.ext h)
        simp [memberBit, hi, he]
    simp only [mask, List.map_cons, List.sum_cons]
    change 256 ^ a + mask l = _
    rw [ih hl (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))]
    simp only [pack, heq, add_mul, Finset.sum_add_distrib]
    simp [j, ite_mul]

private theorem mask_digit {n : ℕ} {l : List ℕ} (hl : l.Nodup) (hb : ∀ a ∈ l, a < n)
    {a : ℕ} (ha : a < n) : mask l / 256 ^ a % 256 = memberBit l a := by
  rw [mask_eq_pack hl hb]
  exact pack_digit (by decide) _ (fun j => (memberBit_le _ _).trans_lt (by decide)) ⟨a, ha⟩

/-- The line bit `a` of the mask of a list without repetitions is the membership indicator of
`a`. -/
theorem mask_lineBit {n : ℕ} {l : List ℕ} (hl : l.Nodup) (hb : ∀ a ∈ l, a < n)
    {a : ℕ} (ha : a < n) : lineBit (mask l) a = memberBit l a := by
  have hm := mask_digit hl hb ha
  have h := congrArg (· % 2) hm
  change (mask l / 256 ^ a % 256) % 2 = _ at h
  rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 256),
    Nat.mod_eq_of_lt ((memberBit_le l a).trans_lt (by decide))] at h

/-- The sum of `256 ^ f w` over the line pairs is the mask of the list of the values `f w`. -/
theorem lsumN_mask (ls : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) :
    lsumN ls (fun w => 256 ^ f w) = mask (ls.map f) := by
  rw [lsumN_eq]
  simp [mask, List.map_map, Function.comp_def]

/-- The index, line, and polynomial conditions certified for a list of line pairs. -/
structure LinesReady (vs : List HV) (q l : ℕ) (x : List ℕ) (ls : List (ℕ × ℕ)) : Prop where
  fst : (ls.map Prod.fst).Nodup
  snd : (ls.map Prod.snd).Nodup
  pair : ∀ w ∈ ls, w.1 < 14 ∧ w.2 < 14 ∧ lineBit l w.2 = 1 ∧
    Nat.land (pull (hvN vs w.1) x) lineMask = at8 q (w.2 + 2)

private theorem linesOk_cons (vs : List HV) (q l : ℕ) (x : List ℕ)
    (w : ℕ × ℕ) (ls : List (ℕ × ℕ)) (s t : ℕ) :
    linesOk vs q l x (w :: ls) s t = true ↔
      w.1 ≤ 13 ∧ w.2 ≤ 13 ∧ lineBit s w.1 = 0 ∧ lineBit t w.2 = 0 ∧
      lineBit l w.2 = 1 ∧ Nat.land (pull (hvN vs w.1) x) lineMask = at8 q (w.2 + 2) ∧
      linesOk vs q l x ls (s + 256 ^ w.1) (t + 256 ^ w.2) = true := by
  simp only [linesOk, andB_true, andBits_line, Nat.beq_eq, Nat.ble_eq]
  rfl

/-- The line check certifies the line pairs and their uniqueness. -/
theorem lines_spec {vs : List HV} {q l : ℕ} {x : List ℕ}
    {ls : List (ℕ × ℕ)} (h : linesOk vs q l x ls 0 0 = true) :
    LinesReady vs q l x ls := by
  suffices aux : ∀ (as bs : List ℕ), as.Nodup → bs.Nodup →
      (∀ a ∈ as, a < 14) → (∀ b ∈ bs, b < 14) →
      linesOk vs q l x ls (mask as) (mask bs) = true →
      LinesReady vs q l x ls ∧ ∀ w ∈ ls, w.1 ∉ as ∧ w.2 ∉ bs by
    exact (aux [] [] List.nodup_nil List.nodup_nil (by simp) (by simp) h).1
  clear h
  induction ls with
  | nil => exact fun _ _ _ _ _ _ _ => ⟨⟨by simp, by simp, by simp⟩, by simp⟩
  | cons w ls ih =>
    intro as bs hna hnb hba hbb h
    obtain ⟨ha, hb, hma, hmb, hline, hq, htail⟩ := (linesOk_cons ..).1 h
    rw [mask_lineBit hna hba (by omega)] at hma
    rw [mask_lineBit hnb hbb (by omega)] at hmb
    have hna' : w.1 ∉ as := by simpa [memberBit] using hma
    have hnb' : w.2 ∉ bs := by simpa [memberBit] using hmb
    have hrec : linesOk vs q l x ls (mask (w.1 :: as)) (mask (w.2 :: bs)) = true := by
      simpa only [mask, List.map_cons, List.sum_cons, Nat.add_comm (256 ^ w.1),
        Nat.add_comm (256 ^ w.2)] using htail
    obtain ⟨hr, hdisj⟩ := ih _ _ (List.nodup_cons.2 ⟨hna', hna⟩)
      (List.nodup_cons.2 ⟨hnb', hnb⟩)
      (by simp only [List.mem_cons]; intro a h; rcases h with rfl | h; exacts [by omega, hba a h])
      (by
        simp only [List.mem_cons]
        intro b h
        rcases h with rfl | h
        · omega
        · exact hbb b h) hrec
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hr.fst⟩
      rintro hm
      obtain ⟨v, hv, he⟩ := List.mem_map.1 hm
      exact (hdisj v hv).1 (by simp [he])
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hr.snd⟩
      rintro hm
      obtain ⟨v, hv, he⟩ := List.mem_map.1 hm
      exact (hdisj v hv).2 (by simp [he])
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨by omega, by omega, hline, hq⟩
      · exact hr.pair v hv
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨hna', hnb'⟩
      · obtain ⟨h₁, h₂⟩ := hdisj v hv
        exact ⟨fun h => h₁ (List.mem_cons_of_mem _ h), fun h => h₂ (List.mem_cons_of_mem _ h)⟩

/-- Accepted line pairs use only in-range indices. -/
theorem line_map_bound {vs : List HV} {q l : ℕ} {x : List ℕ} {ls : List (ℕ × ℕ)}
    (h : LinesReady vs q l x ls) :
    (∀ a ∈ ls.map Prod.fst, a < 14) ∧ (∀ b ∈ ls.map Prod.snd, b < 14) := by
  constructor
  · intro a ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
    exact (h.pair w hw).1
  · intro b hb
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hb
    exact (h.pair w hw).2.1

end QED.FourLoop.GroupV.Relations.ChangeProof
