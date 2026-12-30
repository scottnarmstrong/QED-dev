/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.MeanRow

/-!
# The terms of a row with sixteen-bit positions
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.UpperA.Wide

open QED.Algebra.RatCert.Replay
open QED.Algebra.RowCert (ev ev_px ev_py)

/-- Check the terms while reading sixteen bits for each position. -/
noncomputable def rowSum16 (K : Nat) (l : ShortTerms) : Nat → Nat → (Nat → Bool) → Bool :=
  ShortTerms.rec (fun _ s f => f s)
    (fun L _ ih is s f => (fun i => lazyAnd (Nat.beq (key K i) (labelKey L))
      (ih (Nat.shiftRight is 16) (Nat.add (atPlace 1 i) s) f)) (Nat.mod is 65536))
    (fun k L _ ih is s f => (fun i => lazyAnd (lazyAnd (degreesLe k 7 1)
      (Nat.beq (key K i) (labelKey L))) (ih (Nat.shiftRight is 16)
        (Nat.add (atPlace (fieldNumber k) i) s) f)) (Nat.mod is 65536)) l

/-- A successful row check accounts for the value of each term. -/
def RowSoundAt (check : Nat → ShortTerms → Nat → Nat → (Nat → Bool) → Bool) : Prop :=
  ∀ (F : ℕ → ℂ) (z e : ℂ) (K : ℕ) (l : ShortTerms) (is s : ℕ) (f : ℕ → Bool),
    termNorm l ≤ 65535 →
    check K l is s f = true → ∃ L : Contributions, L.Ok (termNorm l) ∧ (∀ u ∈ L, u.2.2.1 = 0) ∧
      f (s + L.p) = true ∧
      L.val F z e K = (l.list.map fun u => ev z e u.1.pol * F u.2.key).sum

/-- The empty row passes its accumulator to the continuation. -/
private theorem rowS_nil (K is s : ℕ) (f : ℕ → Bool) :
    rowSum16 K .z is s f = f s := rfl

/-- A unit term checks its label and adds one at the selected place. -/
private theorem rowS_one (K : ℕ) (label : Label) (l : ShortTerms) (is s : ℕ) (f : ℕ → Bool) :
    rowSum16 K (.o label l) is s f =
      lazyAnd (Nat.beq (key K (is % 65536)) (labelKey label))
        (rowSum16 K l (is >>> 16) (atPlace 1 (is % 65536) + s) f) := rfl

/-- A coefficient term checks its degrees and label before updating the accumulator. -/
private theorem rowS_term (K : ℕ) (k : ShortPoly) (label : Label) (l : ShortTerms) (is s : ℕ)
    (f : ℕ → Bool) :
    rowSum16 K (.c k label l) is s f =
      lazyAnd (lazyAnd (degreesLe k 7 1) (Nat.beq (key K (is % 65536)) (labelKey label)))
        (rowSum16 K l (is >>> 16) (atPlace (fieldNumber k) (is % 65536) + s) f) := rfl

/-- The empty row has norm zero. -/
private theorem sumN_nil : termNorm .z = 0 := rfl

/-- A unit term increases the row norm by one. -/
private theorem sumN_one (label : Label) (l : ShortTerms) : termNorm (.o label l) = termNorm l +
    1 := rfl

/-- A coefficient term adds its norm to the row norm. -/
private theorem sumN_term (k : ShortPoly) (label : Label) (l : ShortTerms) :
    termNorm (.c k label l) = shortPolyNorm k + termNorm l := rfl

/-- The empty row has no terms. -/
private theorem tsList_nil : ShortTerms.list .z = [] := rfl

/-- A unit term has the constant monomial with coefficient one. -/
private theorem tsList_one (label : Label) (l : ShortTerms) :
    ShortTerms.list (.o label l) = (.c 1 0 0 .z, label) :: l.list := rfl

/-- A coefficient term contributes its polynomial and label. -/
private theorem tsList_term (k : ShortPoly) (label : Label) (l : ShortTerms) :
    ShortTerms.list (.c k label l) = (k, label) :: l.list := rfl

/-- The zero coefficient has packed value zero. -/
private theorem c40_nil : fieldNumber .z = 0 := rfl

/-- The leading monomial is shifted to its field before adding the tail. -/
private theorem c40_cons (r i j : ℕ) (k : ShortPoly) :
    fieldNumber (.c r i j k) = (r <<< (40 * (i + 8 * j))) + fieldNumber k := rfl

/-- The zero coefficient has norm zero. -/
private theorem cn_nil : shortPolyNorm .z = 0 := rfl

/-- The coefficient norm adds the leading scalar to the tail norm. -/
private theorem cn_cons (r i j : ℕ) (k : ShortPoly) : shortPolyNorm (.c r i j k) = r +
    shortPolyNorm k := rfl

/-- The degree test checks the monomial and the remaining coefficient. -/
private theorem moB_cons (r i j : ℕ) (k : ShortPoly) :
    degreesLe (.c r i j k) 7 1 = lazyAnd (lazyAnd (Nat.ble i 7) (Nat.ble j 1)) (degreesLe k 7 1) :=
        rfl

/-- The label check reads the label's key field. -/
private theorem lkey_eq (label : Label) : labelKey label = label.key := by
  cases label
  rfl

/-- A scalar fitting in one field stays below every higher field when packed. -/
private theorem packedMonomial_lt {r d k : ℕ} (hr : r < 2 ^ 40) (hdk : d < k) :
    r * 2 ^ (40 * d) < 2 ^ (40 * k) := by
  calc
    r * 2 ^ (40 * d) < 2 ^ 40 * 2 ^ (40 * d) := (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2 hr
    _ = 2 ^ (40 + 40 * d) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (40 * k) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)

/-- The field of a packed monomial contains its scalar, and all other fields are zero. -/
private theorem fd_packedMonomial {r d k : ℕ} (hr : r < 2 ^ 40) :
    fieldAt (r * 2 ^ (40 * d)) k = if k = d then r else 0 := by
  by_cases h : k = d
  · subst k
    rw [ite_eq_left rfl, fieldAt, Nat.mul_comm r, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      Nat.mod_eq_of_lt hr]
  · rw [ite_eq_right h, fieldAt]
    rcases lt_or_gt_of_ne h with hkd | hdk
    · have he : 40 * d = (40 * k + 40 * (d - k - 1)) + 40 := by omega
      have hp : r * 2 ^ (40 * d) =
          2 ^ (40 * k) * ((r * 2 ^ (40 * (d - k - 1))) * 2 ^ 40) := by
        rw [he, pow_add, pow_add]
        ac_rfl
      rw [hp, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_mod_left]
    · rw [Nat.div_eq_of_lt (packedMonomial_lt hr hdk), Nat.zero_mod]

/-- Packing a single bounded monomial preserves its value and scalar bound. -/
private theorem packedMonomial_sound (z e : ℂ) {r i j : ℕ}
    (hr : r < 2 ^ 40) (hi : i ≤ 7) (hj : j ≤ 1) :
    SmallFields (r * 2 ^ (40 * (i + 8 * j))) r 7 ∧
      fieldValue z e (r * 2 ^ (40 * (i + 8 * j))) = (r : ℂ) * z ^ i * e ^ j := by
  have hd : i + 8 * j < 16 := by omega
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · rw [show (640 : ℕ) = 40 * 16 by decide]
      exact packedMonomial_lt hr hd
    · intro k _
      rw [fd_packedMonomial hr]
      split <;> simp
    · intro k _ hk
      omega
  · have hmod : (i + 8 * j) % 8 = i := by omega
    have hdiv : (i + 8 * j) / 8 = j := by omega
    unfold fieldValue
    rw [Finset.sum_eq_single_of_mem (i + 8 * j) (Finset.mem_range.2 hd)]
    · rw [fd_packedMonomial hr, ite_eq_left rfl, hmod, hdiv]
    · intro k _ hk
      rw [fd_packedMonomial hr, ite_eq_right hk, Nat.cast_zero, zero_mul, zero_mul]

/-- A coefficient that passes the degree and norm bounds decodes to its polynomial value. -/
private theorem c40_sound (A : FieldArithmetic) (z e : ℂ) (k : ShortPoly)
    (hb : degreesLe k 7 1 = true) (hn : shortPolyNorm k ≤ 65535) :
    SmallFields (fieldNumber k) (shortPolyNorm k) 7 ∧ fieldValue z e (fieldNumber k) = ev z e
        k.pol := by
  induction k with
  | z =>
    rw [c40_nil, cn_nil, ShortPoly.pol, map_zero]
    exact ⟨A.mono 0 0 0 0 7 (A.zero z e).1 le_rfl (Nat.zero_le _), (A.zero z e).2⟩
  | c r i j k ih =>
    rw [cn_cons] at hn ⊢
    simp only [moB_cons, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at hb
    have hsum : r + shortPolyNorm k < 2 ^ 40 := hn.trans_lt (by decide)
    have hr : r < 2 ^ 40 := (Nat.le_add_right r (shortPolyNorm k)).trans_lt hsum
    obtain ⟨hcoef, hval⟩ := packedMonomial_sound z e hr hb.1.1 hb.1.2
    obtain ⟨htail, htval⟩ := ih hb.2 (by omega)
    obtain ⟨hsmall, _, hdecode⟩ := A.add z e _ _ _ _ 7 hcoef htail hsum
    rw [c40_cons, Nat.shiftLeft_eq]
    refine ⟨hsmall, ?_⟩
    simp only [hdecode, hval, htval, ShortPoly.pol, map_add, map_mul, map_natCast, map_pow,
      ev_px, ev_py, mul_assoc]

/-- Prepending a checked term adds its bound and value and accounts for the new accumulator. -/
private theorem rowContribution_cons (A : FieldArithmetic) {F : ℕ → ℂ} {z e : ℂ}
    {K i s c m : ℕ} {k : ShortPoly} {label : Label} {l : ShortTerms} {f : ℕ → Bool}
    (hkey : key K i = label.key) (hc : SmallFields c m 7) (hdec : fieldValue z e c = ev z e k.pol)
    (htail : ∃ L : Contributions, L.Ok (termNorm l) ∧ (∀ u ∈ L, u.2.2.1 = 0) ∧
      f ((atPlace c i + s) + L.p) = true ∧
      L.val F z e K = (l.list.map fun u => ev z e u.1.pol * F u.2.key).sum) :
    ∃ L : Contributions, L.Ok (m + termNorm l) ∧ (∀ u ∈ L, u.2.2.1 = 0) ∧ f (s + L.p) = true ∧
      L.val F z e K = (((k, label) :: l.list).map fun u => ev z e u.1.pol * F u.2.key).sum := by
  obtain ⟨L, hL, hneg, hf, hval⟩ := htail
  refine ⟨(i, c, 0, m) :: L, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨hc, A.mono 0 0 0 m 7 (A.zero z e).1 (Nat.zero_le _) (Nat.zero_le _)⟩
    · exact hL.1 u hu
  · simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add_left hL.2 m
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rfl
    · exact hneg u hu
  · change f (s + (atPlace c i + L.p)) = true
    rwa [← Nat.add_assoc, Nat.add_comm s (atPlace c i)]
  · change (fieldValue z e c - fieldValue z e 0) * F (key K i) + L.val F z e K =
      ev z e k.pol * F label.key + (l.list.map fun u => ev z e u.1.pol * F u.2.key).sum
    rw [(A.zero z e).2, sub_zero, hdec, hkey, hval]

/-- Each term of a successful row check contributes its packed coefficient at its checked label. -/
theorem rowSound16 (A : FieldArithmetic) : RowSoundAt rowSum16 := by
  intro F z e K l
  induction l with
  | z =>
    intro is s f _ hrow
    rw [rowS_nil] at hrow
    refine ⟨[], ?_, ?_, ?_, ?_⟩
    · simp [Contributions.Ok, sumN_nil]
    · simp
    · simpa [Contributions.p] using hrow
    · simp [Contributions.val, tsList_nil]
  | o label l ih =>
    intro is s f hn hrow
    rw [sumN_one, Nat.add_comm (termNorm l) 1] at hn ⊢
    rw [tsList_one]
    simp only [rowS_one, lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq, lkey_eq] at hrow
    have hunit := c40_sound A z e (.c 1 0 0 .z) rfl (by decide)
    change SmallFields 1 1 7 ∧ fieldValue z e 1 = ev z e (ShortPoly.c 1 0 0 .z).pol at hunit
    exact rowContribution_cons A hrow.1 hunit.1 hunit.2
      (ih (is >>> 16) (atPlace 1 (is % 65536) + s) f (by omega) hrow.2)
  | c k label l ih =>
    intro is s f hn hrow
    rw [sumN_term] at hn ⊢
    rw [tsList_term]
    simp only [rowS_term, lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq, lkey_eq] at hrow
    obtain ⟨hc, hdec⟩ := c40_sound A z e k hrow.1.1 (by omega)
    exact rowContribution_cons A hrow.1.2 hc hdec
      (ih (is >>> 16) (atPlace (fieldNumber k) (is % 65536) + s) f (by omega) hrow.2)

/-- The stored row format selects one of the two position widths. -/
noncomputable def rowSumWithSlots (wide : Bool) := if wide then rowSum16 else rowSum

/-- Both position widths account for the values of the terms of a row. -/
theorem rowSoundWithSlots (A : FieldArithmetic) (wide : Bool) :
    RowSoundAt (rowSumWithSlots wide) := by
  cases wide
  · exact rowSound A
  · exact rowSound16 A

end QED.FourLoop.GroupV.Path.FormC.UpperA.Wide

end
