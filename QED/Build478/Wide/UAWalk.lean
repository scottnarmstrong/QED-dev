/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Wide.UAChange
public import QED.Build478.Wide.RowSlots
public import QED.Algebra.RatCert.MeanSound
public import Mathlib.Tactic.LinearCombination

/-!
# A source test with wider momentum changes and row positions

The source certificate checks a product of the scaled template budget and
the cube of the change bound. The contributions fit within a forty-bit field.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.UpperA.Wide

open QED.Algebra.RatCert.Replay

open QED.Algebra.RowCert (ev)

noncomputable abbrev fullWalk := QED.Algebra.RatCert.Replay.walk

/-- The maximum source contribution, leaving room for both sides of the row. -/
def sourceBudget : Nat := 1099000000000

def uWalkSound (limit : Nat) : Prop :=
  ∀ (F : ℕ → ℂ) (z e : ℂ) (M : ℕ → MomentumChange) (Z : ℕ → ZeroSector),
    (∀ i, uMomentumChangeTrue limit F z (M i)) → (∀ i, ZeroSectorTrue F (Z i)) →
  ∀ (K x be : ℕ) (t : TemplateTerms) (h : TermSteps) (P N : ℕ) (f : ℕ → ℕ → Bool),
      smallTemplate t = true → be * coeffBudget (templateBound t) * (limit + 1) ^ 3 ≤ sourceBudget →
    (∀ u ∈ t.list, DigitsLe (x + u.1 - 72057594037927936)) → fullWalk M Z K x be t h P N f = true →
      ∃ L : Contributions, L.Ok sourceBudget ∧ f (P + L.p) (N + L.n) = true ∧
          L.val F z e K = be * t.val F z e x

/-! ### Contributions and continuations -/

/-- A successful term replay supplies contributions and a state for the continuation. -/
private def TermResult (F : ℕ → ℂ) (z e : ℂ) (K bound P N : ℕ)
    (f : TermSteps → ℕ → ℕ → Bool) (value : ℂ) : Prop :=
  ∃ (h' : TermSteps) (L : Contributions), L.Ok bound ∧ f h' (P + L.p) (N + L.n) = true ∧
    L.val F z e K = value

/-- Empty contributions leave both accumulators unchanged and have value zero. -/
private theorem termResult_empty {F : ℕ → ℂ} {z e : ℂ} {K bound P N : ℕ}
    {f : TermSteps → ℕ → ℕ → Bool} {h : TermSteps} (hf : f h P N = true) :
    TermResult F z e K bound P N f 0 := by
  exact ⟨h, [], by
      simp [Contributions.Ok], by simpa [Contributions.p, Contributions.n] using hf, rfl⟩

/-- Increasing the bound preserves the validity of a list of contributions. -/
private theorem ct_ok_mono {L : Contributions} {S T : ℕ} (hL : L.Ok S) (hST : S ≤ T) : L.Ok T :=
  ⟨hL.1, hL.2.trans hST⟩

/-- Appending two lists adds their bounds. -/
private theorem ct_ok_append {L R : Contributions} {S T : ℕ} (hL : L.Ok S) (hR : R.Ok T) :
    (L ++ R).Ok (S + T) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hL.1 u hu
    · exact hR.1 u hu
  · rw [List.map_append, List.sum_append]
    exact Nat.add_le_add hL.2 hR.2

/-- The positive accumulator is additive under append. -/
private theorem ct_p_append (L R : Contributions) : (L ++ R).p = L.p + R.p := by
  simp only [Contributions.p, List.map_append, List.sum_append]

/-- The negative accumulator is additive under append. -/
private theorem ct_n_append (L R : Contributions) : (L ++ R).n = L.n + R.n := by
  simp only [Contributions.n, List.map_append, List.sum_append]

/-- The value of the contributions is additive under append. -/
private theorem ct_val_append (F : ℕ → ℂ) (z e : ℂ) (K : ℕ) (L R : Contributions) :
    (L ++ R).val F z e K = L.val F z e K + R.val F z e K := by
  simp only [Contributions.val, List.map_append, List.sum_append]

/-- A leaf contributes either nothing or one checked entry at a key. -/
private theorem leaf_sound {F : ℕ → ℂ} {z e : ℂ} {Z : ℕ → ZeroSector}
    (hZ : ∀ j, ZeroSectorTrue F (Z j)) {K x a b bound P N : ℕ} {h : TermSteps}
    {f : TermSteps → ℕ → ℕ → Bool} (hx : DigitsLe x) (ha : SmallFields a bound 7) (hb : SmallFields
        b bound 7)
    (htest : leaf Z K x a b h P N f = true) :
    TermResult F z e K bound P N f ((fieldValue z e a - fieldValue z e b) * F x) := by
  cases h with
  | z =>
    change false = true at htest
    cases htest
  | n h =>
    change lazyAnd (Nat.beq a b) (f h P N) = true at htest
    rw [lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq] at htest
    rw [htest.1, sub_self, zero_mul]
    exact termResult_empty htest.2
  | o j h =>
    change lazyAnd (inZeroSector x (Z j)) (f h P N) = true at htest
    rw [lazyAnd_eq, Bool.and_eq_true] at htest
    rw [hZ j x hx htest.1, mul_zero]
    exact termResult_empty htest.2
  | k i h =>
    change lazyAnd (Nat.beq (key K i) x) (f h (atPlace a i + P) (atPlace b i + N)) = true at htest
    rw [lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq] at htest
    refine ⟨h, [(i, a, b, bound)], ?_, ?_, ?_⟩
    · simp [Contributions.Ok, ha, hb]
    · simpa only [Contributions.p, Contributions.n, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil,
        add_zero, Nat.add_comm] using htest.2
    · simp [Contributions.val, htest.1]
  | m j h =>
    change false = true at htest
    cases htest

/-! ### Changes of momenta -/

/-- Soundness for a replay function with a fixed number of changes still available. -/
private def StepSound (F : ℕ → ℂ) (z e : ℂ) (K depth limit : ℕ)
    (sub : ℕ → ℕ → ℕ → TermSteps → ℕ → ℕ → (TermSteps → ℕ → ℕ → Bool) → Bool) : Prop :=
  ∀ {x a b bound g P N : ℕ} {h : TermSteps} {f : TermSteps → ℕ → ℕ → Bool},
    DigitsLe x → SmallFields a bound g → SmallFields b bound g → g + 2 * depth ≤ 7 →
    bound * (limit + 1) ^ depth < 2 ^ 40 → sub x a b h P N f = true →
    TermResult F z e K (bound * (limit + 1) ^ depth) P N f
      ((fieldValue z e a - fieldValue z e b) * F x)

/-- The sum of the unsigned multiplicities of a change. -/
private def moveWeight (l : MoveTerms) : ℕ := (l.list.map fun u => u.2.1).sum

/-- The head of a change contributes its signed, shifted multiple of the label. -/
private theorem mt_val_cons (F : ℕ → ℂ) (z : ℂ) (y : ℕ) (neg : Bool)
    (r c s : ℕ) (l : MoveTerms) :
    (MoveTerms.c neg r c s l).val F z y =
      (if neg then -1 else 1) * (r : ℂ) * z ^ (c / 40) * F (y - s) + l.val F z y := rfl

/-- Scaling and shifting by a change term increases the degree bound by at most two. -/
private theorem shift_scaled (A : FieldArithmetic) (z e : ℂ) {a bound g r c : ℕ}
    (ha : SmallFields a bound g) (hr : r * bound < 2 ^ 40) (hc : c % 40 = 0) (hcMax : c ≤ 80)
    (hg : g + 2 ≤ 7) :
    SmallFields (Nat.shiftLeft (r * a) c) (r * bound) (g + 2) ∧
      fieldValue z e (Nat.shiftLeft (r * a) c) = z ^ (c / 40) * ((r : ℂ) * fieldValue z e a) := by
  have hdegree : c / 40 ≤ 2 := by omega
  have hshift : 40 * (c / 40) = c := by omega
  obtain ⟨hmul, _, hmulVal⟩ := A.mul z e r a bound g ha hr
  obtain ⟨hsmall, hval⟩ := A.shift z e _ _ _ (c / 40) hmul (by omega)
  rw [hshift] at hsmall hval
  exact ⟨A.mono _ _ _ _ _ hsmall le_rfl (by omega), by rw [hval, hmulVal]⟩

/-- Replay all terms of a change using the sound replay for the remaining depth. -/
private theorem tmR_sound (A : FieldArithmetic) {F : ℕ → ℂ} {z e : ℂ} {K depth limit : ℕ}
    {sub : ℕ → ℕ → ℕ → TermSteps → ℕ → ℕ → (TermSteps → ℕ → ℕ → Bool) → Bool}
    (hsub : StepSound F z e K depth limit sub) (l : MoveTerms) {y a b bound g : ℕ}
    (ha : SmallFields a bound g) (hb : SmallFields b bound g) (hg : g + 2 + 2 * depth ≤ 7)
    (hbits : ∀ u ∈ l.list, u.2.2.1 % 40 = 0 ∧ u.2.2.1 ≤ 80)
    (hgood : ∀ u ∈ l.list, DigitsLe (y - u.2.2.2))
    (hbound : moveWeight l * bound * (limit + 1) ^ depth < 2 ^ 40)
    {h : TermSteps} {P N : ℕ} {f : TermSteps → ℕ → ℕ → Bool}
    (htest : walkMove sub y a b l h P N f = true) :
    TermResult F z e K (moveWeight l * bound * (limit + 1) ^ depth) P N f
      ((fieldValue z e a - fieldValue z e b) * l.val F z y) := by
  induction l generalizing h P N f with
  | z =>
    have hz : MoveTerms.z.val F z y = 0 := rfl
    rw [hz, mul_zero]
    exact termResult_empty (show f h P N = true from htest)
  | c neg r c s l ih =>
    have hweight : moveWeight (.c neg r c s l) = r + moveWeight l := rfl
    rw [hweight, Nat.add_mul, Nat.add_mul] at hbound ⊢
    have hmem : (neg, r, c, s) ∈ (MoveTerms.c neg r c s l).list := List.mem_cons_self
    have hbit : c % 40 = 0 ∧ c ≤ 80 := hbits _ hmem
    have hlabel : DigitsLe (y - s) := hgood _ hmem
    have hpow : 0 < (limit + 1) ^ depth := Nat.pow_pos (Nat.succ_pos _)
    have hprod : r * bound ≤ r * bound * (limit + 1) ^ depth := Nat.le_mul_of_pos_right _ hpow
    have hr : r * bound < 2 ^ 40 := by omega
    obtain ⟨ha', haVal⟩ := shift_scaled A z e ha hr hbit.1 hbit.2 (by omega)
    obtain ⟨hb', hbVal⟩ := shift_scaled A z e hb hr hbit.1 hbit.2 (by omega)
    let a' := Nat.shiftLeft (r * a) c
    let b' := Nat.shiftLeft (r * b) c
    let pos := if neg then b' else a'
    let negPart := if neg then a' else b'
    have hpos : SmallFields pos (r * bound) (g + 2) := by cases neg <;> assumption
    have hneg : SmallFields negPart (r * bound) (g + 2) := by cases neg <;> assumption
    have hrun : sub (y - s) pos negPart h P N (fun h' P' N' => walkMove sub y a b l h' P' N' f) =
        true := by cases neg <;> exact htest
    obtain ⟨h', L, hLok, hLrun, hLval⟩ := hsub hlabel hpos hneg hg (by omega) hrun
    have hheadVal : (fieldValue z e pos - fieldValue z e negPart) * F (y - s) =
        (fieldValue z e a - fieldValue z e b) *
          ((if neg then -1 else 1) * (r : ℂ) * z ^ (c / 40) * F (y - s)) := by
      simp only [Nat.shiftLeft_eq'] at haVal hbVal
      cases neg <;> dsimp [pos, negPart, a', b'] <;> rw [haVal, hbVal] <;> ring
    obtain ⟨h'', R, hRok, hRrun, hRval⟩ := ih
      (fun u hu => hbits u (List.mem_cons_of_mem _ hu))
      (fun u hu => hgood u (List.mem_cons_of_mem _ hu)) (by omega) hLrun
    refine ⟨h'', L ++ R, ct_ok_append hLok hRok, ?_, ?_⟩
    · simpa only [ct_p_append, ct_n_append, Nat.add_assoc] using hRrun
    · rw [ct_val_append, hLval, hheadVal, hRval, mt_val_cons, mul_add]

/-- Extract the label test, the two exact divisions, and the replay of the change. -/
private theorem mvR_checks
    {sub : ℕ → ℕ → ℕ → TermSteps → ℕ → ℕ → (TermSteps → ℕ → ℕ → Bool) → Bool}
    {T : MomentumChange} {x a b P N : ℕ} {h : TermSteps} {f : TermSteps → ℕ → ℕ → Bool}
    (htest : applyMove sub T x a b h P N f = true) :
    T.Hit x ∧ (T.D * (a / T.D) = a ∧ T.D * (b / T.D) = b) ∧
      (fieldsLt28 (a / T.D) = true ∧ fieldsLt28 (b / T.D) = true) ∧
      walkMove sub (moveBase T.c0 x T.pm) (a / T.D) (b / T.D) T.l h P N f = true := by
  cases T
  simp only [applyMove, lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq] at htest
  exact ⟨htest.1, htest.2.1.1, htest.2.1.2, htest.2.2⟩

/-- An accepted change has the same value as the original term. -/
private theorem mvR_sound (A : FieldArithmetic) {F : ℕ → ℂ} {z e : ℂ} {K depth limit : ℕ}
    {sub : ℕ → ℕ → ℕ → TermSteps → ℕ → ℕ → (TermSteps → ℕ → ℕ → Bool) → Bool}
    (hsub : StepSound F z e K depth limit sub) {T : MomentumChange}
    (hT : uMomentumChangeTrue limit F z T)
    {x a b bound g P N : ℕ} {h : TermSteps} {f : TermSteps → ℕ → ℕ → Bool}
    (hx : DigitsLe x) (ha : SmallFields a bound g) (hb : SmallFields b bound g) (hg : g +
        2 * (depth + 1) ≤ 7)
    (hbound : bound * (limit + 1) ^ (depth + 1) < 2 ^ 40)
    (htest : applyMove sub T x a b h P N f = true) :
    TermResult F z e K (bound * (limit + 1) ^ (depth + 1)) P N f
      ((fieldValue z e a - fieldValue z e b) * F x) := by
  obtain ⟨hHit, ⟨hDa, hDb⟩, ⟨haOk, hbOk⟩, hterms⟩ := mvR_checks htest
  obtain ⟨ha', haVal⟩ := A.div z e T.D (a / T.D) bound g (hDa.symm ▸ ha) hT.pos hT.le haOk
  obtain ⟨hb', hbVal⟩ := A.div z e T.D (b / T.D) bound g (hDb.symm ▸ hb) hT.pos hT.le hbOk
  have hbudget : moveWeight T.l * bound * (limit + 1) ^ depth ≤ bound * (limit + 1) ^ (depth + 1) := by
    calc
      _ ≤ (limit + 1) * bound * (limit + 1) ^ depth :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hT.norm)
      _ = _ := by rw [pow_succ]; ac_rfl
  obtain ⟨h', L, hLok, hLrun, hLval⟩ := tmR_sound A hsub T.l ha' hb' (by omega) hT.bits
    (hT.good x hx hHit) (hbudget.trans_lt hbound) hterms
  refine ⟨h', L, ct_ok_mono hLok hbudget, hLrun, ?_⟩
  rw [hDa] at haVal
  rw [hDb] at hbVal
  rw [hLval, ← hT.val x hx hHit, haVal, hbVal]
  ring

/-- A replay at any depth yields bounded contributions of the original term's value. -/
private theorem stp_sound (A : FieldArithmetic) {F : ℕ → ℂ} {z e : ℂ} {M : ℕ → MomentumChange}
    {Z : ℕ → ZeroSector} {limit : Nat}
    (hM : ∀ j, uMomentumChangeTrue limit F z (M j)) (hZ : ∀ j, ZeroSectorTrue F (Z j)) (K depth : ℕ) :
    StepSound F z e K depth limit (walkTerm M Z K depth) := by
  induction depth with
  | zero =>
    intro x a b bound g P N h f hx ha hb hg _ htest
    have hleaf := leaf_sound (z := z) (e := e) hZ hx (A.mono _ _ _ _ _ ha le_rfl (by omega))
      (A.mono _ _ _ _ _ hb le_rfl (by omega)) htest
    simpa only [pow_zero, mul_one] using hleaf
  | succ depth ih =>
    intro x a b bound g P N h f hx ha hb hg hbound htest
    have hleaf (ht : leaf Z K x a b h P N f = true) :
        TermResult F z e K (bound * (limit + 1) ^ (depth + 1)) P N f
          ((fieldValue z e a - fieldValue z e b) * F x) := by
      have hle : bound ≤ bound * (limit + 1) ^ (depth + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
      exact leaf_sound hZ hx (A.mono _ _ _ _ _ ha hle (by omega))
        (A.mono _ _ _ _ _ hb hle (by omega)) ht
    cases h with
    | m j h => exact mvR_sound A ih (hM j) hx ha hb hg hbound htest
    | _ => exact hleaf htest

/-! ### Coefficient bounds for a relation -/

/-- Field extraction commutes with bitwise conjunction. -/
private theorem fd_land (a b k : ℕ) : fieldAt (a &&& b) k = fieldAt a k &&& fieldAt b k := by
  simp only [fieldAt, Nat.and_div_two_pow, Nat.and_mod_two_pow]

/-- A masked coefficient has zero fields outside `1`, `z`, and `e`. -/
private theorem masked_field_zero {a k : ℕ} (h : smallFields a = true) (hk : k < 16)
    (h0 : k ≠ 0) (h1 : k ≠ 1) (h8 : k ≠ 8) : fieldAt a k = 0 := by
  simp only [smallFields, Nat.beq_eq] at h
  have hmask : ∀ j : Fin 16, j.val ≠ 0 → j.val ≠ 1 → j.val ≠ 8 →
      fieldAt
          0xfff0000000000000000000000000000000000000000000000000000000000000000000fff0000000fff
        j.val = 0 := by decide +kernel
  have hfield := congrArg (fun v => fieldAt v k) h
  change fieldAt (a &&& _) k = fieldAt a k at hfield
  rw [fd_land, hmask ⟨k, hk⟩ h0 h1 h8, Nat.and_zero] at hfield
  exact hfield.symm

/-- Fieldwise addition adds the coefficient budgets. -/
private theorem coeffBudget_add {a b c : ℕ} (h : ∀ k < 16, fieldAt c k = fieldAt a k + fieldAt b k)
    :
    coeffBudget c = coeffBudget a + coeffBudget b := by
  simp only [coeffBudget, h 0 (by decide), h 1 (by decide), h 8 (by decide)]
  ac_rfl

/-- If each field is dominated by the corresponding masked field, the budget bounds every field. -/
private theorem field_le_budget {a entryCount : ℕ} (ht : smallFields entryCount = true)
    (hdom : ∀ k < 16, fieldAt a k ≤ fieldAt entryCount k) (k : ℕ) (hk : k < 16) :
    fieldAt a k ≤ coeffBudget a := by
  by_cases h0 : k = 0
  · subst k
    unfold coeffBudget
    omega
  by_cases h1 : k = 1
  · subst k
    unfold coeffBudget
    omega
  by_cases h8 : k = 8
  · subst k
    unfold coeffBudget
    omega
  · have h := hdom k hk
    rw [masked_field_zero ht hk h0 h1 h8] at h
    exact h.trans (Nat.zero_le _)

/-- A coefficient with smaller fields inherits the other coefficient's field bounds. -/
private theorem sm_of_le_fields {a b M N g g' : ℕ} (ha : SmallFields a M g) (hb : SmallFields b N
    g')
    (h : ∀ k < 16, fieldAt a k ≤ fieldAt b k) : SmallFields a N g' := by
  refine ⟨ha.lt, fun k hk => (h k hk).trans (hb.le k hk), ?_⟩
  intro k hk hg
  have hle := h k hk
  rw [hb.dg k hk hg] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Each digit is at most 15, so evaluating a linear form stays below its bound field by field. -/
private theorem lin_fields (A : FieldArithmetic) (z e : ℂ) (x : ℕ) (l : DigitForm)
    (ht : smallDigitForm l = true) :
    SmallFields (digitFormBound l) 4095 1 ∧ SmallFields (DigitForm.value x l) 4095 1 ∧
      ∀ k < 16, fieldAt (DigitForm.value x l) k ≤ fieldAt (digitFormBound l) k := by
  induction l with
  | z =>
    have hz := A.mono 0 0 0 4095 1 (A.zero z e).1 (by decide) (by decide)
    exact ⟨hz, hz, fun _ _ => le_rfl⟩
  | c s m l ih =>
    change lazyAnd (smallFields m) (lazyAnd (smallFields (digitFormBound (.c s m l)))
        (smallDigitForm l)) = true at ht
    simp only [lazyAnd_eq, Bool.and_eq_true] at ht
    obtain ⟨hm, hmask, htail⟩ := ht
    obtain ⟨hen, hlin, hdom⟩ := ih htail
    let d := Nat.land (Nat.shiftRight x s) 15
    have hd : d ≤ 15 := Nat.and_le_right
    have hdMul : d * 4095 ≤ 15 * 4095 := Nat.mul_le_mul_right _ hd
    have hmSmall := A.mask m hm
    obtain ⟨hdSmall, hdFields, _⟩ := A.mul z e d m _ _ hmSmall (hdMul.trans_lt (by decide))
    obtain ⟨h15Small, h15Fields, _⟩ := A.mul z e 15 m _ _ hmSmall (by decide)
    obtain ⟨hSmall, hFields, _⟩ := A.add z e _ _ _ _ _ hdSmall hlin
      ((Nat.add_le_add_right hdMul 4095).trans_lt (by decide))
    obtain ⟨_, hMaxFields, _⟩ := A.add z e _ _ _ _ _ h15Small hen (by decide)
    have hEval : DigitForm.value x (.c s m l) = d * m + DigitForm.value x l := by
      change m * d + DigitForm.value x l = _
      rw [Nat.mul_comm m d]
    have hMax : digitFormBound (.c s m l) = 15 * m + digitFormBound l := by
      change m * 15 + digitFormBound l = _
      rw [Nat.mul_comm m 15]
    have hFieldsLe : ∀ k < 16, fieldAt (DigitForm.value x (.c s m l)) k ≤ fieldAt (digitFormBound
        (.c s m l)) k := by
      intro k hk
      rw [hEval, hMax, hFields k hk, hMaxFields k hk, hdFields k hk, h15Fields k hk]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hd) (hdom k hk)
    have hevalSmall : SmallFields (DigitForm.value x (.c s m l)) (d * 4095 + 4095) 1 :=
        hEval.symm ▸ hSmall
    have henSmall := A.mask _ hmask
    exact ⟨henSmall, sm_of_le_fields hevalSmall henSmall hFieldsLe, hFieldsLe⟩

/-- Adding the constant part preserves the fieldwise bound for a linear form. -/
private theorem affine_fields (A : FieldArithmetic) (z e : ℂ) (x : ℕ) {a : ℕ} {l : DigitForm}
    (ha : smallFields a = true) (hl : smallDigitForm l = true) :
    SmallFields (a + DigitForm.value x l) (4095 + 4095) 1 ∧ SmallFields (a + digitFormBound l)
        (4095 + 4095) 1 ∧
      ∀ k < 16, fieldAt (a + DigitForm.value x l) k ≤ fieldAt (a + digitFormBound l) k := by
  obtain ⟨hen, hlin, hdom⟩ := lin_fields A z e x l hl
  have haSmall := A.mask a ha
  obtain ⟨hEval, hEvalFields, _⟩ := A.add z e _ _ _ _ _ haSmall hlin (by decide)
  obtain ⟨hMax, hMaxFields, _⟩ := A.add z e _ _ _ _ _ haSmall hen (by decide)
  refine ⟨hEval, hMax, ?_⟩
  intro k hk
  rw [hEvalFields k hk, hMaxFields k hk]
  exact Nat.add_le_add_left (hdom k hk) _

/-- An accepted relation head supplies the tests of both coefficients and the tail. -/
private theorem okT40_cons {up a b : ℕ} {p n : DigitForm} {t : TemplateTerms}
    (ht : smallTemplate (.c up a b p n t) = true) :
    (smallFields a = true ∧ smallFields b = true) ∧ (smallDigitForm p = true ∧ smallDigitForm n =
        true) ∧
      smallFields (templateBound (.c up a b p n t)) = true ∧ smallTemplate t = true := by
  simpa only [smallTemplate, lazyAnd_eq, Bool.and_eq_true] using ht

/-- The sum of the bounds of any accepted relation passes the mask. -/
private theorem tN_mask {t : TemplateTerms} (ht : smallTemplate t = true) : smallFields
    (templateBound t) = true := by
  cases t with
  | z => rfl
  | c up a b p n t => exact (okT40_cons ht).2.2.1

/-- The head has a shared coefficient bound, and its budget plus the tail's is the total. -/
private theorem walk_coeff_bounds (A : FieldArithmetic) (z e : ℂ) (x : ℕ) {up a b : ℕ}
    {p n : DigitForm} {t : TemplateTerms}
    (ht : smallTemplate (.c up a b p n t) = true) :
    ∃ B : ℕ, coeffBudget (templateBound (.c up a b p n t)) = B + coeffBudget (templateBound t) ∧
      SmallFields (a + DigitForm.value x p) B 1 ∧ SmallFields (b + DigitForm.value x n) B 1 := by
  obtain ⟨⟨ha, hb⟩, ⟨hp, hn⟩, hmask, htail⟩ := okT40_cons ht
  obtain ⟨haEval, haMax, haFields⟩ := affine_fields A z e x ha hp
  obtain ⟨hbEval, hbMax, hbFields⟩ := affine_fields A z e x hb hn
  let head := (a + digitFormBound p) + (b + digitFormBound n)
  obtain ⟨hHead, hHeadFields, _⟩ := A.add z e _ _ _ _ _ haMax hbMax (by decide)
  obtain ⟨_, hTotalFields, _⟩ := A.add z e _ _ _ _ _ hHead (A.mask _ (tN_mask htail)) (by decide)
  have hsum : ∀ k < 16, fieldAt (templateBound (.c up a b p n t)) k = fieldAt head k +
      fieldAt (templateBound t) k := hTotalFields
  have hle : ∀ k < 16, fieldAt head k ≤ fieldAt (templateBound (.c up a b p n t)) k := by
    intro k hk
    rw [hsum k hk]
    exact Nat.le_add_right _ _
  have hfield : ∀ k < 16, fieldAt head k ≤ coeffBudget head := field_le_budget hmask hle
  refine ⟨coeffBudget head, coeffBudget_add hsum, ⟨haEval.lt, ?_, haEval.dg⟩,
    ⟨hbEval.lt, ?_, hbEval.dg⟩⟩
  · intro k hk
    calc
      fieldAt (a + DigitForm.value x p) k ≤ fieldAt (a + digitFormBound p) k := haFields k hk
      _ ≤ fieldAt head k := by
        rw [show fieldAt head k = _ from hHeadFields k hk]
        exact Nat.le_add_right _ _
      _ ≤ coeffBudget head := hfield k hk
  · intro k hk
    calc
      fieldAt (b + DigitForm.value x n) k ≤ fieldAt (b + digitFormBound n) k := hbFields k hk
      _ ≤ fieldAt head k := by
        rw [show fieldAt head k = _ from hHeadFields k hk]
        exact Nat.le_add_left _ _
      _ ≤ coeffBudget head := hfield k hk

/-! ### The full walk -/

/-- Evaluation of a relation is the contribution of its head plus the value of its tail. -/
private theorem tp_val_cons (F : ℕ → ℂ) (z e : ℂ) (x up a b : ℕ) (p n : DigitForm)
    (t : TemplateTerms) :
    (TemplateTerms.c up a b p n t).val F z e x =
      (fieldValue z e (a + DigitForm.value x p) - fieldValue z e (b + DigitForm.value x n)) * F (x +
          up - 72057594037927936) +
        t.val F z e x := rfl

/-- Replay the relation with a bound computed from its actual coefficient budget. -/
private theorem walk_sound_budget (A : FieldArithmetic) {F : ℕ → ℂ} {z e : ℂ} {M : ℕ →
    MomentumChange} {Z : ℕ → ZeroSector} {limit : Nat}
    (hM : ∀ j, uMomentumChangeTrue limit F z (M j)) (hZ : ∀ j, ZeroSectorTrue F (Z j)) {K x be : ℕ}
        {t : TemplateTerms}
    {h : TermSteps} {P N : ℕ} {f : ℕ → ℕ → Bool} (ht : smallTemplate t = true)
    (htotal : be * coeffBudget (templateBound t) * (limit + 1) ^ 3 ≤ sourceBudget)
    (hgood : ∀ u ∈ t.list, DigitsLe (x + u.1 - 72057594037927936))
    (htest : fullWalk M Z K x be t h P N f = true) :
    ∃ L : Contributions, L.Ok (be * coeffBudget (templateBound t) * (limit + 1) ^ 3) ∧
      f (P + L.p) (N + L.n) = true ∧ L.val F z e K = be * t.val F z e x := by
  induction t generalizing h P N f with
  | z =>
    cases h with
    | z =>
      refine ⟨[], by simp [Contributions.Ok], ?_, ?_⟩
      · simpa [Contributions.p, Contributions.n] using (show f P N = true from htest)
      · simp [Contributions.val, TemplateTerms.val, TemplateTerms.list]
    | _ =>
      change false = true at htest
      cases htest
  | c up a b p n t ih =>
    obtain ⟨B, hB, ha, hb⟩ := walk_coeff_bounds A z e x ht
    rw [hB, Nat.mul_add, Nat.add_mul] at htotal
    have htail : be * coeffBudget (templateBound t) * (limit + 1) ^ 3 ≤ sourceBudget := by omega
    have hbeB : be * B * (limit + 1) ^ 3 ≤ sourceBudget := by omega
    have hbound : be * B * (limit + 1) ^ 3 < 2 ^ 40 := hbeB.trans_lt (by decide)
    have hmul : be * B < 2 ^ 40 :=
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos limit))).trans_lt hbound
    obtain ⟨haScaled, _, haVal⟩ := A.mul z e be _ B 1 ha hmul
    obtain ⟨hbScaled, _, hbVal⟩ := A.mul z e be _ B 1 hb hmul
    have hmem : (up, a, b, p, n) ∈ (TemplateTerms.c up a b p n t).list := List.mem_cons_self
    have hx := hgood (up, a, b, p, n) hmem
    change walkTerm M Z K 3 (x + up - 72057594037927936) (be * (a + DigitForm.value x p))
      (be * (b + DigitForm.value x n)) h P N (fun h' P' N' => fullWalk M Z K x be t h' P' N' f) =
          true at htest
    obtain ⟨h', L, hLok, hLrun, hLval⟩ :=
      stp_sound A hM hZ K 3 hx haScaled hbScaled (by decide) hbound htest
    obtain ⟨R, hRok, hRrun, hRval⟩ := ih (okT40_cons ht).2.2.2 htail
      (fun u hu => hgood u (List.mem_cons_of_mem _ hu)) hLrun
    refine ⟨L ++ R, ?_, ?_, ?_⟩
    · rw [hB, Nat.mul_add, Nat.add_mul]
      exact ct_ok_append hLok hRok
    · simpa only [ct_p_append, ct_n_append, Nat.add_assoc] using hRrun
    · rw [ct_val_append, hLval, hRval, haVal, hbVal, tp_val_cons]
      ring

/-- A successful walk represents the scaled relation by bounded contributions. -/
theorem uwalkSound (A : FieldArithmetic) (limit : Nat) : uWalkSound limit := by
  intro F z e M Z hM hZ K x be t h P N f ht htotal hgood htest
  obtain ⟨L, hLok, hrun, hval⟩ := walk_sound_budget A hM hZ ht htotal hgood htest
  exact ⟨L, ct_ok_mono hLok htotal, hrun, hval⟩

/-- Check the packed source walk and its coefficient multipliers. -/
noncomputable def ucheckSourceBase (wide : Bool) (T : Nat → Template) (M : Nat → MomentumChange)
    (Z : Nat → ZeroSector)
    (m : RelationSource) : Bool := RelationSource.rec (fun r t x h K ps ns al be sw =>
  lazyAnd (lazyAnd (validSeed x) (lazyAnd (Nat.ble (nat_lit 1) al)
      (lazyAnd (Nat.ble al (nat_lit 255)) (Nat.ble be (nat_lit 15)))))
    (Relation.rec (fun p n _ => lazyAnd (Nat.ble (Nat.add (termNorm p) (termNorm n))
        (nat_lit 65535))
      (rowSumWithSlots wide K p ps (nat_lit 0) fun a =>
        rowSumWithSlots wide K n ns (nat_lit 0) fun b =>
        Template.rec (fun ho t => lazyAnd (Nat.beq (Nat.shiftRight x (nat_lit 56)) ho)
          (fullWalk M Z K x be t h (nat_lit 0) (nat_lit 0) (compareSides al a b sw))) (T t))) r)) m

/-- Check the source and the template budget needed for its wide changes. -/
noncomputable def ucheckSourceWithSlots (wide : Bool) (limit : Nat) (T : Nat → Template)
    (M : Nat → MomentumChange) (Z : Nat → ZeroSector) (m : RelationSource) : Bool :=
  lazyAnd (Nat.ble (m.be * coeffBudget (templateBound (T m.t).t) * (limit + 1) ^ 3) sourceBudget)
    (ucheckSourceBase wide T M Z m)

def uCheckSourceSound (wide : Bool) (limit : Nat) : Prop :=
  ∀ (F : ℕ → ℂ) (z e : ℂ) (T : ℕ → Template) (M : ℕ → MomentumChange)
    (Z : ℕ → ZeroSector),
  (∀ i, TemplateTrue F z e (T i)) → (∀ i, uMomentumChangeTrue limit F z (M i)) →
      (∀ i, ZeroSectorTrue F (Z i)) →
  ∀ m : RelationSource, ucheckSourceWithSlots wide limit T M Z m = true →
    (m.r.list.map fun u => (u.1 * QED.Algebra.RowCert.ev z e u.2.1.pol) * F u.2.2.key).sum = 0

theorem ucheckSourceSound_of (A : FieldArithmetic) (wide : Bool) (limit : Nat)
    (R : RowSoundAt (rowSumWithSlots wide)) (W : uWalkSound limit) : uCheckSourceSound wide limit := by
  intro F z e T M Z hT hM hZ m h
  have ⟨htpl, hbase⟩ : Nat.ble (m.be * coeffBudget (templateBound (T m.t).t) * (limit + 1) ^ 3)
      sourceBudget = true ∧ ucheckSourceBase wide T M Z m = true := by
    simpa only [ucheckSourceWithSlots, lazyAnd_eq, Bool.and_eq_true] using h
  obtain ⟨⟨p, n, g⟩, t, x, h', K, ps, ns, al, be, sw⟩ := m
  have h1 : lazyAnd (lazyAnd (validSeed x) (lazyAnd (Nat.ble 1 al) (lazyAnd (Nat.ble al 255)
      (Nat.ble be 15))))
    (lazyAnd (Nat.ble (termNorm p + termNorm n) 65535) (rowSumWithSlots wide K p ps 0 fun a =>
      rowSumWithSlots wide K n ns 0 fun b =>
      lazyAnd (Nat.beq (Nat.shiftRight x 56) (T t).h) (fullWalk M Z K x be (T t).t h' 0 0
          (compareSides
          al a b sw)))) = true := hbase
  simp only [lazyAnd_eq, Bool.and_eq_true] at h1
  obtain ⟨⟨hx, a1, a2, _⟩, a4, h2⟩ := h1
  replace a1 := Nat.le_of_ble_eq_true a1
  replace a2 := Nat.le_of_ble_eq_true a2
  replace a4 := Nat.le_of_ble_eq_true a4
  obtain ⟨Lp, p1, twoPow, p3, p4⟩ := R F z e K p ps 0 _ (by omega) h2
  obtain ⟨PlainLanes, n1, n2, n3, n4⟩ := R F z e K n ns 0 _ (by omega) p3
  simp only [Bool.and_eq_true] at n3
  obtain ⟨b1, b2⟩ := n3
  have hh : x / 2 ^ 56 = (T t).h := by
    have := Nat.eq_of_beq_eq_true b1
    rwa [show Nat.shiftRight x 56 = x / 2 ^ 56 from Nat.shiftRight_eq_div_pow _ _] at this
  obtain ⟨L, l1, l2, l3⟩ := W F z e M Z hM hZ K x be (T t).t h' 0 0 _ (hT t).small
    (Nat.le_of_ble_eq_true htpl) ((hT t).good x hx hh) b2
  rw [(hT t).val x hx hh, mul_zero] at l3
  have key : Lp.val F z e K - PlainLanes.val F z e K = 0 := by
    have hal : (al : ℂ) ≠ 0 := by exact_mod_cast (by omega : al ≠ 0)
    have hS : sourceBudget + al * termNorm n + al * termNorm p < 2 ^ 40 := by
      have := Nat.mul_le_mul a2 a4
      rw [Nat.mul_add] at this
      unfold sourceBudget
      omega
    cases sw with
    | false =>
      have e1 : (0 + L.p) + al * (0 + PlainLanes.p) = (0 + L.n) + al * (0 + Lp.p) :=
          Nat.eq_of_beq_eq_true l2
      have h3 := A.bal F z e K (L ++ PlainLanes.sc al true ++ Lp.sc al false) _
        ((l1.append (Contributions.sc_ok A a2 true n1 (by omega))).append (Contributions.sc_ok A a2
            false p1 (by omega))) hS (by
          rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add] at e1
          simp only [Contributions.p_append, Contributions.n_append, (Contributions.sc_sum _ _ _).1,
              (Contributions.sc_sum _ _ _).2, Bool.cond_true, Bool.cond_false]
          omega)
      rw [Contributions.val_append, Contributions.val_append, l3, Contributions.sc_val A F z e K a2
          true n1 (by omega) n2,
        Contributions.sc_val A F z e K a2 false p1 (by omega) twoPow] at h3
      simp only [Bool.cond_true, Bool.cond_false] at h3
      refine (mul_eq_zero.1 ?_).resolve_left hal
      linear_combination -h3
    | true =>
      have e1 : (0 + L.n) + al * (0 + PlainLanes.p) = (0 + L.p) + al * (0 + Lp.p) :=
          Nat.eq_of_beq_eq_true l2
      have h3 := A.bal F z e K (L ++ PlainLanes.sc al false ++ Lp.sc al true) _
        ((l1.append (Contributions.sc_ok A a2 false n1 (by omega))).append (Contributions.sc_ok A a2
            true p1 (by omega))) hS (by
          rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add] at e1
          simp only [Contributions.p_append, Contributions.n_append, (Contributions.sc_sum _ _ _).1,
              (Contributions.sc_sum _ _ _).2, Bool.cond_true, Bool.cond_false]
          omega)
      rw [Contributions.val_append, Contributions.val_append, l3, Contributions.sc_val A F z e K a2
          false n1 (by omega) n2,
        Contributions.sc_val A F z e K a2 true p1 (by omega) twoPow] at h3
      simp only [Bool.cond_true, Bool.cond_false] at h3
      refine (mul_eq_zero.1 ?_).resolve_left hal
      linear_combination h3
  rw [p4, n4] at key
  change ((Relation.list ⟨p, n, g⟩).map _).sum = 0
  rw [Relation.list, List.map_append, List.sum_append, List.map_map, List.map_map, ← key,
      sub_eq_add_neg,
    ← neg_one_mul (List.sum _), ← List.sum_map_mul_left]
  congr 2 <;> refine List.map_congr_left fun u _ => ?_ <;> simp

/-- **An accepted row is true.** -/
theorem ucheckSource_sound (wide : Bool) (limit : Nat) : uCheckSourceSound wide limit :=
  ucheckSourceSound_of fieldArithmetic wide limit (rowSoundWithSlots fieldArithmetic wide)
    (uwalkSound fieldArithmetic limit)

end QED.FourLoop.GroupV.Path.FormC.UpperA.Wide

end
