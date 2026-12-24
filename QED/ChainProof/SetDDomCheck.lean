/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomRun
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Soundness of the cancellation check

If `domCheck` accepts a list of numerator terms, the corresponding word in the letters, applied
to `1`, lies in the span of the monomials accepted by the margin estimate.
-/

public section

open MvPolynomial
open QED.Algebra.IBPCert (Poly intIsZero eq_zero_of_intIsZero)

namespace QED.ChainProof.SetDModel

/-! ### Checked products -/

private theorem mulO_sound {m p r : DomPoly} (h : domMulO m p = some r) :
    domToPoly r = domToPoly m * domToPoly p := by
  unfold domMulO at h
  cases hv : domValid m && domValid p <;> rw [hv] at h
  · exact absurd h (by simp)
  · rw [Bool.and_eq_true] at hv
    rw [← Option.some.inj h]
    exact domToPoly_mul hv.1 hv.2

private theorem powO_sound {q : DomPoly} : ∀ {n : ℕ} {p r : DomPoly}, domPowO q n p = some r →
    domToPoly r = domToPoly q ^ n * domToPoly p
  | 0, p, r, h => by rw [← Option.some.inj h, pow_zero, one_mul]
  | n + 1, p, r, h => by
    rw [domPowO] at h
    cases h1 : domPowO q n p with
    | none => rw [h1] at h; exact absurd h (by simp)
    | some a =>
      rw [h1] at h
      rw [mulO_sound h, powO_sound h1, pow_succ', mul_assoc]

theorem domPowersO_sound : ∀ {l : List (DomPoly × ℕ)} {p r : DomPoly},
    domPowersO l p = some r →
      domToPoly r = (l.map fun a => domToPoly a.1 ^ a.2).prod * domToPoly p
  | [], p, r, h => by rw [← Option.some.inj h]; simp
  | a :: l, p, r, h => by
    rw [domPowersO] at h
    cases h1 : domPowersO l p with
    | none => rw [h1] at h; exact absurd h (by simp)
    | some b =>
      rw [h1] at h
      rw [powO_sound h, domPowersO_sound h1, List.map_cons, List.prod_cons, mul_assoc]

theorem domAllO_sound {α : Type*} {f : α → Option DomPoly} {g : α → DomRing} :
    ∀ {l : List α} {r : List DomPoly}, domAllO (l.map f) = some r →
      (∀ a ∈ l, ∀ q, f a = some q → domToPoly q = g a) →
      (r.map domToPoly).sum = (l.map g).sum
  | [], r, h, _ => by rw [← Option.some.inj h]; simp
  | a :: l, r, h, hg => by
    rw [List.map_cons] at h
    cases h1 : f a with
    | none => rw [h1] at h; exact absurd h (by simp [domAllO])
    | some q =>
      rw [h1, domAllO] at h
      cases h2 : domAllO (l.map f) with
      | none => rw [h2] at h; exact absurd h (by simp)
      | some b =>
        rw [h2] at h
        rw [← Option.some.inj h, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          hg a List.mem_cons_self q h1,
          domAllO_sound h2 fun a ha => hg a (List.mem_cons_of_mem _ ha)]

/-! ### Accepted monomials -/

private theorem safe_sound {r m : ℕ} (h : domSafe r m = true) : DomSafe r (domExps m) := by
  simp only [domSafe, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  simp only [DomSafe, domExps]
  rcases h with h | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  · exact .inl h
  · exact .inr ⟨h1, h2, h3, h4, h5⟩

private theorem keep_sound (r : ℕ) : ∀ p : DomPoly,
    ∃ g ∈ domGood r, domToPoly p = domToPoly (domKeep r p) + g
  | [] => ⟨0, zero_mem _, by simp [domKeep]⟩
  | s :: p => by
    obtain ⟨g, hg, he⟩ := keep_sound r p
    cases hs : domSafe r s.1
    · refine ⟨g, hg, ?_⟩
      have : domKeep r (s :: p) = s :: domKeep r p := by simp [domKeep, hs]
      rw [this, domToPoly_cons, domToPoly_cons, he, add_assoc]
    · refine ⟨C s.2 * domMono s.1 + g, add_mem ?_ hg, ?_⟩
      · rw [← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (domPower_mem_good (safe_sound hs))
      · have : domKeep r (s :: p) = domKeep r p := by simp [domKeep, hs]
        rw [this, domToPoly_cons, he]
        ring

private theorem weight_eq (m : ℕ) :
    ∑ k, domExps m k * domLetterWeight k = domWeight m := by
  rw [Fin.sum_univ_def, show List.finRange 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, domLetterWeight,
    Matrix.cons_val, domWeight, domExps]
  change _ = (domDigit 3 m + domDigit 4 m) + 2 * (((domDigit 0 m + domDigit 1 m) +
    (domDigit 2 m + domDigit 5 m)) + (domDigit 6 m + domDigit 7 m))
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  change domDigit 0 m * 2 + (domDigit 1 m * 2 + (domDigit 2 m * 2 + (domDigit 3 m * 1 +
    (domDigit 4 m * 1 + (domDigit 5 m * 2 + (domDigit 6 m * 2 + (domDigit 7 m * 2 +
    (domDigit 8 m * 0 + (domDigit 9 m * 0 + (domDigit 10 m * 0 + 0)))))))))) = _
  ring

private theorem weight_le : ∀ {l : DomPoly} {s : ℕ × ℤ}, s ∈ l → domWeight s.1 ≤ domMaxWeight l
  | a :: l, s, h => by
    change _ ≤ max (domWeight a.1) (domMaxWeight l)
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (weight_le h).trans (le_max_right _ _)

private theorem word_cons (s : ℕ × ℤ) (l : DomPoly) (P : DomRing) :
    domWord (domToPoly (s :: l)) P =
      s.2 • domWord (domMono s.1) P + domWord (domToPoly l) P := by
  rw [domToPoly_cons, map_add, ← smul_eq_C_mul, map_smul]
  rfl

private theorem avoid_mem {ks : List ℕ} {l : DomPoly} (h : domAvoid ks l = true) {s : ℕ × ℤ}
    (hs : s ∈ l) {k : ℕ} (hk : k ∈ ks) : domDigit k s.1 = 0 :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h s hs) k hk)

private theorem word_good {l : DomPoly} {P : DomRing} (h8 : ∀ s ∈ l, domDigit 8 s.1 = 0)
    {r : ℕ} (hr : ∀ s ∈ l, domWeight s.1 ≤ r) (hP : P ∈ domGood r) :
    domWord (domToPoly l) P ∈ domGood 0 := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [word_cons]
    refine add_mem (Submodule.smul_mem _ _ ?_)
      (ih (fun a ha => h8 a (List.mem_cons_of_mem _ ha))
        fun a ha => hr a (List.mem_cons_of_mem _ ha))
    refine domWord_mem_good (n := domExps s.1) (h8 s List.mem_cons_self) ?_
    rw [weight_eq]
    exact domGood_mono (hr s List.mem_cons_self) hP

private theorem prune_sound (l p : DomPoly) : ∃ g ∈ domGood 0,
    domWord (domToPoly l) (domToPoly p) = domWord (domToPoly l) (domToPoly (domPrune l p)) + g := by
  unfold domPrune
  cases h : domAvoid [8] l
  · exact ⟨0, zero_mem _, by simp⟩
  · obtain ⟨g, hg, he⟩ := keep_sound (domMaxWeight l) p
    refine ⟨domWord (domToPoly l) g, word_good (fun s hs => avoid_mem h hs (by simp))
      (fun s hs => weight_le hs) hg, ?_⟩
    rw [he, map_add]
    rfl

/-! ### The leaves -/

private theorem plain_letter {k : Fin 11} (hk : domSlope k = 0) (P : DomRing) :
    domLetter k P = domMult k * P := by
  rw [domLetter_apply, domDeriv_eq_zero hk]
  exact add_zero _

private theorem plain_pow {k : Fin 11} (hk : domSlope k = 0) (n : ℕ) (P : DomRing) :
    (domLetter k ^ n) P = domMult k ^ n * P := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, plain_letter hk, pow_succ', mul_assoc]

private theorem word_plain {e : Fin 11 → ℕ} (h5 : e 5 = 0) (h6 : e 6 = 0) (h7 : e 7 = 0)
    (h8 : e 8 = 0) (P : DomRing) : domWord (domPower e) P =
      domMult 0 ^ e 0 * (domMult 1 ^ e 1 * (domMult 2 ^ e 2 * (domMult 3 ^ e 3 *
        (domMult 4 ^ e 4 * (domMult 9 ^ e 9 * (domMult 10 ^ e 10 * P)))))) := by
  have hp : domPower e = X 0 ^ e 0 * (X 1 ^ e 1 * (X 2 ^ e 2 * (X 3 ^ e 3 * (X 4 ^ e 4 *
      (X 9 ^ e 9 * X 10 ^ e 10))))) := by
    rw [domPower, Fin.prod_univ_def, show List.finRange 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
      from rfl]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h5, h6, h7, h8,
      pow_zero, one_mul, mul_one]
  rw [hp]
  simp only [map_mul, map_pow, domWord_X, Module.End.mul_apply]
  rw [plain_pow (k := 10) rfl, plain_pow (k := 9) rfl, plain_pow (k := 4) rfl,
    plain_pow (k := 3) rfl, plain_pow (k := 2) rfl, plain_pow (k := 1) rfl,
    plain_pow (k := 0) rfl]

private theorem var_toPoly (k : Fin 11) : domToPoly [(domVar k, 1)] = X k := by
  rw [domToPoly_cons, domMono_var, domToPoly_nil, C_1, one_mul, add_zero]

theorem domMono_zero : domMono 0 = 1 := by
  rw [domMono_eq_power, show domExps 0 = 0 from ?_, domPower_zero]
  funext k
  rw [domExps, domDigit_eq, Nat.zero_div]
  rfl

private theorem outer_sound {s : ℕ × ℤ} (h : ∀ k ∈ [5, 6, 7, 8], domDigit k s.1 = 0)
    {q : DomPoly} (hq : domOuter s = some q) (P : DomRing) :
    domToPoly q * P = s.2 • domWord (domMono s.1) P := by
  have h0 := domPowersO_sound hq
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at h0
  have d0 := domToPoly_den 0 (by decide)
  have d1 := domToPoly_den 1 (by decide)
  have d2 := domToPoly_den 2 (by decide)
  have d3 := domToPoly_den 3 (by decide)
  have d4 := domToPoly_den 4 (by decide)
  have d9 : domToPoly [(domVar 9, 1)] = domMult 9 := var_toPoly 9
  have d10 : domToPoly [(domVar 10, 1)] = domMult 10 := var_toPoly 10
  change domToPoly (domDen 0) = _ at d0
  change domToPoly (domDen 1) = _ at d1
  change domToPoly (domDen 2) = _ at d2
  change domToPoly (domDen 3) = _ at d3
  change domToPoly (domDen 4) = _ at d4
  rw [h0, d0, d1, d2, d3, d4, d9, d10, domToPoly_cons, domMono_zero, domToPoly_nil,
    domMono_eq_power, word_plain (h 5 (by simp)) (h 6 (by simp)) (h 7 (by simp)) (h 8 (by simp)),
    smul_eq_C_mul]
  change _ = C s.2 * (domMult 0 ^ domDigit 0 s.1 * (domMult 1 ^ domDigit 1 s.1 *
    (domMult 2 ^ domDigit 2 s.1 * (domMult 3 ^ domDigit 3 s.1 * (domMult 4 ^ domDigit 4 s.1 *
      (domMult 9 ^ domDigit 9 s.1 * (domMult 10 ^ domDigit 10 s.1 * P)))))))
  ring

private theorem word_sum (l : DomPoly) (P : DomRing) : domWord (domToPoly l) P =
    (l.map fun s => s.2 • domWord (domMono s.1) P).sum := by
  induction l with
  | nil => simp
  | cons s l ih => rw [word_cons, ih, List.map_cons, List.sum_cons]

private theorem product_sound {p : DomPoly} (hp : domValid p = true) :
    ∀ {r : DomPoly}, domValid r = true → ∃ g ∈ domGood 0,
      domToPoly r * domToPoly p =
        ((r.map fun t => domKeep 0 (domShift t p)).map domToPoly).sum + g
  | [], _ => ⟨0, zero_mem _, by simp⟩
  | t :: r, h => by
    simp only [domValid, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨g, hg, he⟩ := product_sound hp (r := r) h.2
    obtain ⟨g', hg', he'⟩ := keep_sound 0 (domShift t p)
    refine ⟨g' + g, add_mem hg' hg, ?_⟩
    rw [domToPoly_cons, add_mul, he, ← domToPoly_shift h.1 hp, he', List.map_cons, List.map_cons,
      List.sum_cons]
    abel

private theorem leaf_sound {p l acc r : DomPoly} (hp : domValid p = true)
    (h : domLeaf p l acc = some r) : ∃ g ∈ domGood 0,
      domWord (domToPoly l) (domToPoly p) + domToPoly acc = domToPoly r + g := by
  unfold domLeaf at h
  cases ha : domAvoid [5, 6, 7, 8] l <;> rw [ha] at h
  · exact absurd h (by simp)
  rw [Bool.cond_true] at h
  cases h1 : domAllO (l.map domOuter) with
  | none => rw [h1] at h; exact absurd h (by simp)
  | some b =>
    rw [h1] at h
    dsimp only at h
    cases hv : domValid (domSum 40 b) <;> rw [hv] at h
    · exact absurd h (by simp)
    rw [Bool.cond_true] at h
    have hb : domToPoly (domSum 40 b) * domToPoly p = domWord (domToPoly l) (domToPoly p) := by
      have key : ∀ (l : DomPoly) (b : List DomPoly), domAvoid [5, 6, 7, 8] l = true →
          domAllO (l.map domOuter) = some b →
          (b.map domToPoly).sum * domToPoly p =
            (l.map fun s => s.2 • domWord (domMono s.1) (domToPoly p)).sum := by
        intro l
        induction l with
        | nil => intro b _ hb; rw [← Option.some.inj hb]; simp
        | cons s l ih =>
          intro b ha hb
          rw [List.map_cons] at hb
          have ha' : domAvoid [5, 6, 7, 8] l = true := by
            rw [domAvoid, List.all_cons, Bool.and_eq_true] at ha
            exact ha.2
          cases h1 : domOuter s with
          | none => rw [h1] at hb; exact absurd hb (by simp [domAllO])
          | some q =>
            rw [h1, domAllO] at hb
            cases h2 : domAllO (l.map domOuter) with
            | none => rw [h2] at hb; exact absurd hb (by simp)
            | some c =>
              rw [h2] at hb
              rw [← Option.some.inj hb, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                add_mul, ih c ha' h2,
                outer_sound (fun k hk => avoid_mem ha List.mem_cons_self hk) h1]
      rw [domToPoly_sum, word_sum]
      exact key l b ha h1
    obtain ⟨g, hg, he⟩ := product_sound hp hv
    refine ⟨g, hg, ?_⟩
    rw [← Option.some.inj h, domToPoly_add, domToPoly_sum, ← hb, he]
    abel

/-! ### The tree of words -/

private theorem split_sound {k : Fin 11} {ks : List ℕ} (hk : (k : ℕ) ∈ ks) :
    ∀ {l : DomPoly}, (∀ s ∈ l, domDigit k s.1 ≠ 0 → domSmall (Nat.sub s.1 (domVar k)) = true) →
      domToPoly l = domToPoly (domRest k l) + domToPoly (domPeel k l) * X k
  | [], _ => by simp [domRest, domPeel]
  | s :: l, h => by
    have ih := split_sound hk (l := l) fun s hs => h s (List.mem_cons_of_mem _ hs)
    by_cases h0 : domDigit k s.1 = 0
    · have h1 : domRest k (s :: l) = s :: domRest k l := by simp [domRest, h0]
      have h2 : domPeel k (s :: l) = domPeel k l := by simp [domPeel, h0]
      rw [h1, h2, domToPoly_cons, domToPoly_cons, ih, add_assoc]
    · have h1 : domRest k (s :: l) = domRest k l := by simp [domRest, h0]
      have hb : Nat.beq (domDigit k s.1) 0 = false := by
        cases hc : Nat.beq (domDigit k s.1) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hc) h0
      have h2 : domPeel k (s :: l) = (Nat.sub s.1 (domVar k), s.2) :: domPeel k l := by
        simp only [domPeel, List.filterMap_cons, hb, Bool.cond_false]
      rw [h1, h2, domToPoly_cons, domToPoly_cons, ih, domMono_sub h0 (h s List.mem_cons_self h0)]
      ring

private theorem lowOk_mem {ks : List ℕ} {p : DomPoly} (h : domLowOk ks p = true) {s : ℕ × ℤ}
    (hs : s ∈ p) {k : ℕ} (hk : k ∈ ks) (h0 : domDigit k s.1 ≠ 0) :
    domSmall (Nat.sub s.1 (domVar k)) = true := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h s hs) k hk
  rw [Bool.or_eq_true] at this
  exact this.resolve_left fun hc => h0 (Nat.eq_of_beq_eq_true hc)

/-- Soundness of the traversal. -/
theorem domRun_sound : ∀ (n : ℕ) (ks : List ℕ) (p l acc r : DomPoly),
    domRun n ks p l acc = some r → ∃ g ∈ domGood 0,
      domWord (domToPoly l) (domToPoly p) + domToPoly acc = domToPoly r + g
  | 0, _, _, _, _, _, h => absurd h (by simp [domRun])
  | n + 1, ks, p, l, acc, r, h => by
    rw [domRun.eq_def] at h
    dsimp only at h
    cases hl : l.isEmpty <;> rw [hl] at h
    swap
    · rw [List.isEmpty_iff.mp hl, ← Option.some.inj h]
      exact ⟨0, zero_mem _, by simp⟩
    rw [Bool.cond_false] at h
    obtain ⟨p', hp', g₁, hg₁, he₁⟩ : ∃ p', p' = (bif Nat.beq ks.length 4 then p else
        domPrune l p) ∧ ∃ g ∈ domGood 0, domWord (domToPoly l) (domToPoly p) =
          domWord (domToPoly l) (domToPoly p') + g := by
      refine ⟨_, rfl, ?_⟩
      cases Nat.beq ks.length 4
      · exact prune_sound l p
      · exact ⟨0, zero_mem _, by simp⟩
    rw [← hp'] at h
    suffices hs : ∃ g ∈ domGood 0,
        domWord (domToPoly l) (domToPoly p') + domToPoly acc = domToPoly r + g by
      obtain ⟨g, hg, he⟩ := hs
      refine ⟨g + g₁, add_mem hg hg₁, ?_⟩
      rw [he₁, add_right_comm, he, add_assoc]
    clear he₁ hp'
    cases hq : p'.isEmpty <;> rw [hq] at h
    swap
    · rw [List.isEmpty_iff.mp hq, ← Option.some.inj h]
      exact ⟨0, zero_mem _, by simp⟩
    rw [Bool.cond_false] at h
    cases hc : (domValid p' && (domValid l && (domLowOk [6, 7, 8] p' &&
      domLowOk [5, 6, 7, 8] l))) <;> rw [hc] at h
    · exact absurd h (by simp)
    rw [Bool.cond_true] at h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hvp, -, hlp, hll⟩ := hc
    cases ks with
    | nil => exact leaf_sound hvp h
    | cons k ks =>
      dsimp only at h
      cases hk : (Nat.ble 5 k && Nat.ble k 8) <;> rw [hk] at h
      · exact absurd h (by simp)
      rw [Bool.cond_true] at h
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hk
      cases h1 : domRun n ks p' (domRest k l) acc with
      | none => rw [h1] at h; exact absurd h (by simp)
      | some b =>
        rw [h1] at h
        dsimp only at h
        obtain ⟨g₂, hg₂, he₂⟩ := domRun_sound n ks _ _ _ _ h1
        obtain ⟨g₃, hg₃, he₃⟩ := domRun_sound n (k :: ks) _ _ _ _ h
        obtain ⟨j, rfl⟩ : ∃ j : Fin 11, (j : ℕ) = k := ⟨⟨k, by omega⟩, rfl⟩
        have hj : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by
          have : (j : ℕ) = 5 ∨ (j : ℕ) = 6 ∨ (j : ℕ) = 7 ∨ (j : ℕ) = 8 := by omega
          rcases this with h | h | h | h
          · exact .inl (Fin.ext h)
          · exact .inr (.inl (Fin.ext h))
          · exact .inr (.inr (.inl (Fin.ext h)))
          · exact .inr (.inr (.inr (Fin.ext h)))
        have hmem : (j : ℕ) ∈ [5, 6, 7, 8] := by
          rcases hj with rfl | rfl | rfl | rfl <;> decide
        refine ⟨g₂ + g₃, add_mem hg₂ hg₃, ?_⟩
        rw [split_sound hmem fun s hs h0 => lowOk_mem hll hs hmem h0, map_add, map_mul,
          domWord_X, LinearMap.add_apply, Module.End.mul_apply, ← domToPoly_op hj hvp hlp]
        rw [← eq_sub_iff_add_eq] at he₂ he₃
        rw [he₂, he₃]
        abel

end QED.ChainProof.SetDModel
