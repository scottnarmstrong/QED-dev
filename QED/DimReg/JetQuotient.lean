/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetBound

/-!
# Tables for the total power of the numerators

The slacks of a label depend only on its powers on the face and on the sum of its powers off the
face. So one table for the total power of the numerators, that is for `N + 1` variables of which
the last one stands for all numerators, serves all sets of numerators whose exponents become
members of its list `E'` when the powers off the face are added (`Merged`). `numOk_quot` and
`lossOk_quot` are the two conditions of `JetParams.isBigO_jetJ` for the resulting table `quotQ`.
-/

@[expose] public section

open QED.DimReg.LineCont.FacetPole

namespace QED.DimReg.LineCont.JetBound

variable {N K : ℕ}

/-- The power `t` of the last variable, and `0` for the others. -/
def onLast (N t : ℕ) (c : Fin (N + 1)) : ℕ := if c = Fin.last N then t else 0

/-- The sum of the powers off the face. -/
def offSum (g : Fin N → Fin K) (r : Fin K → ℕ) : ℕ := ∑ c, if ∃ i, g i = c then 0 else r c

/-- Each exponent of `E` becomes a member of `E'` when its powers off the face are added. -/
def Merged (g : Fin N → Fin K) (E E' : List (List ℕ)) : Prop :=
  ∀ e ∈ E, ∃ e' ∈ E', (∀ i, exF (N + 1) e' (Fin.castSucc i) = exF K e (g i)) ∧
    exF (N + 1) e' (Fin.last N) = offSum g (exF K e)

open Classical in
/-- The table for all numerators from a table for their total power. -/
noncomputable def quotQ (g : Fin N → Fin K) (Q : (Fin (N + 1) → ℕ) → List ℤ → Option ℕ)
    (r : Fin K → ℕ) (v : List ℤ) : Option ℕ :=
  if ∀ i, r (g i) = 0 then Q (onLast N (∑ c, r c)) v else none

variable {U : List (List ℤ)} {w : List ℤ → ℤ} {g : Fin N → Fin K} {E E' : List (List ℕ)}
  {P : List ℤ → Option (ℕ × ℕ)} {Q : (Fin (N + 1) → ℕ) → List ℤ → Option ℕ}

theorem castSucc_off {c : Fin (N + 1)} : (∀ i : Fin N, Fin.castSucc i ≠ c) ↔ c = Fin.last N := by
  refine ⟨fun h => ?_, fun h i => h ▸ (Fin.castSucc_lt_last i).ne⟩
  by_contra hc
  exact h (c.castPred hc) (Fin.castSucc_castPred c hc)

theorem sum_onLast (t : ℕ) : ∑ c, onLast N t c = t := by
  simp [onLast]

theorem offSum_castSucc (r : Fin (N + 1) → ℕ) :
    offSum (Fin.castSucc : Fin N → Fin (N + 1)) r = r (Fin.last N) := by
  rw [offSum, Fin.sum_univ_castSucc]
  simp

theorem rowF_eq {e e' : List ℕ} (h : ∀ i, exF (N + 1) e' (Fin.castSucc i) = exF K e (g i))
    (u : List ℤ) : rowF u Fin.castSucc (exF (N + 1) e') = rowF u g (exF K e) := by
  simp only [rowF, h]

/-- **The condition on the losses** for the merged exponents gives that for all exponents. -/
theorem lossOk_quot (hE : Merged g E E') (h : LossOk U w (Fin.castSucc : Fin N → _) E') :
    LossOk U w g E := by
  intro u hu e he
  obtain ⟨e', he', h1, h2⟩ := hE e he
  have h3 := h u hu e' he'
  rw [rowF_eq h1] at h3
  change -((offSum _ _ : ℕ) * w u) ≤ _ at h3
  rwa [offSum_castSucc, h2] at h3

/-- **The table for the total power passes the checks of a table for all numerators.** -/
theorem numOk_quot (hE : Merged g E E')
    (hQ : ∀ r v p, Q r v = some p → numOk U w (Fin.castSucc : Fin N → _) E' P Q r v p)
    (r : Fin K → ℕ) (v : List ℤ) (p : ℕ) (h : quotQ g Q r v = some p) :
    numOk U w g E P (quotQ g Q) r v p := by
  classical
  rw [quotQ] at h
  split_ifs at h with hr
  have h1 := hQ _ _ _ h
  rw [numOk] at h1 ⊢
  by_cases h0 : r = 0
  · have h2 : onLast N (∑ c, r c) = 0 := by funext c; simp [onLast, h0]
    rw [ite_eq_left h0]
    rwa [ite_eq_left h2] at h1
  · obtain ⟨b, hb⟩ : ∃ b, 1 ≤ r b := by
      by_contra hc
      exact h0 (funext fun b => by
        by_contra hb
        exact hc ⟨b, Nat.one_le_iff_ne_zero.2 hb⟩)
    have hs : 1 ≤ ∑ c, r c := hb.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b))
    have h2 : onLast N (∑ c, r c) ≠ 0 := fun h => by
      have := congrFun h (Fin.last N)
      simp only [onLast, ite_true, Pi.zero_apply] at this
      omega
    rw [ite_eq_right h2] at h1
    rw [ite_eq_right h0]
    obtain ⟨b', hb', h3⟩ := h1
    obtain rfl : b' = Fin.last N := by
      by_contra hc
      simp [onLast, hc] at hb'
    have hbg : ¬ ∃ i, g i = b := fun ⟨i, hi⟩ => by
      have := hr i
      rw [hi] at this
      omega
    refine ⟨b, hb, fun e he => ?_⟩
    obtain ⟨e', he', h4, h5⟩ := hE e he
    by_cases hc : ∃ c, (∀ i, g i ≠ c) ∧ r c < exF K e c
    · exact .inr (.inl hc)
    by_cases heb : exF K e b = 0
    · exact .inl heb
    push Not at hc
    have h6 : 1 ≤ offSum g (exF K e) := by
      refine (Nat.one_le_iff_ne_zero.2 heb).trans ?_
      have := Finset.single_le_sum (f := fun c => if ∃ i, g i = c then 0 else exF K e c)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      simpa only [offSum, hbg, ite_false] using this
    have h7 : ∑ c, r c = ∑ c, rest g r (exF K e) c + offSum g (exF K e) := by
      rw [offSum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h8 : ∃ i, g i = c
      · obtain ⟨i, rfl⟩ := h8
        simp [rest, hr i]
      · have := hc c (not_exists.1 h8)
        simp only [rest, h8, ite_false]
        omega
    rcases h3 e' he' with h8 | ⟨c, h8, h9⟩ | ⟨p', hp', h8⟩
    · omega
    · obtain rfl := castSucc_off.1 h8
      simp only [onLast, ite_true] at h9
      omega
    · refine .inr (.inr ⟨p', hp', ?_⟩)
      have h9 : rest (Fin.castSucc : Fin N → _) (onLast N (∑ c, r c)) (exF (N + 1) e') =
          onLast N (∑ c, rest g r (exF K e) c) := by
        funext c
        by_cases hcl : c = Fin.last N
        · subst hcl
          have h10 : ¬ ∃ i : Fin N, Fin.castSucc i = Fin.last N :=
            fun ⟨i, hi⟩ => (Fin.castSucc_lt_last i).ne hi
          have h11 : rest (Fin.castSucc : Fin N → _) (onLast N (∑ c, r c)) (exF (N + 1) e')
              (Fin.last N) = ∑ c, r c - offSum g (exF K e) := by
            rw [rest, ite_eq_right h10, h5, onLast, ite_eq_left rfl]
          rw [h11, onLast, ite_eq_left rfl]
          omega
        · simp only [rest, onLast, hcl, ite_false, Nat.zero_sub, ite_self]
      have h10 : ∀ i, rest g r (exF K e) (g i) = 0 := fun i => by simp [rest]
      rw [quotQ, ite_eq_left h10, ← h8, h9]
      simp only [sum_onLast, rowF_eq h4]

/-- The label with the powers of the numerators added. -/
def mergeLab (g : Fin N → Fin K) (n : Fin K → ℤ) : Fin (N + 1) → ℤ :=
  Fin.snoc (fun i => n (g i)) (-(∑ c, JetParams.negPart n c : ℕ) : ℤ)

/-- The entry of a label in the table for all numerators. -/
theorem quotQ_label {n : Fin K → ℤ} (hn : ∀ i, 1 ≤ n (g i)) {p : ℕ}
    (h : Q (JetParams.negPart (mergeLab g n)) (full U w (JetParams.negPart (mergeLab g n))
      (fun i : Fin N => mergeLab g n (Fin.castSucc i)) 0) = some p) :
    quotQ g Q (JetParams.negPart n) (full U w (JetParams.negPart n) (fun i => n (g i)) 0) =
      some p := by
  have h1 : JetParams.negPart (mergeLab g n) = onLast N (∑ c, JetParams.negPart n c) := by
    funext c
    refine Fin.lastCases ?_ (fun i => ?_) c
    · simp only [JetParams.negPart, mergeLab, Fin.snoc_last, onLast, ite_true]
      omega
    · have := hn i
      simp only [JetParams.negPart, mergeLab, Fin.snoc_castSucc, onLast,
        (Fin.castSucc_lt_last i).ne, ite_false]
      omega
  have h2 : ∀ i, JetParams.negPart n (g i) = 0 := fun i => by
    have := hn i
    simp only [JetParams.negPart]
    omega
  rw [quotQ, ite_eq_left h2, ← h, h1]
  simp only [full, sum_onLast, mergeLab, Fin.snoc_castSucc]

end QED.DimReg.LineCont.JetBound
end
