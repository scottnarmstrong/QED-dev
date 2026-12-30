/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RowEndsZeroProducts

/-! # Residual components checked by consecutive matrix-entry sums -/

@[expose] public section
namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.Quadrature.ComplexPanel (bindN bindN_eq)
open QED.Quadrature.Residual (test)
noncomputable section

/-- Check the centered sum of a list of entries at order zero. -/
def partialSumCheck (low t : ℕ) (r : ResidualEntries) (v : ℤ) : Bool :=
  sumZero true low 0 t r 0 0 0 0 fun p n s t => decide (centered low p n s t = v)

theorem partialSumCheck_value (low t : ℕ) (r : ResidualEntries) (v : ℤ) :
    partialSumCheck low t r v = decide (sumCenteredValue low 0 t r = v) := by
  unfold partialSumCheck
  rw [sumZero_value true low 0 t (fun x => decide (x = v))]
  simp only [centered, Nat.cast_zero, sub_self, mul_zero, zero_add]

/-- Check the sum over a consecutive range of entries of one order-zero column. -/
def cachedPartial (L : LegData) (U : ITree Vals) (j : ℕ) (c : Col)
    (t limit start count : ℕ) (v : ℤ) : Bool :=
  let P := finiteResidualPar L
  columnWith P (finiteResidualKind L) L.D L.s L.s' (headPowers L) U j c fun _ _ u r =>
    decide (u.o = 1) && (decide (r.length ≤ limit) &&
      partialSumCheck P.low t ((r.drop start).take count) v)

private theorem columnWith_mono {P : Par} {T : Kind} {D : ℕ} {s : ℤ} {s' : ℕ}
    {Y : List ℕ} {U : ITree Vals} {j : ℕ} {c : Col}
    {f g : List ℤ → List ℤ → Vals → ResidualEntries → Bool}
    (h : ∀ hs gs u r, f hs gs u r = true → g hs gs u r = true)
    (hf : columnWith P T D s s' Y U j c f = true) : columnWith P T D s s' Y U j c g = true := by
  have he : columnWith P T D s s' Y U j c f =
      (columnWith P T D s s' Y U j c f && columnWith P T D s s' Y U j c g) := by
    rw [← columnWith_and]
    congr 1
    funext hs gs u r
    cases hh : f hs gs u r with
    | false => rfl
    | true => rw [h hs gs u r hh]; rfl
  rw [hf] at he
  exact he.symm

private theorem sumCenteredValue_append (low b t : ℕ) (r r' : ResidualEntries) :
    sumCenteredValue low b t (r ++ r') =
      sumCenteredValue low b t r + sumCenteredValue low b t r' := by
  simp only [sumCenteredValue, List.map_append, List.sum_append]

/-- Join the checked sums over adjacent entry ranges. -/
theorem cachedPartial_join {L : LegData} {U : ITree Vals} {j t limit a n m : ℕ}
    {c : Col} {v v' : ℤ}
    (h : cachedPartial L U j c t limit a n v = true)
    (h' : cachedPartial L U j c t limit (a+n) m v' = true) :
    cachedPartial L U j c t limit a (n+m) (v+v') = true := by
  let P := finiteResidualPar L
  let f₁ := fun (_ _ : List ℤ) (u : Vals) (r : ResidualEntries) =>
    decide (u.o = 1) && (decide (r.length ≤ limit) &&
      partialSumCheck P.low t ((r.drop a).take n) v)
  let f₂ := fun (_ _ : List ℤ) (u : Vals) (r : ResidualEntries) =>
    decide (u.o = 1) && (decide (r.length ≤ limit) &&
      partialSumCheck P.low t ((r.drop (a+n)).take m) v')
  change columnWith P (finiteResidualKind L) L.D L.s L.s' (headPowers L) U j c f₁ = true at h
  change columnWith P (finiteResidualKind L) L.D L.s L.s' (headPowers L) U j c f₂ = true at h'
  have hBoth : columnWith P (finiteResidualKind L) L.D L.s L.s' (headPowers L) U j c
      (fun hs gs u r => f₁ hs gs u r && f₂ hs gs u r) = true := by
    rw [columnWith_and, h, h']
    rfl
  unfold cachedPartial
  refine columnWith_mono ?_ hBoth
  intro hs gs u r hboth
  simp only [f₁, f₂, partialSumCheck_value, Bool.and_eq_true, decide_eq_true_eq] at hboth ⊢
  obtain ⟨⟨ho, hl, hv⟩, ⟨_, _, hv'⟩⟩ := hboth
  refine ⟨ho, hl, ?_⟩
  rw [List.take_add, sumCenteredValue_append, List.drop_drop, hv, hv']

/-- Check the remaining terms of a residual component at its given matrix sum. -/
def compGiven (P : Par) (hs gs ls : List ℤ) (V : List (List ℕ × List ℕ))
    (κ e t b : ℕ) (v : ℤ) : Bool :=
  conv (dropL b (logOf t V).2) hs 0 0 0 0 fun p₁ n₁ s₁ t₁ =>
  conv (dropL b (logOf t V).1) gs 0 0 0 0 fun p₂ n₂ s₂ t₂ =>
  conv (dropL b (logOf (Nat.succ t) V).1) ls p₂ n₂ s₂ t₂ fun p₂ n₂ s₂ t₂ =>
  testSigned P.w κ P.n e (centered P.lowS p₁ n₁ s₁ t₁ + centered P.low p₂ n₂ s₂ t₂ +
    ((P.bp : ℤ) - P.bn) * v)

private theorem compT_given (P : Par) (hs gs ls : List ℤ) (V : List (List ℕ × List ℕ))
    (r : ResidualEntries) (κ e t b : ℕ) (v : ℤ)
    (hv : sumCenteredValue P.low b t r = v) :
    compT P hs gs ls V r κ e t b = compGiven P hs gs ls V κ e t b v := by
  unfold compT compGiven
  congr 1
  funext p₁ n₁ s₁ t₁
  congr 1
  funext p₀ n₀ s₀ t₀
  congr 1
  funext p₂ n₂ s₂ t₂
  simp only [bindN_eq]
  let f := fun z : ℤ => testSigned P.w κ P.n e
    (centered P.lowS p₁ n₁ s₁ t₁ + centered P.low p₂ n₂ s₂ t₂ +
      ((P.bp : ℤ) - P.bn) * z)
  let c := fun p₃ n₃ s₃ t₃ : ℕ => test P.w κ P.n e
      ((p₁ + P.lowS*t₁) + (p₂ + P.low*t₂) +
        (P.bp*(p₃+P.low*t₃) + P.bn*(n₃+P.low*s₃)))
      ((n₁ + P.lowS*s₁) + (n₂ + P.low*s₂) +
        (P.bp*(n₃+P.low*s₃) + P.bn*(p₃+P.low*t₃)))
  have hc : c = fun p n s t => f (centered P.low p n s t) := by
    funext p n s t
    unfold c
    rw [testSigned_eq]
    unfold f centered
    congr 1
    push_cast
    ring
  change sumT b t r 0 0 0 0 c = f v
  rw [hc, ← sumZero_false P.low b t, sumZero_value, hv]
  simp only [centered, Nat.cast_zero, sub_self, mul_zero, zero_add]

/-- The remaining check for a single logarithmic component. -/
def logGiven (P : Par) (hs gs : List ℤ) (u : Vals) (e : ℕ × ℕ) (t : ℕ) (v : ℤ) : Bool :=
  withScaled (Int.ofNat (Nat.succ t)) hs fun ls => allBelow (fun b =>
    bindN (Nat.add e.1 (at' 0 u.k b)) fun κ => compGiven P hs gs ls u.u κ e.2 t b v) u.o

/-- The component check agrees with the one using the given sum at order zero. -/
theorem logGiven_eq (P : Par) (hs gs : List ℤ) (u : Vals) (r : ResidualEntries)
    (e : ℕ × ℕ) (t : ℕ) (v : ℤ) (ho : u.o = 1) (hv : sumCenteredValue P.low 0 t r = v) :
    logComp P hs gs u r e t = logGiven P hs gs u e t v := by
  unfold logComp logGiven
  congr 1
  funext ls
  rw [ho]
  change (bindN (Nat.add e.1 (at' 0 u.k 0)) (fun κ => compT P hs gs ls u.u r κ e.2 t 0) && true) =
    (bindN (Nat.add e.1 (at' 0 u.k 0)) (fun κ => compGiven P hs gs ls u.u κ e.2 t 0 v) && true)
  simp only [bindN_eq, compT_given P hs gs ls u.u r _ _ _ _ _ hv]

/-- Check a single logarithmic component with the given matrix sum. -/
def cachedGiven (L : LegData) (U : ITree Vals) (j : ℕ) (c : Col) (t : ℕ) (v : ℤ) : Bool :=
  let P := finiteResidualPar L
  columnWith P (finiteResidualKind L) L.D L.s L.s' (headPowers L) U j c fun hs gs u _ =>
    ((P.es.drop t).take 1).all fun e => logGiven P hs gs u e t v

/-- The checked complete sum and remaining component check give the original log check. -/
theorem cachedPartial_sound {L : LegData} {U : ITree Vals} {j t limit : ℕ} {c : Col} {v : ℤ}
    (hp : cachedPartial L U j c t limit 0 limit v = true)
    (hg : cachedGiven L U j c t v = true) : cachedLogPart L U j c t 1 = true := by
  let P := finiteResidualPar L
  let f₁ := fun (_ _ : List ℤ) (u : Vals) (r : ResidualEntries) =>
    decide (u.o = 1) && (decide (r.length ≤ limit) &&
      partialSumCheck P.low t ((r.drop 0).take limit) v)
  let f₂ := fun (hs gs : List ℤ) (u : Vals) (_ : ResidualEntries) =>
    ((P.es.drop t).take 1).all fun e => logGiven P hs gs u e t v
  change columnWith P (finiteResidualKind L) L.D L.s L.s' (headPowers L) U j c f₁ = true at hp
  change columnWith P (finiteResidualKind L) L.D L.s L.s' (headPowers L) U j c f₂ = true at hg
  have hBoth : columnWith P (finiteResidualKind L) L.D L.s L.s' (headPowers L) U j c
      (fun hs gs u r => f₁ hs gs u r && f₂ hs gs u r) = true := by
    rw [columnWith_and, hp, hg]
    rfl
  unfold cachedLogPart
  refine columnWith_mono ?_ hBoth
  intro hs gs u r hboth
  simp only [f₁, f₂, partialSumCheck_value, Bool.and_eq_true, decide_eq_true_eq,
    List.drop_zero] at hboth
  obtain ⟨⟨ho, hl, hv⟩, hg⟩ := hboth
  rw [List.take_of_length_le hl] at hv
  change compsList P hs gs u r ((P.es.drop t).take 1) t = true
  generalize he : ((P.es.drop t).take 1) = es at hg ⊢
  have hlen : es.length ≤ 1 := he ▸ List.length_take_le 1 (P.es.drop t)
  cases es with
  | nil => rfl
  | cons e es =>
    cases es with
    | nil =>
      change (logComp P hs gs u r e t && true) = true
      rw [logGiven_eq _ _ _ _ _ _ _ _ ho hv]
      exact hg
    | cons e' es => simp at hlen

end
end QED.FourLoop.GroupV.LegsGraded.Feed478
