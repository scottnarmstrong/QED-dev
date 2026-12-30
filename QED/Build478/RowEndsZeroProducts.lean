/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RowEndsLogSlices

/-! # Omit products whose centered wide value is zero -/

@[expose] public section
namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.Quadrature.ComplexPanel (bindN bindN_eq)
open QED.Quadrature.Residual (test)
noncomputable section

/-- The signed value of four accumulators, after subtraction of the offset. -/
def centered (low p n s t : ℕ) : ℤ := (p : ℤ) - n - low * ((s : ℤ) - t)

/-- The signed sum of the products after subtraction of the common offset. -/
def convCenteredValue (low : ℕ) (us : List ℕ) (zs : List ℤ) : ℤ :=
  ((us.zip zs).map fun x => ((x.1 : ℤ) - low) * x.2).sum

/-- Accumulate products, optionally omitting the factors equal to the offset. -/
def convZero (skip : Bool) (low : ℕ) (us : List ℕ) :
    List ℤ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℤ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool)
    (fun _ p n s t c => c p n s t)
    (fun u _ ih zs p n s t c => List.rec (motive := fun _ => Bool) (c p n s t) (fun z zs' _ =>
      Bool.rec (Int.rec (motive := fun _ => Bool)
        (fun k => bindS (Nat.add p (Nat.mul u k)) fun p => bindS (Nat.add s k) fun s =>
          ih zs' p n s t c)
        (fun k => bindS (Nat.add n (Nat.mul u (Nat.succ k))) fun n =>
          bindS (Nat.add t (Nat.succ k)) fun t => ih zs' p n s t c) z)
        (ih zs' p n s t c) (skip && Nat.beq u low)) zs) us

private theorem convZero_false (low : ℕ) (c : ℕ → ℕ → ℕ → ℕ → Bool) :
    ∀ (us : List ℕ) (zs : List ℤ) (p n s t : ℕ),
      convZero false low us zs p n s t c = convT us zs p n s t c
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | u :: us, .ofNat k :: zs, p, n, s, t => by
    change bindS (p + u*k) (fun p => bindS (s+k) fun s =>
      convZero false low us zs p n s t c) =
      bindS (p + u*k) (fun p => bindS (s+k) fun s => convT us zs p n s t c)
    simp only [bindS_eq, convZero_false]
  | u :: us, .negSucc k :: zs, p, n, s, t => by
    change bindS (n + u*(k+1)) (fun n => bindS (t+(k+1)) fun t =>
      convZero false low us zs p n s t c) =
      bindS (n + u*(k+1)) (fun n => bindS (t+(k+1)) fun t => convT us zs p n s t c)
    simp only [bindS_eq, convZero_false]

private theorem convZero_value (skip : Bool) (low : ℕ) (f : ℤ → Bool) :
    ∀ (us : List ℕ) (zs : List ℤ) (p n s t : ℕ),
      convZero skip low us zs p n s t (fun p n s t => f (centered low p n s t)) =
      f (centered low p n s t + convCenteredValue low us zs)
  | [], _, _, _, _, _ => by simp [convZero, convCenteredValue]
  | _ :: _, [], _, _, _, _ => by simp [convZero, convCenteredValue]
  | u :: us, .ofNat k :: zs, p, n, s, t => by
    change Bool.rec (motive := fun _ => Bool) (bindS (p + u*k) (fun p => bindS (s+k) fun s =>
      convZero skip low us zs p n s t (fun p n s t => f (centered low p n s t))))
      (convZero skip low us zs p n s t (fun p n s t => f (centered low p n s t)))
      (skip && Nat.beq u low) = _
    cases h : skip && Nat.beq u low with
    | false =>
      simp only [bindS_eq, convZero_value]
      congr 1
      simp only [centered, convCenteredValue, List.zip_cons_cons, List.map_cons, List.sum_cons,
        Int.ofNat_eq_natCast]
      push_cast
      ring
    | true =>
      have he : u = low := Nat.eq_of_beq_eq_true ((Bool.and_eq_true _ _).mp h).2
      subst u
      simp only [convZero_value, convCenteredValue, List.zip_cons_cons,
        List.map_cons, List.sum_cons, sub_self, zero_mul, zero_add]
  | u :: us, .negSucc k :: zs, p, n, s, t => by
    change Bool.rec (motive := fun _ => Bool)
      (bindS (n + u*(k+1)) (fun n => bindS (t+(k+1)) fun t =>
      convZero skip low us zs p n s t (fun p n s t => f (centered low p n s t))))
      (convZero skip low us zs p n s t (fun p n s t => f (centered low p n s t)))
      (skip && Nat.beq u low) = _
    cases h : skip && Nat.beq u low with
    | false =>
      simp only [bindS_eq, convZero_value]
      congr 1
      simp only [centered, convCenteredValue, List.zip_cons_cons, List.map_cons, List.sum_cons,
        Int.negSucc_eq]
      push_cast
      ring
    | true =>
      have he : u = low := Nat.eq_of_beq_eq_true ((Bool.and_eq_true _ _).mp h).2
      subst u
      simp only [convZero_value, convCenteredValue, List.zip_cons_cons,
        List.map_cons, List.sum_cons, sub_self, zero_mul, zero_add]

/-- The sum of centered matrix products. -/
def sumCenteredValue (low b t : ℕ) (r : ResidualEntries) : ℤ :=
  (r.map fun e => convCenteredValue low (dropL b (logOf t e.1).1) e.2).sum

/-- Accumulate the matrix products, optionally omitting the centered zeros. -/
def sumZero (skip : Bool) (low b t : ℕ) (r : ResidualEntries) :
    ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool)
    (fun p n s t c => c p n s t)
    (fun e _ ih p n s t' c => convZero skip low (dropL b (logOf t e.1).1) e.2 p n s t'
      fun p n s t' => ih p n s t' c) r

theorem sumZero_false (low b t : ℕ) (c : ℕ → ℕ → ℕ → ℕ → Bool) :
    ∀ (r : ResidualEntries) (p n s t' : ℕ),
      sumZero false low b t r p n s t' c = sumT b t r p n s t' c
  | [], _, _, _, _ => rfl
  | e :: r, p, n, s, t' => by
    change convZero false low (dropL b (logOf t e.1).1) e.2 p n s t' (fun p n s t' =>
      sumZero false low b t r p n s t' c) =
      convT (dropL b (logOf t e.1).1) e.2 p n s t' (fun p n s t' => sumT b t r p n s t' c)
    rw [convZero_false]
    congr 1

theorem sumZero_value (skip : Bool) (low b t : ℕ) (f : ℤ → Bool) :
    ∀ (r : ResidualEntries) (p n s t' : ℕ),
      sumZero skip low b t r p n s t' (fun p n s t' => f (centered low p n s t')) =
        f (centered low p n s t' + sumCenteredValue low b t r)
  | [], _, _, _, _ => by simp [sumZero, sumCenteredValue]
  | e :: r, p, n, s, t' => by
    change convZero skip low (dropL b (logOf t e.1).1) e.2 p n s t' (fun p n s t' =>
      sumZero skip low b t r p n s t' (fun p n s t' => f (centered low p n s t'))) = _
    simp only [sumZero_value]
    have he := convZero_value skip low (fun x => f (x + sumCenteredValue low b t r))
      (dropL b (logOf t e.1).1) e.2 p n s t'
    rw [he]
    simp only [sumCenteredValue, List.map_cons, List.sum_cons, add_assoc]

/-- A residual test depends only on the signed difference of its two arguments. -/
theorem test_diff (w q n e p p' a a' : ℕ) (h : (p : ℤ) - p' = (a : ℤ) - a') :
    test w q n e p p' = test w q n e a a' := by
  unfold test
  let E := Nat.mul (Nat.pow 2 e) (Nat.shiftLeft (QED.Quadrature.Residual.ones w n) (Nat.mul w q))
  have h₁ : Nat.ble p' (Nat.add p E) = Nat.ble a' (Nat.add a E) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.ble_eq]
    change p' ≤ p + E ↔ a' ≤ a + E
    omega
  have h₂ : Nat.sub (Nat.add p E) p' = Nat.sub (Nat.add a E) a' := by
    change p + E - p' = a + E - a'
    omega
  change (_ && Nat.beq (Nat.land (Nat.sub (Nat.add p E) p') _) (Nat.sub (Nat.add p E) p')) =
    (_ && Nat.beq (Nat.land (Nat.sub (Nat.add a E) a') _) (Nat.sub (Nat.add a E) a'))
  rw [h₁, h₂]

/-- The residual check at a signed packed value. -/
def testSigned (w q n e : ℕ) (v : ℤ) : Bool :=
  test w q n e v.toNat (-v).toNat

theorem testSigned_eq (w q n e p p' : ℕ) :
    test w q n e p p' = testSigned w q n e ((p : ℤ) - p') := by
  apply test_diff
  exact (Int.toNat_sub_toNat_neg ((p : ℤ) - p')).symm

/-- Check a component, omitting centered zero products from the matrix sum. -/
def compZero (P : Par) (hs gs ls : List ℤ) (V : List (List ℕ × List ℕ))
    (r : ResidualEntries) (κ e t b : ℕ) : Bool :=
  conv (dropL b (logOf t V).2) hs 0 0 0 0 fun p₁ n₁ s₁ t₁ =>
  conv (dropL b (logOf t V).1) gs 0 0 0 0 fun p₂ n₂ s₂ t₂ =>
  conv (dropL b (logOf (Nat.succ t) V).1) ls p₂ n₂ s₂ t₂ fun p₂ n₂ s₂ t₂ =>
  sumZero true P.low b t r 0 0 0 0 fun p₃ n₃ s₃ t₃ =>
  bindN (Nat.add p₃ (Nat.mul P.low t₃)) fun p₃ => bindN (Nat.add n₃ (Nat.mul P.low s₃)) fun n₃ =>
  bindN (Nat.add (Nat.add (Nat.add p₁ (Nat.mul P.lowS t₁)) (Nat.add p₂ (Nat.mul P.low t₂)))
    (Nat.add (Nat.mul P.bp p₃) (Nat.mul P.bn n₃))) fun p =>
  bindN (Nat.add (Nat.add (Nat.add n₁ (Nat.mul P.lowS s₁)) (Nat.add n₂ (Nat.mul P.low s₂)))
    (Nat.add (Nat.mul P.bp n₃) (Nat.mul P.bn p₃))) fun n => test P.w κ P.n e p n

private theorem compZero_eq (P : Par) (hs gs ls : List ℤ) (V : List (List ℕ × List ℕ))
    (r : ResidualEntries) (κ e t b : ℕ) :
    compZero P hs gs ls V r κ e t b = compT P hs gs ls V r κ e t b := by
  unfold compZero compT
  congr 1
  funext p₁ n₁ s₁ t₁
  congr 1
  funext p₀ n₀ s₀ t₀
  congr 1
  funext p₂ n₂ s₂ t₂
  simp only [bindN_eq]
  let f := fun z : ℤ => testSigned P.w κ P.n e
    (centered P.lowS p₁ n₁ s₁ t₁ + centered P.low p₂ n₂ s₂ t₂ + ((P.bp : ℤ) - P.bn) * z)
  have h (p₃ n₃ s₃ t₃ : ℕ) : test P.w κ P.n e
      ((p₁ + P.lowS*t₁) + (p₂ + P.low*t₂) +
        (P.bp*(p₃+P.low*t₃) + P.bn*(n₃+P.low*s₃)))
      ((n₁ + P.lowS*s₁) + (n₂ + P.low*s₂) +
        (P.bp*(n₃+P.low*s₃) + P.bn*(p₃+P.low*t₃))) = f (centered P.low p₃ n₃ s₃ t₃) := by
    rw [testSigned_eq]
    unfold f centered
    congr 1
    push_cast
    ring
  let c := fun p₃ n₃ s₃ t₃ : ℕ => test P.w κ P.n e
      ((p₁ + P.lowS*t₁) + (p₂ + P.low*t₂) +
        (P.bp*(p₃+P.low*t₃) + P.bn*(n₃+P.low*s₃)))
      ((n₁ + P.lowS*s₁) + (n₂ + P.low*s₂) +
        (P.bp*(n₃+P.low*s₃) + P.bn*(p₃+P.low*t₃)))
  change sumZero true P.low b t r 0 0 0 0 c = sumT b t r 0 0 0 0 c
  have hc : c = fun p n s t => f (centered P.low p n s t) := by
    funext p n s t
    exact h p n s t
  rw [hc]
  rw [← sumZero_false P.low b t]
  rw [sumZero_value, sumZero_value]

/-- Check a logarithmic range with centered zero products omitted. -/
def cachedZeroLogPart (L : LegData) (U : ITree Vals) (j : ℕ) (c : Col) (start count : ℕ) : Bool :=
  let P := finiteResidualPar L
  columnWith P (finiteResidualKind L) L.D L.s L.s' (headPowers L) U j c fun hs gs u r =>
    List.rec (fun _ => true) (fun e _ ih t => and
      (withScaled (Int.ofNat (Nat.succ t)) hs fun ls => allBelow (fun b =>
        bindN (Nat.add e.1 (at' 0 u.k b)) fun κ => compZero P hs gs ls u.u r κ e.2 t b) u.o)
      (ih (Nat.succ t))) ((P.es.drop start).take count) start

/-- The test with centered zero products omitted equals the original range test. -/
theorem cachedZeroLogPart_eq (L : LegData) (U : ITree Vals) (j : ℕ) (c : Col) (start count : ℕ) :
    cachedZeroLogPart L U j c start count = cachedLogPart L U j c start count := by
  unfold cachedZeroLogPart cachedLogPart compsList logComp
  simp only [compZero_eq]


/-- Check consecutive columns with centered zero products omitted. -/
def cachedZeroLogColumnsPart (L : LegData) (U : ITree Vals) (S : List Col)
    (a start count : ℕ) : Bool :=
  List.rec (fun _ => true) (fun c _ ih j => and
    (cachedZeroLogPart L U j c start count) (ih (Nat.succ j))) S a

/-- Omitting centered zero products leaves every logarithmic range check unchanged. -/
theorem cachedZeroLogColumnsPart_eq (L : LegData) (U : ITree Vals) (S : List Col)
    (a start count : ℕ) :
    cachedZeroLogColumnsPart L U S a start count = cachedLogColumnsPart L U S a start count := by
  unfold cachedZeroLogColumnsPart cachedLogColumnsPart
  simp only [cachedZeroLogPart_eq]

end
end QED.FourLoop.GroupV.LegsGraded.Feed478
