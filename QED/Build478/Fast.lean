/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.LegParts
public import QED.FourLoop.GroupV.Rows.ColumnsEq

/-!
# Integer tests of the residual with stored polynomial values

The evaluated coefficients of a system depend only on its column and geometry. The wide numbers
and their slopes depend only on the polynomials of the row. The dot products omit any term whose
wide number is the common offset.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsB

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows
open QED.Quadrature.ComplexPanel (bindN bindZ)
open QED.Quadrature.Residual (test)

noncomputable section

abbrev Four := ℕ → ℕ → ℕ → ℕ → Bool
abbrev Logs := List (List ℕ × List ℕ)
abbrev Entries := List (Logs × List ℤ)

/-- Accumulate the two signs of a polynomial value before reducing their difference. -/
def evaluate (l : List ℤ) : List ℕ → ℕ → ℕ → (ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → (ℤ → Bool) → Bool)
    (fun _ p n c => c (Int.subNatNat p n))
    (fun a _ ih Y p n c => List.rec (motive := fun _ => Bool) false (fun y ys _ =>
      Int.rec (motive := fun _ => Bool)
        (fun k => ih ys (Nat.add p (Nat.mul k y)) n c)
        (fun k => ih ys p (Nat.add n (Nat.mul (Nat.succ k) y)) c) a) Y) l

/-- Pass on the integer unchanged, with its magnitude evaluated with a temporary offset. -/
def tagged (r : ℕ) (z : ℤ) (c : ℤ → Bool) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun k => bindN (Nat.add k r) fun k => c (Int.ofNat (Nat.sub k r)))
    (fun k => bindN (Nat.add k r) fun k => c (Int.negSucc (Nat.sub k r))) z

/-- Evaluate a list at the given powers. -/
def evaluateAll (r : ℕ) (Y : List ℕ) (ls : List (List ℤ)) : (List ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℤ → Bool) → Bool) (fun c => c [])
    (fun l _ ih c => evaluate l Y r r fun z => tagged r z fun v => ih fun vs => c (v :: vs)) ls

/-- Attach the values of the polynomials of the function to each entry. -/
def entries (U : ITree Vals) (Y : List ℕ) (d : ℕ) (es : List (ℕ × List (List ℤ))) :
    (Entries → Bool) → Bool :=
  List.rec (motive := fun _ => (Entries → Bool) → Bool) (fun c => c [])
    (fun e _ ih c => Fn.rec (fun _ q _ _ V => and (Nat.ble q d)
      (evaluateAll e.1 (dropL (Nat.sub d q) Y) e.2 fun zs => ih fun r => c ((V, zs) :: r)))
      (U.get e.1)) es

/-- Evaluate the two sums with a temporary offset made from the wide number. -/
def carry (u p s : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  bindN (Nat.mod u 1000000007) fun r => bindN (Nat.add p r) fun x =>
    bindN (Nat.add s r) fun y => f (Nat.sub x r) (Nat.sub y r)

/-- Add products with the indicated signs, omitting values equal to the offset. -/
def sparse (low : ℕ) (us : List ℕ) : List ℤ → ℕ → ℕ → ℕ → ℕ → Four → Bool :=
  List.rec (motive := fun _ => List ℤ → ℕ → ℕ → ℕ → ℕ → Four → Bool)
    (fun _ p n s t c => c p n s t)
    (fun u _ ih zs p n s t c => List.rec (motive := fun _ => Bool) (c p n s t) (fun z zs' _ =>
      bif Nat.beq u low then ih zs' p n s t c else
      Int.rec (motive := fun _ => Bool)
        (fun k => carry u (Nat.add p (Nat.mul u k)) (Nat.add s k) fun x y => ih zs' x n y t c)
        (fun k => carry u (Nat.add n (Nat.mul u (Nat.succ k))) (Nat.add t (Nat.succ k))
          fun x y => ih zs' p x s y c)
        z) zs) us

/-- The products of one column for one order and one power of the logarithm. -/
def total (low b t : ℕ) (r : Entries) : ℕ → ℕ → ℕ → ℕ → Four → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Four → Bool)
    (fun p n s t c => c p n s t)
    (fun e _ ih p n s t' c => sparse low (dropL b (logOf t e.1).1) e.2 p n s t'
      fun p n s t' => ih p n s t' c) r

/-- Bound one component of the residual with the sparse dot product. -/
def component (P : Par) (hs gs ls : List ℤ) (V : Logs) (r : Entries) (κ e t b : ℕ) : Bool :=
  conv (dropL b (logOf t V).2) hs 0 0 0 0 fun p₁ n₁ s₁ t₁ =>
  conv (dropL b (logOf t V).1) gs 0 0 0 0 fun p₂ n₂ s₂ t₂ =>
  conv (dropL b (logOf (Nat.succ t) V).1) ls p₂ n₂ s₂ t₂ fun p₂ n₂ s₂ t₂ =>
  total P.low b t r 0 0 0 0 fun p₃ n₃ s₃ t₃ =>
  bindN (Nat.add p₃ (Nat.mul P.low t₃)) fun p₃ => bindN (Nat.add n₃ (Nat.mul P.low s₃)) fun n₃ =>
  bindN (Nat.add (Nat.add (Nat.add p₁ (Nat.mul P.lowS t₁)) (Nat.add p₂ (Nat.mul P.low t₂)))
    (Nat.add (Nat.mul P.bp p₃) (Nat.mul P.bn n₃))) fun p =>
  bindN (Nat.add (Nat.add (Nat.add n₁ (Nat.mul P.lowS s₁)) (Nat.add n₂ (Nat.mul P.low s₂)))
    (Nat.add (Nat.mul P.bp n₃) (Nat.mul P.bn p₃))) fun n => test P.w κ P.n e p n

/-- The residual components of a function for all remaining logarithm powers. -/
def components (P : Par) (hs gs : List ℤ) (u : Vals) (r : Entries) : ℕ → Bool :=
  List.rec (fun _ => true) (fun e _ ih t => and
    (withScaled (Int.ofNat (Nat.succ t)) hs fun ls => allBelow (fun b =>
      bindN (Nat.add e.1 (at' 0 u.k b)) fun κ => component P hs gs ls u.u r κ e.2 t b) u.o)
    (ih (Nat.succ t))) P.es

/-- The degree, exponent and residual tests for a column with index j. -/
def one (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ) (U : ITree Vals) (j : ℕ)
    (c : Col) : Bool :=
  Fn.rec (fun a q k o V => bindN (Nat.add D a) fun d =>
    and (and (Nat.ble q (Nat.succ d)) (Nat.ble (Int.natAbs (Int.add s (Int.ofNat (Nat.mul P.h a))))
      s')) (bindN (Nat.sub d q) fun i =>
    evsK (dropL i Y) c.e fun E => evsK (dropL i Y) (c.e.map (T.der (Nat.sub q a))) fun F =>
    withScaled (Int.ofNat (Nat.mul T.A P.h)) E fun hs =>
    withComb (Int.mul (Int.ofNat T.A) (Int.sub (Int.add s (Int.ofNat (Nat.mul P.h a)))
      (Int.ofNat P.h))) (Int.ofNat T.B) E F fun gs =>
    entries U Y (Nat.succ d) c.ent fun r => components P hs gs ⟨a, q, k, o, V⟩ r 0)) (U.get j)

/-- Test successive columns starting at the given index. -/
def many (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ) (U : ITree Vals)
    (S : List Col) : ℕ → Bool :=
  List.rec (fun _ => true) (fun c _ ih j => and (one P T D s s' Y U j c) (ih (Nat.succ j))) S

/-- Test consecutive columns with proposed wide polynomial values and slopes. -/
def part (U : ITree Vals) (S : List Col) (L : LegData) (bp bn : ℕ) (T : Kind)
    (g : ℕ → ℕ) (j : ℕ) : Bool :=
  bindN bp fun bp => bindN bn fun bn =>
  withPieces L.w L.σ 0 0 fun _ low => withMasks L.w L.M L.T fun ms =>
  slopeK low ms low fun lowS => withFun g (Nat.succ L.D) 0 fun Y =>
    many ⟨L.w, L.n, L.h, bp, bn, low, lowS, L.es⟩ T L.D L.s L.s' Y U S j

/-- The test with proposed values for a finite leg. -/
def finite (U : ITree Vals) (S : List Col) (L : LegData) (j : ℕ) : Bool :=
  bindN (Nat.mul L.h L.R) fun r => bindN (Nat.add L.C (Nat.mul L.R (Nat.pow 2 L.w))) fun X =>
  bindN (Nat.mul r (Nat.pow 2 L.w)) fun B => part U S L B 0 ⟨L.Q, B, fun _ => derL⟩
    (fun k => Nat.mul (Nat.pow X k) (Nat.pow L.Q (Nat.sub L.D k))) j

/-- The test with proposed values for the leg extending to infinity. -/
def far (U : ITree Vals) (S : List Col) (L : LegData) (j : ℕ) : Bool :=
  bindN (Nat.mul L.R (Nat.pow 2 L.w)) fun X =>
    part U S L 0 L.h ⟨1, L.h, revL⟩
      (fun k => Nat.mul (Nat.pow X (Nat.sub L.D k)) (Nat.pow L.Q k)) j

end

end QED.FourLoop.GroupV.LegsB
