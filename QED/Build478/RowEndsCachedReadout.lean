/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RowEndsWideCache
public import QED.FourLoop.GroupV.Rows.EndTest

/-! # Endpoint checks with separately verified wide multiplier values -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

noncomputable section

/-- The wide values with the slope numbers replaced by the multiplier numbers. -/
def readoutValues (U : ITree Vals) : ITree Vals :=
  U.map (Fn.map (List.map fun uv => (uv.1, uv.1)))

private theorem readoutValues_map (ms : List ℕ) (W : ITree (Fn (List (List ℕ)))) :
    readoutValues (W.map (Fn.map (valsOf ms))) = W.map (Fn.map (valsOf [])) := by
  induction W with
  | leaf f =>
    cases f
    simp [readoutValues, ITree.map, Fn.map, valsOf, List.map_map, Function.comp_def, slopeL]
  | node k l r ihl ihr =>
    change ITree.node k (readoutValues (l.map (Fn.map (valsOf ms))))
      (readoutValues (r.map (Fn.map (valsOf ms)))) = _
    rw [ihl, ihr]
    rfl

/-- The readout values from a verified cache equal the values used by the endpoint checker. -/
theorem readoutValues_eq (L : LegData) :
    readoutValues (cachedValuesOf L L.U) = L.wide.map (Fn.map (valsOf [])) :=
  readoutValues_map _ _

/-- The endpoint check on a range using given wide values. -/
def cachedEndPart (S : List Col) (L : LegData) (U : ITree Vals) (m₁ y : ℕ) (g : ℕ → ℕ)
    (B : EndBlock) (Xs : List Further) (P : ℕ → ℤ) (e : ℕ) (con : ℕ → Bool)
    (x : ℕ → ℤ) (m q n : ℕ) (pre : List ℤ → List ℤ)
    (ps : List ℕ) (a k : ℕ) : Bool :=
  bindN (Nat.mul (Nat.pow 2 L.v) (Nat.mul y m₁)) fun m' => bindN (Nat.pow 2 L.w) fun b =>
  and (and (Nat.ble L.v L.w) (Nat.blt (Nat.mul 2 m') b))
    (withFun g (Nat.succ L.D) 0 fun Y =>
      skipK a (rowsOf Xs B.w) fun R =>
        colsK pre ps (List.replicate n 0) B.T (fun j K c =>
          and (roomK B P e con m n j) (funK B P e con x m q j K fun V =>
            lowColT b m' L.pieces.2 L.D B.T Y (readoutValues U) (fun _ t _ => V.getD t []) j c))
              ((S.drop a).take k) a R)

/-- The endpoint check with verified digits and values equals the original check. -/
theorem endPart_eq_cached {S : List Col} {L : LegData} {U : ITree Vals} {m₁ y : ℕ}
    {g : ℕ → ℕ} {B : EndBlock} {Xs : List Further} {P : ℕ → ℤ}
    {e : ℕ} {con : ℕ → Bool}
    {x : ℕ → ℤ} {m q n : ℕ} {pre : List ℤ → List ℤ} {ps : List ℕ} {a k : ℕ}
    (hBase : finiteDigitBase L = true) (hU : cachedValuesOf L L.U = U) :
    endPart S L m₁ y g B Xs P e con x m q n pre ps a k =
      cachedEndPart S L U m₁ y g B Xs P e con x m q n pre ps a k := by
  unfold endPart cachedEndPart
  simp only [bindN_eq, withFun_eq, withWideT_eq]
  rw [withPieces_eq, withWide_eq, headTreeParts]
  obtain ⟨hmask, hdigits⟩ := (Bool.and_eq_true _ _).mp hBase
  change (and (and (Nat.ble L.v L.w) (Nat.blt (Nat.mul 2 (Nat.mul (Nat.pow 2 L.v)
    (Nat.mul y m₁))) (Nat.pow 2 L.w))) (and (Nat.beq (Nat.land L.pieces.2 (headLimit L))
    L.pieces.2) (and (headDigitsFit (headLimit L) L.wide) _))) = _
  have hv := readoutValues_eq L
  change readoutValues (cachedValuesOf L L.U) =
    (L.U.map (fun r => Fn.map (fun x =>
      withLogs (withPieces L.w L.σ 0 0 Prod.mk).1 r.o L.es.length x id) r)).map
        (Fn.map (valsOf [])) at hv
  rw [hmask, hdigits, ← hv, hU]
  rfl

/-- The first-leg endpoint check on a range using given wide values. -/
def cachedFinEndPart (B : Block) (S : List Col) (U : ITree Vals) (m₁ : ℕ)
    (E : EndData) (Xs : List Further) (P : ℕ → ℤ) (e : ℕ) (con : ℕ → Bool)
    (x : ℕ → ℤ)
    (M d n a k : ℕ) : Bool :=
  bindN (Nat.min d (Nat.pred n)) fun d₀ => withFun (powsRQ B.L.R B.L.Q d₀) n 0 fun ps =>
  bindN (Nat.pow B.L.Q d₀) fun q =>
  bindN (Nat.add B.L.C (Nat.mul B.L.R (Nat.pow 2 B.L.w))) fun X =>
  cachedEndPart S B.L U m₁ (Nat.pow (Nat.max (Nat.add B.L.C B.L.R) B.L.Q) B.L.D)
    (fun k => Nat.mul (Nat.pow X k) (Nat.pow B.L.Q (Nat.sub B.L.D k)))
    (B.finEnd E.den E.w E.coef) Xs P e con x (M + 0) q n id ps a k

/-- The first-leg endpoint check can use the verified wide values. -/
theorem finEndPart_eq_cached {B : Block} {S : List Col} {U : ITree Vals} {m₁ : ℕ}
    {E : EndData} {Xs : List Further} {P : ℕ → ℤ} {e : ℕ} {con : ℕ → Bool}
    {x : ℕ → ℤ}
    {M d n a k : ℕ} (hBase : finiteDigitBase B.L = true)
    (hU : cachedValuesOf B.L B.L.U = U) :
    finEndPart B S m₁ E Xs P e con x M d n a k =
      cachedFinEndPart B S U m₁ E Xs P e con x M d n a k := by
  unfold finEndPart cachedFinEndPart
  simp only [bindN_eq, withFun_eq]
  exact endPart_eq_cached hBase hU

end

end QED.FourLoop.GroupV.LegsGraded.Feed478
