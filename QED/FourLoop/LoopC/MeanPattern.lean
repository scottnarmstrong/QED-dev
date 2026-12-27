/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.MeanGain
public import QED.FourLoop.LoopC.MeanCerts

/-!
# Group IV(c): the powers of the nine momenta in each product

* `cls`: the momentum of a factor of the open line; `Raw`, `rawOf`: how often each of the momenta
  `k₁, k₃, k₃ - k₁, r, k₁ + r, k₃ + r` occurs in the numerator and in the lines of a product;
* `Raw.s`, `Raw.a`, `Raw.u`, `Raw.sizes`: the powers for small and for large momenta;
* `families`: the choices of small and large momenta. If `k₁` or `k₃` is large, these are the powers
  of the product. If both are small, these are the powers of the mean over the loop momentum, which
  has one power of `k₁` or `k₃` more, and the power `-5` of `l`;
* `pick`: all choices of one element of each list; `covered`: one of the certificates fits;
* `Facts`: what is used of the words and lines of a product.
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC

/-! ### Counting the powers -/

/-- The momentum of a factor of the open line: `h < 6` for a factor of the size `1 + ‖v‖`, `6 + h`
for a slashed momentum, `12` for a constant and `13` for all others. -/
def cls : Factor Mom → ℕ
  | .prop v => if v = ext + k₁ then 0 else if v = ext + k₃ then 1 else if v = ext + rU then 3
      else if v = ext + (k₁ + rU) then 4 else if v = ext + (k₃ + rU) then 5
      else if v = rU then 3 else if v = ext then 12 else 13
  | .site (.vec v) => if v = k₁ then 6 else if v = k₃ then 7 else if v = rU then 9
      else if v = ext then 12 else if v = ext + k₁ then 0 else if v = ext + k₃ then 1 else 13
  | .site (.idx _) => 12

/-- The number of the photon line of a momentum. -/
def photonNo : Fin 6 → ℕ := ![0, 2, 1, 3, 13, 13]
/-- The number of the electron line of a momentum. -/
def elecNo : Fin 6 → ℕ := ![4, 5, 13, 6, 7, 8]
/-- The number of the line of a momentum with the constant `1`. -/
def lowNo : Fin 6 → ℕ := ![13, 13, 13, 12, 13, 13]

/-- The powers of one momentum: the photon lines, the electron lines, the lines with the constant
`1`, the factors of the size `1 + ‖v‖` and the factors of the size `‖v‖` in the numerator. -/
structure Raw where
  /-- Photon lines. -/
  P : ℕ
  /-- Electron lines. -/
  E : ℕ
  /-- Lines with the constant `1`. -/
  W : ℕ
  /-- Factors of the size `1 + ‖v‖`. -/
  n : ℕ
  /-- Factors of the size `‖v‖`. -/
  m : ℕ
  deriving DecidableEq

/-- The powers of a momentum in a product. -/
def rawOf (τ : List (Factor Mom) × Term) (h : Fin 6) : Raw where
  P := τ.2.den.count (photonNo h)
  E := τ.2.den.count (elecNo h)
  W := τ.2.den.count (lowNo h)
  n := (τ.2.word.map cls).count h.val
  m := (τ.2.word.map cls).count (6 + h.val)

/-- The power of the length for small momenta. -/
def Raw.s (R : Raw) : ℕ := 2 * R.P - R.m
/-- The power of the electron weight for small momenta. -/
def Raw.a (R : Raw) : ℕ := R.E
/-- The power for large momenta. -/
def Raw.u (R : Raw) : ℕ := 2 * R.P + 2 * R.E + 2 * R.W - R.n - R.m

/-- The momentum occurs, and its numerators are smaller than its lines. -/
def Raw.Pos (R : Raw) : Prop := R.m ≤ 2 * R.P ∧ R.n + R.m < 2 * R.P + 2 * R.E + 2 * R.W

/-- The momentum does not occur. -/
def Raw.Zero (R : Raw) : Prop := R = ⟨0, 0, 0, 0, 0⟩

instance (R : Raw) : Decidable R.Pos := inferInstanceAs (Decidable (_ ∧ _))
instance (R : Raw) : Decidable R.Zero := inferInstanceAs (Decidable (_ = _))

/-- The factors for small and for large momenta. -/
def Raw.sizes (R : Raw) : List Size := if R.Zero then [.large 0] else [.small R.s R.a, .large R.u]

/-! ### The choices -/

/-- All choices of one element of each list. -/
def pick {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | L :: Ls => L.flatMap fun z => (pick Ls).map (z :: ·)

/-- The choices of small and large momenta for the powers `R` of the first six momenta and the
powers `p` of the lines of the closed loop. -/
def families (R : Fin 6 → Raw) (p : Fin 3 → ℕ) : List (List (List Size)) :=
  let t := [(R 2).sizes, (R 3).sizes, (R 4).sizes, (R 5).sizes]
  let L : List (List Size) := [[.large (p 0)], [.large (p 1)], [.large (p 2)]]
  let L' : List (List Size) := [[.large 5], [.large 0], [.large 0]]
  [[.large (R 0).u] :: (R 1).sizes :: (t ++ L), (R 0).sizes :: [.large (R 1).u] :: (t ++ L),
    [.small ((R 0).s - 1) (R 0).a] :: [.small (R 1).s (R 1).a] :: (t ++ L'),
    [.small (R 0).s (R 0).a] :: [.small ((R 1).s - 1) (R 1).a] :: (t ++ L')]

/-- The conditions of the momenta from the number `h` on, for the exponents `n`. -/
def okFrom (n : ℕ) : ℕ → List Size → Bool
  | _, [] => true
  | h, z :: l => z.ok (digit n h) && okFrom n (h + 1) l

/-- One of the certificates fits. -/
def covered (z : List Size) : Bool := certCodes.any fun c => okFrom c.2 0 z

/-- The powers of the lines of the closed loop. -/
def loopPow (τ : List (Factor Mom) × Term) (i : Fin 3) : ℕ := τ.2.den.count (9 + i.val)

/-- All choices of a product have a certificate. -/
def coveredTerm (R : Fin 6 → Raw) (p : Fin 3 → ℕ) : Bool :=
  (families R p).all fun f => (pick f).all covered

/-- The open lines. -/
def openLines : List Term := lineTerms rU ++ [treeTerm [12, 12, 12]] ++ insTerms [12, 12, 12]

/-- A closed loop and an open line without its ends. -/
def core (a b : Term) : List (Factor Mom) × Term :=
  (a.word, ⟨1, b.word, [0, 1, 2] ++ a.den ++ b.den⟩)

/-- What is used of a product besides the certificates. -/
structure Facts (τ : List (Factor Mom) × Term) : Prop where
  /-- Each factor has one of the momenta. -/
  cls_ne : ∀ z ∈ τ.2.word, cls z ≤ 12
  /-- The momenta `k₁`, `k₃` and `r` occur. -/
  pos : (rawOf τ 0).Pos ∧ (rawOf τ 1).Pos ∧ (rawOf τ 3).Pos
  /-- Each momentum occurs with a good power or not at all. -/
  pos_or : ∀ h, (rawOf τ h).Pos ∨ (rawOf τ h).Zero
  /-- Not all photon lines of `k₁` and `k₃` are cancelled. -/
  one_le : 1 ≤ (rawOf τ 0).s ∧ 1 ≤ (rawOf τ 1).s
  /-- The propagators of the closed loop. -/
  loop : ∀ i : Fin 3, loopPow τ i = propCount (fun v => decide (v = coefC (loopLine i))) τ.1
  /-- Five propagators, one of them without photon momentum. -/
  five : ∑ i, loopPow τ i = 5 ∧ 1 ≤ loopPow τ 0
  /-- The lines are those of the union. -/
  den : ∀ n ∈ τ.2.den, n < 13

instance (τ : List (Factor Mom) × Term) : Decidable (Facts τ) :=
  decidable_of_iff ((∀ z ∈ τ.2.word, cls z ≤ 12) ∧
    ((rawOf τ 0).Pos ∧ (rawOf τ 1).Pos ∧ (rawOf τ 3).Pos) ∧
    (∀ h, (rawOf τ h).Pos ∨ (rawOf τ h).Zero) ∧ (1 ≤ (rawOf τ 0).s ∧ 1 ≤ (rawOf τ 1).s) ∧
    (∀ i : Fin 3, loopPow τ i = propCount (fun v => decide (v = coefC (loopLine i))) τ.1) ∧
    (∑ i, loopPow τ i = 5 ∧ 1 ≤ loopPow τ 0) ∧ ∀ n ∈ τ.2.den, n < 13)
    ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩,
      fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

/-- The check for one open line. -/
def checkLine (b : Term) : Bool :=
  (loops lU).all fun a => coveredTerm (rawOf (core a b)) (loopPow (core a b))

end QED.FourLoop.LoopC

end
