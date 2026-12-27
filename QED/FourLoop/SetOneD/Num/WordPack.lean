/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordData
public import QED.ThreeLoopE.SetEThmRFastTree

/-!
# The checks of a word with monomials as numbers

A monomial is the sum of the numbers `pw i` of its variables, a polynomial is a list of
coefficients and numbers. The functions of this file pass every number and every tree in
evaluated form to the next step, so that the kernel computes nothing twice. `numP`, `zeroP` and
`slopeP` are the checks of the numerator, of the value at rest and of the derivative at rest.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR.Fast (ns is)

namespace QED.FourLoop.QuenchedLoop

open Sparse (Tree)

/-- A polynomial as a list of coefficients and of numbers of monomials. -/
abbrev Cod : Type := List (ℤ × ℕ)

namespace Cod

/-- The place of the power of the variable `i` in the number of a monomial. -/
def hi (i : ℕ) : ℕ := Nat.mul 18446744073709551616 (Nat.pow 65536 i)

/-- The number of the variable `i`. The second part has no meaning for the polynomials. The kernel
finds numbers again by their last 64 digits, and with the first part alone these are all zero. -/
def pw (i : ℕ) : ℕ := Nat.add (hi i) (Nat.mod (Nat.pow 100003 (Nat.succ i)) 140737488355328)

/-- The power of the variable `i` in the monomial `k`. -/
def dig (k i : ℕ) : ℕ := Nat.mod (Nat.div k (hi i)) 65536

/-- The number of a monomial. -/
def cod : List ℕ → ℕ
  | [] => 0
  | i :: l => Nat.add (pw i) (cod l)

/-- A polynomial with numbers for the monomials. -/
def enc (p : Sparse) : Cod := p.map fun m => (m.1, cod m.2)

/-! ### Evaluated trees -/

noncomputable section

/-- A number that orders the keys of a tree. It scatters them, which keeps the tree balanced. -/
def mix (k : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.mod k 1000003) (Nat.mod k 1000003)) 999983

/-- Applies `f` to the tree with `c` added at the key `k`. The tree is ordered by `h = mix k`. -/
def addS (h k : ℕ) (c : ℤ) (t : Tree) : (Tree → Bool) → Bool :=
  Tree.rec (motive := fun _ => (Tree → Bool) → Bool) (fun f => f (.node k c .leaf .leaf))
    (fun k' c' l r il ir f => bif Nat.beq k k' then is (Int.add c' c) fun s => f (.node k' s l r)
      else bif Nat.ble h (mix k') then il fun l' => f (.node k' c' l' r)
      else ir fun r' => f (.node k' c' l r')) t

/-- Adds the product of a polynomial and a monomial to a tree. -/
def addQ (c : ℤ) (b : ℕ) (q : Cod) : Tree → (Tree → Bool) → Bool :=
  List.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t f => f t)
    (fun m _ ih t f => ns (Nat.add b m.2) fun k => ns (mix k) fun h =>
      is (Int.mul c m.1) fun c => addS h k c t fun t' => ih t' f) q

/-- A linear operation: adds the image of `c` times the monomial `k` to a tree. -/
abbrev Op : Type := ℤ → ℕ → Tree → (Tree → Bool) → Bool

/-- Adds the images of the monomials of a polynomial to a tree. -/
def bindT (g : Op) (p : Cod) : Tree → (Tree → Bool) → Bool :=
  List.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t f => f t)
    (fun m _ ih t f => is m.1 fun c => ns m.2 fun k => g c k t fun t' => ih t' f) p

/-- Applies `f` to the list of the monomials of a tree, in front of `q`. -/
def flat (t : Tree) : Cod → (Cod → Bool) → Bool :=
  Tree.rec (motive := fun _ => Cod → (Cod → Bool) → Bool) (fun q f => f q)
    (fun k c _ _ il ir q f => ir q fun q => il q fun q =>
      bif Int.beq' c 0 then f q else f ((c, k) :: q)) t

/-- Applies `f` to the collected images of the monomials of a polynomial. -/
def bindF (g : Op) (p : Cod) (f : Cod → Bool) : Bool := bindT g p .leaf fun t => flat t [] f

/-- All coefficients of a tree are zero. -/
def zeroT (t : Tree) : Bool :=
  Tree.rec (motive := fun _ => Bool) true (fun _ c _ _ il ir => bif Int.beq' c 0 then
    (bif il then ir else false) else false) t

/-! ### The operations -/

/-- The product with a polynomial. -/
def mulS (q : Cod) : Op := fun c k => addQ c k q

/-- The derivative. The list contains the places and the numbers of the variables, and their
derivatives. -/
def diffT (δ : List (ℕ × ℕ × Cod)) : Op := fun c k =>
  List.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t f => f t)
    (fun i _ ih t f => ns (Nat.mod (Nat.div k i.1) 65536) fun e => bif Nat.beq e 0 then ih t f else
      is (Int.mul c (Int.ofNat e)) fun c => ns (Nat.sub k i.2.1) fun k => addQ c k i.2.2 t fun t =>
        ih t f) δ

/-- Applies `f` to an evaluated polynomial. -/
def evC (p : Cod) : (Cod → Bool) → Bool :=
  List.rec (motive := fun _ => (Cod → Bool) → Bool) (fun f => f [])
    (fun m _ ih f => is m.1 fun c => ns m.2 fun k => ih fun q => f ((c, k) :: q)) p

/-- The operands of a step of `wick`. -/
abbrev WickStep : Type := Cod × List (ℕ × ℕ × Cod)

/-- The step of `wick`. -/
def wickS (E : WickStep) : Op := fun c k t f => addQ c k E.1 t fun t => diffT E.2 c k t f

/-- The operands of the step of `wick` for the scalar product `a · b`. -/
def stepG (L a b : ℕ) : WickStep :=
  (enc (Sparse.scale 1 [10] (Num.covV L a b) ++
    Sparse.scale 2 [9] (Sparse.mul (Num.meanV L a) (Num.meanV L b))),
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 11].map fun i => (hi i, pw i, enc (Num.varD L a b i)))

/-- The operands of the step of `wick` at rest. -/
def stepR (L a b : ℕ) : WickStep :=
  (enc (Sparse.scale 1 [10] (Num.covV L a b)),
    [0, 1, 2, 3, 4, 5].map fun i => (hi i, pw i, enc (Num.varD L a b i)))

/-- Applies `f` to an evaluated list of derivatives. -/
def evD : List (ℕ × ℕ × Cod) → (List (ℕ × ℕ × Cod) → Bool) → Bool
  | [], f => f []
  | i :: l, f => ns i.1 fun j => ns i.2.1 fun k => evC i.2.2 fun p => evD l fun l =>
      f ((j, k, p) :: l)

/-- Applies `f` to the list of the evaluated operands. -/
def evT (g : ℕ → ℕ → WickStep) : List (ℕ × ℕ) → (List WickStep → Bool) → Bool
  | [], f => f []
  | p :: l, f => evC (g p.1 p.2).1 fun a => evD (g p.1 p.2).2 fun b =>
      evT g l fun T => f ((a, b) :: T)

/-- The scalar products of four momenta. -/
def prods : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
  (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]

/-- The operands for the scalar product `a · b`, from the list if possible. -/
def look (g : ℕ → ℕ → WickStep) (T : List WickStep) (a b : ℕ) : WickStep :=
  if a < 4 ∧ b < 4 then T.getD (4 * a + b) ([], []) else g a b

/-- Applies `f` to the polynomial of a list of scalar products. -/
def wickC (g : ℕ → ℕ → WickStep) (T : List WickStep) : List (ℕ × ℕ) → (Cod → Bool) → Bool
  | [], f => f [(1, 0)]
  | p :: l, f => wickC g T l fun w => bindF (wickS (look g T p.1 p.2)) w f

/-- The derivative in `s`, with the exponential function. -/
def slopeS : Op := fun c k t f =>
  diffT [(hi 9, pw 9, [(1, 0)])] c k t fun t => addQ c k [(-1, pw 11)] t f

/-- The monomials without the variable `9`, times `q`. -/
def zeroS (q : Cod) : Op := fun c k t f =>
  bif Nat.beq (dig k 9) 0 then addQ c k q t f else f t

/-- Adds a monomial to a tree. For each entry of the list, a variable is replaced once by a
polynomial, if it occurs. -/
def substS (R : List (ℕ × ℕ × Cod)) : Op :=
  List.rec (motive := fun _ => Op) (fun c k => addQ c k [(1, 0)])
    (fun i _ ih c k => bif Nat.beq (Nat.mod (Nat.div k i.1) 65536) 0 then ih c k else
      ns (Nat.sub k i.2.1) fun k => bindT (fun c' j => is (Int.mul c c') fun c =>
        ns (Nat.add k j) fun k => ih c k) i.2.2) R

/-- Applies `f` to the evaluated and collected polynomials `T i`, for the variables of a list. -/
def evR (T : ℕ → Cod) : List ℕ → (List (ℕ × ℕ × Cod) → Bool) → Bool
  | [], f => f []
  | i :: l, f => ns (hi i) fun j => ns (pw i) fun k => bindF (mulS [(1, 0)]) (T i) fun p =>
      evR T l fun R => f ((j, k, p) :: R)

end

end Cod

namespace Num.WordData

open Cod

noncomputable section

variable (W : WordData)

/-- Adds the polynomials of labels to a tree. -/
def labelsT (T : List WickStep) : List (List ℕ × Sparse) → Tree → (Tree → Bool) → Bool
  | [], t, f => f t
  | a :: l, t, f => wickC (stepG W.loop.loops) T (W.loop.pairs a.1) fun w =>
      bindT (mulS w) (enc (Sparse.scale (2 ^ (4 - (W.loop.pairs a.1).length)) [] a.2)) t fun t =>
        labelsT T l t f

/-- Applies `f` to the sum of the polynomials of all labels. -/
def sumP (f : Cod → Bool) : Bool := evT (stepG W.loop.loops) prods fun T =>
  W.labelsT T W.H .leaf fun t => flat t [] f

/-- Applies `f` to `w` times the `n`-th power of `q`. -/
def powC (q : Cod) : ℕ → Cod → (Cod → Bool) → Bool
  | 0, w, f => f w
  | n + 1, w, f => bindF (mulS q) w fun w => powC q n w f

/-- Applies `f` to the product of the powers of the atoms of a monomial of the numerator. -/
def atomsC : List (ℕ × ℕ) → (Cod → Bool) → Bool
  | [], f => f [(1, 0)]
  | p :: l, f => atomsC l fun w =>
      if p.1 = W.y then powC [(1, pw 9)] (p.2 / 2) w f
      else evC (enc (W.atom.getD p.1 [])) fun q => powC q p.2 w f

/-- Adds the monomials of the numerator to a tree. -/
def numT : List (List ℤ × List (ℕ × ℕ)) → Tree → (Tree → Bool) → Bool
  | [], t, f => f t
  | m :: l, t, f => W.atomsC m.2 fun w =>
      bindT (mulS w) (enc (Sparse.scale (-2) [] (coeffD m.1 0))) t fun t => numT l t f

/-- The check of the numerator. -/
def numP (S : QED.ThreeLoopE.ThmR.Data) : Bool := W.sumP fun p => bindF slopeS p fun p =>
  bindT slopeS p .leaf fun t => W.numT (S.tm 0).num t zeroT

/-- Adds the terms at rest with the same scalar products to a tree. -/
def restRow (e : ℤ) (w : Cod) : List (List ℕ × Sparse) → Tree → (Tree → Bool) → Bool
  | [], t, f => f t
  | a :: l, t, f => ns (cod (raise a.1)) fun k => bindT (fun c j => addQ c (Nat.add k j) w)
      (enc (Sparse.scale e [] a.2)) t fun t => restRow e w l t f

/-- Adds the terms at rest to a tree. -/
def restT (T : List WickStep) :
    List (List ℕ × List (List ℕ × Sparse)) → Tree → (Tree → Bool) → Bool
  | [], t, f => f t
  | a :: l, t, f => wickC (stepR W.rest.loops) T (W.rest.pairs a.1) fun w =>
      is (-(2 ^ (4 - (W.rest.pairs a.1).length))) fun e => restRow e w a.2 t fun t =>
        restT T l t f

/-- The list of the terms at rest, sorted by their scalar products. -/
def ungroup (G : List (List ℕ × List (List ℕ × Sparse))) : List (List ℕ × List ℕ × Sparse) :=
  G.flatMap fun g => g.2.map fun t => (t.1, g.1, t.2)

/-- The check of the value at rest. -/
def zeroP (G : List (List ℕ × List (List ℕ × Sparse))) : Bool :=
  W.sumP fun p => bindT (zeroS [(1, 0)]) p .leaf fun t =>
    evT (stepR W.rest.loops) prods fun T => W.restT T G t zeroT

/-- The check of the derivative at rest. -/
def slopeP (G : List (List ℕ × List (List ℕ × Sparse))) : Bool :=
  W.sumP fun p => bindF slopeS p fun p => bindF (zeroS [(2, pw 10)]) p fun p =>
    evR (fun i => enc (W.envR i)) [6, 6, 7, 7, 8, 8, 11] fun R =>
      bindT (substS R) p .leaf fun t => evT (stepR W.rest.loops) prods fun T =>
        W.restT T G t zeroT

end

end Num.WordData

end QED.FourLoop.QuenchedLoop
end
