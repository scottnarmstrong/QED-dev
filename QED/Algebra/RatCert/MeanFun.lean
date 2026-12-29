/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.Replay

/-!
# The meaning of a relation between labels: the test

A row of the replay is a multiple of a relation of integration by parts, after changes of the loop
momenta and without the labels in zero sectors. The kernel evaluates these functions. A coefficient
is one number with fields of 40 bits: `z ^ i e ^ j` belongs to the field `i + 8 j`. The meaning is
in `Mean`.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

/-- A tree with an entry for each number. -/
inductive LookupTree (α : Type) where | nil | node (v : α) (l r : LookupTree α)

/-- The entry with the number `i`; `d` is the entry where the tree ends. -/
noncomputable def LookupTree.get {α : Type} (d : α) (T : LookupTree α) : Nat → α :=
  LookupTree.rec (motive := fun _ => Nat → α) (fun _ => d) (fun v _ _ gl gr i => cif Nat.beq i 0
      then v
    else cif Nat.beq (Nat.mod (Nat.pred i) 2) 0 then gl (Nat.div (Nat.pred i) 2)
      else gr (Nat.div (Nat.pred i) 2)) T

/-- A linear form in the digits of a label: `m` times the digit at the bit `s`. -/
inductive DigitForm where | z | c (s m : Nat) (l : DigitForm)

/-- The value of a linear form for the label `x`. -/
noncomputable def DigitForm.value (x : Nat) (l : DigitForm) : Nat := DigitForm.rec (nat_lit 0)
    (fun s m _ t =>
  Nat.add (Nat.mul m (Nat.land (Nat.shiftRight x s) (nat_lit 15))) t) l

/-- The terms of a relation: the label is `x + up - 2 ^ 56`, the coefficient
`(a + DigitForm.value x p) - (b + DigitForm.value x n)`. -/
inductive TemplateTerms where | z | c (up a b : Nat) (p n : DigitForm) (l : TemplateTerms)

/-- A relation of integration by parts for all labels of one host. -/
structure Template where
  h : Nat
  t : TemplateTerms

/-- The terms of a change of the momenta: sign, number, `40` times the power of `z`, distance of the
label below the base label. -/
inductive MoveTerms where | z | c (neg : Bool) (r b s : Nat) (l : MoveTerms)

/-- Digits that move together: mask, bits down, bits up. -/
inductive DigitMoves where | z | c (m d u : Nat) (l : DigitMoves)

/-- A change of the momenta for labels with given powers of the numerators. The mask `la` has the
digits of the lines, and `v` fixes everything else in the label; `li` has the bit 3 of each line.
The base label is `c0` plus the moved digits. `D` times the label is the sum of the terms. -/
structure MomentumChange where
  la : Nat
  v : Nat
  li : Nat
  pm : DigitMoves
  c0 : Nat
  D : Nat
  l : MoveTerms

/-- The base label. -/
noncomputable def moveBase (c0 x : Nat) (p : DigitMoves) : Nat := DigitMoves.rec c0 (fun m d u _
    s =>
  Nat.add (Nat.shiftLeft (Nat.shiftRight (Nat.land x m) d) u) s) p

/-- The bit 3 of the digits of the lines that are not in the mask, and of the three numerators. -/
noncomputable def outsideMask (m : Nat) : Nat := Nat.rec (nat_lit 38421334321004544) (fun i s =>
    Nat.add s (Nat.mul
  (Nat.sub (nat_lit 1) (Nat.land (Nat.shiftRight m i) (nat_lit 1))) (Nat.shiftLeft (nat_lit 8)
      (Nat.mul (nat_lit 4) i)))) (nat_lit 11)

/-- A zero sector: the host and the mask of the lines. -/
structure ZeroSector where
  h : Nat
  m : Nat

/-- The label `x` is in the host, and only lines of the mask have a positive power. The number that
is added has the digit `1` in 14 places. -/
noncomputable def inZeroSector (x : Nat) (z : ZeroSector) : Bool := ZeroSector.rec (fun h m =>
    lazyAnd (Nat.beq (Nat.shiftRight x (nat_lit 56)) h)
  (Nat.beq (Nat.land (Nat.add x (nat_lit 4803839602528529)) (outsideMask m)) (nat_lit 0))) z

/-- What happens with the terms, one after the other. `n`: the coefficient is zero. `o j`: the label
is in the zero sector `j`. `k i`: it is the label `i` of the row. `m j`: the change `j` is used, and
the entries for its terms follow. -/
inductive TermSteps where | z | n (l : TermSteps) | o (j : Nat) (l : TermSteps) | k (i : Nat)
    (l : TermSteps) | m (j : Nat) (l : TermSteps)

/-- The label `i` of a row, from a number with 64 bits for each. -/
noncomputable def key (K i : Nat) : Nat := Nat.mod (Nat.shiftRight K (Nat.mul (nat_lit 64) i))
    (nat_lit 18446744073709551616)

/-- A coefficient at the place of the label `i`. -/
noncomputable def atPlace (x i : Nat) : Nat := Nat.shiftLeft x (Nat.mul (nat_lit 640) i)

/-- The term `(A - B)` times the label `x`, without a change of the momenta. `P` and `N` are the
sums so far. -/
noncomputable def leaf (Z : Nat → ZeroSector) (K x A B : Nat) (h : TermSteps) (P N : Nat)
    (f : TermSteps → Nat → Nat → Bool) : Bool := TermSteps.rec false
  (fun l _ => lazyAnd (Nat.beq A B) (f l P N)) (fun j l _ => lazyAnd (inZeroSector x (Z j))
      (f l P N))
  (fun i l _ => lazyAnd (Nat.beq (key K i) x) (f l (Nat.add (atPlace A i) P) (Nat.add (atPlace B i)
      N))) (fun _ _ _ => false) h

/-- The terms of a change of the momenta. -/
noncomputable def walkMove (sub : Nat → Nat → Nat → TermSteps → Nat → Nat → (TermSteps → Nat → Nat →
    Bool) → Bool) (y a b : Nat) (l : MoveTerms) :
    TermSteps → Nat → Nat → (TermSteps → Nat → Nat → Bool) → Bool := MoveTerms.rec (fun h P N f =>
        f h P N)
  (fun neg r c s _ ih h P N f => Bool.rec
    (sub (Nat.sub y s) (Nat.shiftLeft (Nat.mul r a) c) (Nat.shiftLeft (Nat.mul r b) c) h P N fun h P
        N => ih h P N f)
    (sub (Nat.sub y s) (Nat.shiftLeft (Nat.mul r b) c) (Nat.shiftLeft (Nat.mul r a) c) h P N fun h P
        N => ih h P N f) neg) l

/-- Each of the 16 fields is below `2 ^ 28`. -/
noncomputable def fieldsLt28 (a : Nat) : Bool := Nat.beq (Nat.land a
  (nat_lit 1113877099763166250990735123159746790909981762118284645859523372310602187146444517913616446289071388991811380985046054859490227381777507755275128014614718419803006839619481581972348160966655)) a

/-- The label `x` with the coefficient `(A - B)` is replaced by the terms of the change `T`. -/
noncomputable def applyMove (sub : Nat → Nat → Nat → TermSteps → Nat → Nat → (TermSteps → Nat →
    Nat → Bool) → Bool) (T : MomentumChange) (x A B : Nat) (h : TermSteps)
    (P N : Nat) (f : TermSteps → Nat → Nat → Bool) : Bool := MomentumChange.rec (fun la v li pm c0 D
        t =>
  lazyAnd (lazyAnd (Nat.beq (Nat.add v (Nat.land x la)) x)
      (Nat.beq (Nat.land (Nat.add x (nat_lit 4803839602528529)) li) li))
    ((fun a b => lazyAnd (lazyAnd (lazyAnd (Nat.beq (Nat.mul D a) A) (Nat.beq (Nat.mul D b) B))
        (lazyAnd (fieldsLt28 a) (fieldsLt28 b)))
      (walkMove sub (moveBase c0 x pm) a b t h P N f)) (Nat.div A D) (Nat.div B D))) T

/-- A term with at most `n` changes of the momenta, one after the other. -/
noncomputable def walkTerm (M : Nat → MomentumChange) (Z : Nat → ZeroSector) (K n : Nat) : Nat →
    Nat → Nat → TermSteps → Nat → Nat → (TermSteps → Nat → Nat → Bool) → Bool :=
  Nat.rec (leaf Z K) (fun _ sub x A B h P N f => TermSteps.rec (leaf Z K x A B h P N f) (fun _ _ =>
      leaf Z K x A B h P N f)
    (fun _ _ _ => leaf Z K x A B h P N f) (fun _ _ _ => leaf Z K x A B h P N f) (fun j l _ =>
        applyMove sub (M j) x A B l P N f) h) n

/-- The relation `t` for the label `x`, times `be`. -/
noncomputable def walk (M : Nat → MomentumChange) (Z : Nat → ZeroSector) (K x be : Nat)
    (t : TemplateTerms) : TermSteps → Nat → Nat → (Nat → Nat → Bool) → Bool := TemplateTerms.rec
  (fun h P N f => TermSteps.rec (f P N) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
      (fun _ _ _ => false) h)
  (fun up a b p n _ ih h P N f => walkTerm M Z K (nat_lit 3) (Nat.sub (Nat.add x up)
      (nat_lit 72057594037927936))
    (Nat.mul be (Nat.add a (DigitForm.value x p))) (Nat.mul be (Nat.add b (DigitForm.value x n))) h
        P N fun h P N => ih h P N f) t

/-- The key of a label. -/
noncomputable def labelKey (L : Label) : Nat := Label.rec (fun _ k _ => k) L

/-- A coefficient with fields of 40 bits. -/
noncomputable def fieldNumber (k : ShortPoly) : Nat := ShortPoly.rec (nat_lit 0) (fun r i j _ s =>
  Nat.add (Nat.shiftLeft r (Nat.mul (nat_lit 40) (Nat.add i (Nat.mul (nat_lit 8) j)))) s) k

/-- A bound of a linear form for digits up to 15. -/
noncomputable def digitFormBound (l : DigitForm) : Nat := DigitForm.rec (nat_lit 0) (fun _ m _ t =>
    Nat.add (Nat.mul m (nat_lit 15)) t) l

/-- The sum of the bounds of the coefficients of a relation. -/
noncomputable def templateBound (t : TemplateTerms) : Nat := TemplateTerms.rec (nat_lit 0)
    (fun _ a b p n _ s =>
  Nat.add (Nat.add (Nat.add a (digitFormBound p)) (Nat.add b (digitFormBound n))) s) t

/-- The fields of `1`, `z`, `e` are below `2 ^ 12`, and the others are empty. -/
noncomputable def smallFields (x : Nat) : Bool :=
    Nat.beq (Nat.land x
    (nat_lit 8746866912096126787407613886764315909298075019050493092933135384031989777071723052348532246121025535)) x

/-- All numbers of a linear form are small, and so are the partial sums of the bounds. -/
noncomputable def smallDigitForm (l : DigitForm) : Bool := DigitForm.rec true (fun s m l ih =>
    lazyAnd (smallFields m) (lazyAnd (smallFields (digitFormBound (.c s m l))) ih)) l

/-- All numbers of a relation are small, and so are the partial sums of the bounds. -/
noncomputable def smallTemplate (t : TemplateTerms) : Bool := TemplateTerms.rec true (fun up a b p n
    l ih => lazyAnd (lazyAnd (smallFields a) (smallFields b))
  (lazyAnd (lazyAnd (smallDigitForm p) (smallDigitForm n)) (lazyAnd (smallFields (templateBound
      (.c up a b p n l))) ih))) t

/-- The terms of a row: the sum of the coefficients at their places. The labels are tested. -/
noncomputable def rowSum (K : Nat) (l : ShortTerms) : Nat → Nat → (Nat → Bool) → Bool :=
    ShortTerms.rec (fun _ s f => f s)
  (fun L _ ih is s f => (fun i => lazyAnd (Nat.beq (key K i) (labelKey L))
    (ih (Nat.shiftRight is (nat_lit 8)) (Nat.add (atPlace (nat_lit 1) i) s) f)) (Nat.mod is
        (nat_lit 256)))
  (fun k L _ ih is s f => (fun i => lazyAnd (lazyAnd (degreesLe k (nat_lit 7) (nat_lit 1))
      (Nat.beq (key K i) (labelKey L)))
    (ih (Nat.shiftRight is (nat_lit 8)) (Nat.add (atPlace (fieldNumber k) i) s) f)) (Nat.mod is
        (nat_lit 256))) l

/-- `al` times the row `r` is `be` times the relation `t` for the label `x`, with the other sign if
`sw` is true. `h` says what happens with its terms, `K` has the labels, `ps` and `ns` the places of
the terms of the row. -/
structure RelationSource where
  r : Relation
  t : Nat
  x : Nat
  h : TermSteps
  K : Nat
  ps : Nat
  ns : Nat
  al : Nat
  be : Nat
  sw : Bool

/-- All 14 digits are between 1 and 13, the last three at most 6. -/
noncomputable def validSeed (x : Nat) : Bool := (fun a o => lazyAnd
    (Nat.beq (Nat.land (Nat.land a (Nat.shiftRight x (nat_lit 3))) (nat_lit 4803839602528529))
        (nat_lit 0))
  (lazyAnd (Nat.beq (Nat.land (Nat.lor o (Nat.shiftRight o (nat_lit 2))) (nat_lit 4803839602528529))
      (nat_lit 4803839602528529))
    (Nat.beq (Nat.land (Nat.add x (nat_lit 4803839602528529)) (nat_lit 38421334321004544))
        (nat_lit 0))))
  (Nat.land (Nat.shiftRight x (nat_lit 1)) (Nat.shiftRight x (nat_lit 2)))
      (Nat.lor x (Nat.shiftRight x (nat_lit 1)))

/-- The comparison at the end. -/
noncomputable def compareSides (al a b : Nat) (sw : Bool) (P N : Nat) : Bool :=
  Bool.rec (Nat.beq (Nat.add P (Nat.mul al b)) (Nat.add N (Nat.mul al a)))
    (Nat.beq (Nat.add N (Nat.mul al b)) (Nat.add P (Nat.mul al a))) sw

/-- **The test of the meaning of a row**, with the relations `T`, the changes `M` and the zero
sectors `Z`. -/
noncomputable def checkSource (T : Nat → Template) (M : Nat → MomentumChange) (Z : Nat → ZeroSector)
    (m : RelationSource) : Bool := RelationSource.rec (fun r t x h K ps ns al be sw =>
  lazyAnd (lazyAnd (validSeed x) (lazyAnd (Nat.ble (nat_lit 1) al)
      (lazyAnd (Nat.ble al (nat_lit 255)) (Nat.ble be (nat_lit 15)))))
    (Relation.rec (fun p n _ => lazyAnd (Nat.ble (Nat.add (termNorm p) (termNorm n))
        (nat_lit 65535))
      (rowSum K p ps (nat_lit 0) fun a => rowSum K n ns (nat_lit 0) fun b =>
        Template.rec (fun ho t => lazyAnd (Nat.beq (Nat.shiftRight x (nat_lit 56)) ho)
          (walk M Z K x be t h (nat_lit 0) (nat_lit 0) (compareSides al a b sw))) (T t))) r)) m

deriving instance DecidableEq for DigitForm, TemplateTerms, MoveTerms, DigitMoves, MomentumChange

end QED.Algebra.RatCert.Replay

end
