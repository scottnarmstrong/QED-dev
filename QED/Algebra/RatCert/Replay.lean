/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Core

/-!
# Replay of linear relations on packed values: the test

The kernel evaluates these functions, so they are written with recursors and with the operations on
natural numbers that it computes directly. A label carries, for each group of columns, a sign and
the absolute value of one number that packs the polynomials of the group. The soundness is in
`ReplaySound`.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

/-- The power `2 ^ n`. -/
noncomputable def twoPow (n : Nat) : Nat := Nat.pow (nat_lit 2) n
/-- The number `2 ^ n - 1`. -/
noncomputable def ones (n : Nat) : Nat := Nat.pred (twoPow n)
/-- `2 ^ k` copies of `x` with the distance `p` -/
noncomputable def doubledCopies (x p k : Nat) : Nat := Nat.rec x (fun j y =>
    Nat.add y (Nat.shiftLeft y (Nat.mul p (twoPow j)))) k
/-- The first `n` of the copies -/
noncomputable def copies (x p n : Nat) : Nat := Nat.mod (doubledCopies x p (Nat.succ (Nat.log2 n)))
    (twoPow (Nat.mul p n))
/-- The parameters of a sector: bits of a digit, digits of a row, rows of a lane, bits of a
coefficient, the box of the coefficients (powers of `z`, powers of `e`), lanes of a group, bound of
the relations. -/
structure PackParams where
  w : Nat
  nz : Nat
  nh : Nat
  ht : Nat
  zm : Nat
  em : Nat
  ts : Nat
  nr : Nat
/-- Bits of a row, bits of a lane -/
noncomputable def rowBits (P : PackParams) : Nat := Nat.mul P.w P.nz
/-- The bits of a lane. -/
noncomputable def C (P : PackParams) : Nat := Nat.mul (rowBits P) P.nh
/-- The box of a group of `TS` lanes: `2 ^ ht` in each place, the mask with `ht + 1` bits in each
place -/
noncomputable def biasNumber (P : PackParams) : Nat := copies (copies (copies (twoPow P.ht) P.w
    P.zm) (rowBits P) P.em) (C P) P.ts
/-- The mask of all places of a group: `ht + 1` bits in each digit of the box. -/
noncomputable def maskNumber (P : PackParams) : Nat := copies (copies (copies (ones (Nat.succ P.ht))
    P.w P.zm) (rowBits P) P.em) (C P) P.ts
/-- The part of a number in the first `h` lanes. -/
noncomputable def cutLanes (P : PackParams) (x h : Nat) : Nat :=
    Nat.mod x (twoPow (Nat.mul (C P) h))
/-- Conjunction that evaluates the second argument only if the first is true. -/
noncomputable def lazyAnd (a b : Bool) : Bool := Bool.rec false b a
/-- The values of a label: number of the group, number of lanes, sign, absolute value; in the other
groups the value is zero -/
inductive GroupValues where | z | c (g h : Nat) (s : Bool) (v : Nat) (l : GroupValues)
/-- A label: its number in the sector, its key (the packed powers) and its values. -/
structure Label where
  id : Nat
  key : Nat
  vs : GroupValues
/-- Equality of two signs. -/
noncomputable def sameSign (a b : Bool) : Bool := Bool.rec (Bool.rec true false b) b a
/-- `f v` if the group `g` has the value `v` with the sign `b`, else `r` -/
noncomputable def withGroupValue (L : Label) (g : Nat) (b : Bool) (f : Nat → Nat) (r : Nat) : Nat :=
    Label.rec (fun _ _ vs =>
  GroupValues.rec r (fun g' _ s v _ t => Bool.rec t (Bool.rec r (f v) (sameSign s b)) (Nat.beq g'
      g)) vs) L
/-- The set of the groups with a value, one bit for each. -/
noncomputable def valueGroups (l : GroupValues) : Nat := GroupValues.rec (nat_lit 0) (fun g _ _ _ _
    s => Nat.lor (twoPow g) s) l
/-- The set of the groups in which a label has a value. -/
noncomputable def labelGroups (L : Label) : Nat := Label.rec (fun _ _ vs => valueGroups vs) L
/-- After adding the bias `x` the number `v` has bits only in the mask `m`. -/
noncomputable def fitsMask (v x m : Nat) : Bool := Nat.beq (Nat.land (Nat.add v x) m) (Nat.add v x)
/-- The number `v` has at most `h` lanes, and its digits are below `2 ^ ht` and lie in the box. -/
noncomputable def smallNumber (P : PackParams) (h v : Nat) : Bool := lazyAnd (Nat.ble h P.ts)
    (fitsMask v (cutLanes P (biasNumber P) h) (cutLanes P (maskNumber P) h))
/-- All values of a label fit the parameters of their groups. -/
noncomputable def smallValues (P : Nat → PackParams) (l : GroupValues) : Bool := GroupValues.rec
    true (fun g h _ v _ s => lazyAnd (smallNumber (P g) h v) s) l
/-- All values of a label fit the parameters of their groups. -/
noncomputable def smallLabel (P : Nat → PackParams) (L : Label) : Bool := Label.rec (fun _ _ vs =>
    smallValues P vs) L
/-- A coefficient: the sum of the terms `r z ^ i e ^ j` with natural numbers `r` -/
inductive ShortPoly where | z | c (r i j : Nat) (l : ShortPoly)
/-- A coefficient as a number with the digits of a group. -/
noncomputable def shortPolyNumber (P : PackParams) (k : ShortPoly) : Nat :=
    ShortPoly.rec (nat_lit 0) (fun r i j _ s =>
  Nat.add (Nat.shiftLeft r (Nat.mul P.w (Nat.add i (Nat.mul P.nz j)))) s) k
/-- The sum of the natural coefficients of a polynomial. -/
noncomputable def shortPolyNorm (k : ShortPoly) : Nat := ShortPoly.rec (nat_lit 0) (fun r _ _ _ s =>
    Nat.add r s) k
/-- The powers of `z` are at most `x`, those of `e` at most `y` -/
noncomputable def degreesLe (k : ShortPoly) (x y : Nat) : Bool := ShortPoly.rec true (fun _ i j _
    s => lazyAnd (lazyAnd (Nat.ble i x) (Nat.ble j y)) s) k
/-- terms: `c k L` is the coefficient `k` times the label, `o L` is the label alone -/
inductive ShortTerms where | z | o (L : Label) (l : ShortTerms) | c (k : ShortPoly) (L : Label)
    (l : ShortTerms)
/-- The sum of the terms with the sign `b` in the group `g` -/
noncomputable def termSum (P : PackParams) (l : ShortTerms) (g : Nat) (b : Bool) : Nat :=
    ShortTerms.rec (nat_lit 0) (fun L _ s => withGroupValue L g b (fun v => Nat.add v s) s)
  (fun k L _ s => withGroupValue L g b (fun v => Nat.add (Nat.mul (shortPolyNumber P k) v) s) s) l
/-- The sum of the norms of the coefficients. -/
noncomputable def termNorm (l : ShortTerms) : Nat := ShortTerms.rec (nat_lit 0) (fun _ _ s =>
    Nat.succ s) (fun k _ _ s => Nat.add (shortPolyNorm k) s) l
/-- The powers in the coefficients are bounded, and all values are small. -/
noncomputable def termsAdmissible (dz de : Nat) (P : Nat → PackParams) (l : ShortTerms) : Bool :=
    ShortTerms.rec true (fun L _ s => lazyAnd (smallLabel P L) s)
  (fun k L _ s => lazyAnd (degreesLe k dz de) (lazyAnd (smallLabel P L) s)) l
/-- The set of the groups in which one of the labels has a value. -/
noncomputable def termGroups (l : ShortTerms) : Nat := ShortTerms.rec (nat_lit 0) (fun L _ s =>
    Nat.lor (labelGroups L) s) (fun _ L _ s => Nat.lor (labelGroups L) s) l
/-- A list of groups. -/
inductive GroupList where | z | c (g : Nat) (l : GroupList)
/-- A relation: the terms with positive and with negative coefficients, the groups in which it is
not trivial -/
structure Relation where
  p : ShortTerms
  n : ShortTerms
  g : GroupList
/-- One side of a relation in the group `g`: positive terms with positive values and negative terms
with negative values. -/
noncomputable def relationSide (P : PackParams) (p n : ShortTerms) (g : Nat) : Nat :=
    Nat.add (termSum P p g true) (termSum P n g false)
/-- The set of the groups of a list, one bit for each. -/
noncomputable def listedGroups (l : GroupList) : Nat := GroupList.rec (nat_lit 0) (fun g _ s =>
    Nat.lor (twoPow g) s) l
/-- The parameters fit together; `dz` and `de` bound the powers in the coefficients -/
noncomputable def paramsAdmissible (dz de : Nat) (P : PackParams) : Bool :=
    lazyAnd (Nat.ble (Nat.succ P.ht) P.w) (lazyAnd (Nat.blt (Nat.mul P.nr (twoPow P.ht))
    (twoPow (Nat.pred P.w)))
  (lazyAnd (Nat.ble (Nat.add P.zm dz) P.nz) (lazyAnd (Nat.ble (Nat.add P.em de) P.nh)
      (Nat.blt 0 P.ts))))

/-- The test in each listed group, with the parameters of that group; `N` is the norm of the
relation -/
noncomputable def holdsInGroups (dz de : Nat) (P : Nat → PackParams) (N : Nat) (p n : ShortTerms)
    (l : GroupList) : Bool := GroupList.rec true (fun g _ s =>
  lazyAnd (lazyAnd (paramsAdmissible dz de (P g)) (lazyAnd (Nat.ble N (P g).nr)
      (Nat.beq (relationSide (P g) p n g) (relationSide (P g) n p g)))) s) l
/-- The test of a relation: all values lie in their boxes, no group is forgotten, and the relation
holds in each listed group -/
noncomputable def checkRelation (dz de : Nat) (P : Nat → PackParams) (r : Relation) : Bool :=
    Relation.rec (fun p n l => lazyAnd (termsAdmissible dz de P p) (lazyAnd (termsAdmissible dz de P
    n)
  (lazyAnd (Nat.beq (Nat.lor (Nat.lor (termGroups p) (termGroups n)) (listedGroups l)) (listedGroups
      l)) (holdsInGroups dz de P (Nat.add (termNorm p) (termNorm n)) p n l)))) r
/-- All relations of a list pass the test. -/
noncomputable def checkRelations (dz de : Nat) (P : Nat → PackParams) (l : List Relation) : Bool :=
    List.rec true (fun r _ s => lazyAnd (checkRelation dz de P r) s) l

/-! ### The test of a relation, one group of columns at a time -/

/-- The powers in the coefficients are bounded. -/
noncomputable def shortDegreesLe (dz de : Nat) (l : ShortTerms) : Bool := ShortTerms.rec true
    (fun _ _ s => s)
  (fun k _ _ s => lazyAnd (degreesLe k dz de) s) l

/-- The listed groups are below `G`, their parameters fit, and the norm `N` of the relation is
small. -/
noncomputable def groupsAdmissible (dz de : Nat) (P : Nat → PackParams) (G N : Nat) (l : GroupList)
    : Bool := GroupList.rec true (fun g _ s =>
  lazyAnd (lazyAnd (Nat.ble (Nat.succ g) G) (lazyAnd (paramsAdmissible dz de (P g))
      (Nat.ble N (P g).nr))) s) l

/-- The part of the test without large numbers. -/
noncomputable def checkRelationShape (dz de : Nat) (P : Nat → PackParams) (G : Nat) (r : Relation) :
    Bool := Relation.rec (fun p n l =>
  lazyAnd (shortDegreesLe dz de p) (lazyAnd (shortDegreesLe dz de n)
      (lazyAnd (Nat.beq (Nat.lor (Nat.lor (termGroups p) (termGroups n)) (listedGroups l))
      (listedGroups l))
    (groupsAdmissible dz de P G (Nat.add (termNorm p) (termNorm n)) l)))) r

/-- The entries for the group `g` lie in the box of this group. -/
noncomputable def smallInGroup (P : PackParams) (g : Nat) (l : GroupValues) : Bool :=
    GroupValues.rec true (fun g' h _ v _ s =>
  Bool.rec s (lazyAnd (smallNumber P h v) s) (Nat.beq g' g)) l
/-- The value of the label in the group `g` fits the parameters `P`. -/
noncomputable def smallLabelInGroup (P : PackParams) (g : Nat) (L : Label) : Bool :=
    Label.rec (fun _ _ vs => smallInGroup P g vs) L
/-- The values of all labels in the group `g` fit the parameters `P`. -/
noncomputable def smallTermsInGroup (P : PackParams) (g : Nat) (l : ShortTerms) : Bool :=
    ShortTerms.rec true (fun L _ s => lazyAnd (smallLabelInGroup P g L) s)
  (fun _ L _ s => lazyAnd (smallLabelInGroup P g L) s) l

/-- The group `g` is listed. -/
noncomputable def isListedGroup (g : Nat) (l : GroupList) : Bool := GroupList.rec false
    (fun g' _ s => Bool.rec s true (Nat.beq g' g)) l

/-- The part of the test for the group `g`. -/
noncomputable def checkRelationInGroup (P : Nat → PackParams) (g : Nat) (r : Relation) : Bool :=
    Relation.rec (fun p n l => Bool.rec true
  (lazyAnd (smallTermsInGroup (P g) g p) (lazyAnd (smallTermsInGroup (P g) g n)
      (Nat.beq (relationSide (P g) p n g) (relationSide (P g) n p g)))) (isListedGroup g l)) r

end QED.Algebra.RatCert.Replay

end
