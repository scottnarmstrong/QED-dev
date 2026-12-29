/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.MeanFun
public import QED.Algebra.RatCert.StoredFast
public meta import Lean.Elab.Command

/-!
# The data of a sector from a text

The commands of this file write the constants that the tests of `Replay`, `MeanFun` and `StoredFast`
use. Each line of a text gives one constant, one expression with a name in the text, or one entry of
a list. Its words are separated by a space, and two spaces separate several such lines that are
written as one. Every constant goes through the kernel with `addDecl`. A line or an entry that
cannot be read is an error. Nothing has to be trusted here: the tests say what the constants are.

Fields of an entry are separated by commas, entries by semicolons, and `-` is the empty list. A long
number is a list of pieces of 1000 bits, the lowest first, separated by commas. A name after `^` is
a name in the namespace above the present one; other names belong to the text.

* `path_common "…"`: what all sectors use. The lines are
  `F name p n dz de` (a factor, its terms with positive and with negative coefficients `r,i,j` for
  `r z ^ i (d - 4) ^ j`, its degrees),
  `T name host up:a:b:p:n …` (a relation of integration by parts),
  `M name la v li moves c0 D s,r,b,k …` (a change of the loop momenta) and
  `Z name host mask` (a zero sector).
  The definitions `factors`, `templates`, `changes` and `zeroSectors` give the constant with a
  number, and `factorTree`, … are the trees behind them.
* `path_values "…"`: blocks of digits `b name b z l1 l2 number` and the functions of a label
  `V name n number blocks…`.
* `path_sector "…"`: the data of a sector. Besides `b` and `V` the lines are
  `P w nz nh ht zm em ts nr` (parameters of a group of columns), `E dz de` (bounds of the powers in
  the coefficients), `C name w nz` (digits of a class of groups), `w name f k v b` (the power `k` of
  the factor `f`), `i name r b powers` (a cofactor),
  `j name cofactor powers` (a cofactor with more powers), `G number` (the lanes of a group),
  `u name b z l1 l2 blocks…` (blocks of the same shape, one after the other),
  `a value label functions group class sign lanes lanes` (a stored label in a group; its value gets
  a name), `A …` (the same without a name), `t label functions` (end of a stored label),
  `l name id key g,h,s,v …` (a label with its values), `k name poly` (a coefficient),
  `p i terms terms` (the terms of a relation without the label that it gives),
  `x value i kp kn g s` (the value of this label in a group, by an exact division),
  `r name i label kp kn groups` (a relation),
  `q relation template seed K ps ns al be sw steps…` (its meaning) and
  `O relations…` (the order of the relations and of their meanings in the lists).
  The lists are `relations`, `sources` and `storedLabels`, the parameters are `params`, and
  `laneTable` has the lanes of the groups.
  The lines `w`, `i`, `j`, `u`, `a`, `x`, `k` and `p` give no constant: their expression stands at
  each place where the text uses the name.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Command

/-- The lines of a text; two spaces separate lines that are written as one. -/
def entries (s : String) : List String :=
  ((s.splitOn "\n").flatMap (·.splitOn "  ")).filter (!·.isEmpty)

/-- The number with the pieces `a, …, b - 1` of 1000 bits. -/
partial def join (l : Array Nat) (a b : Nat) : Nat :=
  if b ≤ a + 1 then l.getD a 0 else
    let m := (a + b) / 2
    join l a m + (join l m b) <<< (1000 * (m - a))

/-- A natural number. -/
def nat (s : String) : CoreM Nat := match s.toNat? with
  | some n => pure n
  | none => throwError "not a number: {s}"

/-- A long number as an expression. -/
def big (s : String) : CoreM Expr := do
  let l ← (s.splitOn ",").toArray.mapM nat
  return mkRawNatLit (join l 0 l.size)

/-- A number as an expression. -/
def lit (s : String) : CoreM Expr := return mkRawNatLit (← nat s)

/-- `0` or `1` as a truth value. -/
def bool (s : String) : CoreM Expr := match s with
  | "0" => pure (mkConst ``Bool.false)
  | "1" => pure (mkConst ``Bool.true)
  | _ => throwError "not 0 or 1: {s}"

/-- A constant of the tests. -/
def F (s : String) : Expr := mkConst (`QED.Algebra.RatCert.Replay ++ .mkSimple s)

/-- The constructor `t` of the type `s` of the tests. -/
def q (s t : String) : Expr := mkConst (`QED.Algebra.RatCert.Replay ++ .mkSimple s ++ .mkSimple t)

/-- A list. -/
def listOf (T : Expr) (a : Array Expr) : Expr :=
  a.foldr (fun a b => mkApp3 (mkConst ``List.cons [.zero]) T a b)
    (mkApp (mkConst ``List.nil [.zero]) T)

/-- The type of the lists. -/
def listType (T : Expr) : Expr := mkApp (mkConst ``List [.zero]) T

/-- Adds a definition. Other files can evaluate it. -/
def addDef (n : Name) (t v : Expr) : CoreM Unit :=
  addDecl (forceExpose := true) (.defnDecl
    { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe })

/-- A list of lists of at most 200 entries. -/
def many (n : Name) (t : Expr) (a : Array Expr) : CoreM Unit := do
  let mut ps : Array Expr := #[]
  for i in [0:(a.size + 199) / 200] do
    let m := n ++ .mkSimple s!"part{i}"
    addDef m (listType t) (listOf t (a.extract (200 * i) (200 * i + 200)))
    ps := ps.push (mkConst m)
  addDef n (listType (listType t)) (listOf (listType t) ps)

/-- Entries with the fields separated by `sep`, from the last one to the first one. -/
def fields (l : List String) (sep : String) (z : Expr)
    (f : List String → Expr → CoreM Expr) : CoreM Expr :=
  l.foldrM (fun x e => f (x.splitOn sep) e) z

/-- The entries between semicolons. -/
def semi (s : String) : List String := if s == "-" then [] else s.splitOn ";"

/-- The error for something that cannot be read. -/
def bad {α : Type} (l : List String) : CoreM α := throwError "cannot read {l}"

/-- A coefficient. -/
def mo (s : String) : CoreM Expr := fields (semi s) "," (q "ShortPoly" "z") fun
  | [r, i, j], e => return mkAppN (q "ShortPoly" "c") #[← lit r, ← lit i, ← lit j, e]
  | l, _ => bad l

/-- A linear form in the digits of a label. -/
def digits (s : String) : CoreM Expr := fields (semi s) "," (q "DigitForm" "z") fun
  | [a, b], e => return mkApp3 (q "DigitForm" "c") (← lit a) (← lit b) e
  | l, _ => bad l

/-- The tree with the entries `i, i + s, i + 2 s, …` of a list. -/
partial def tree (T : Expr) (a : Array Expr) (i s : Nat) : Expr := match a[i]? with
  | none => mkApp (q "LookupTree" "nil") T
  | some v => mkApp4 (q "LookupTree" "node") T v (tree T a (i + s) (2 * s))
      (tree T a (i + 2 * s) (2 * s))

/-- See the head of the file. -/
elab "path_common " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut ts : Array Expr := #[]
  let mut ms : Array Expr := #[]
  let mut zs : Array Expr := #[]
  let mut fs : Array Expr := #[]
  let decl (n t : String) (e : Expr) : CoreM Expr := do
    addDef (ns ++ .mkSimple n) (F t) e
    return mkConst (ns ++ .mkSimple n)
  for l in entries s.getString do
    match l.splitOn " " with
    | ["F", n, p, m, dz, de] =>
      fs := fs.push (← decl n "Factor"
        (mkAppN (q "Factor" "mk") #[← mo p, ← mo m, ← lit dz, ← lit de]))
    | "T" :: n :: h :: t =>
      let e ← fields t ":" (q "TemplateTerms" "z") fun
        | [u, a, b, p, m], e => return (mkAppN (q "TemplateTerms" "c")
            #[← lit u, ← lit a, ← lit b, ← digits p, ← digits m, e])
        | l, _ => bad l
      ts := ts.push (← decl n "Template" (mkApp2 (q "Template" "mk") (← lit h) e))
    | ["Z", n, h, m] =>
      zs := zs.push (← decl n "ZeroSector" (mkApp2 (q "ZeroSector" "mk") (← lit h) (← lit m)))
    | "M" :: n :: la :: v :: li :: pm :: c0 :: D :: t =>
      let p ← fields (semi pm) "," (q "DigitMoves" "z") fun
        | [m, d, u], e => return mkAppN (q "DigitMoves" "c") #[← lit m, ← lit d, ← lit u, e]
        | l, _ => bad l
      let e ← fields t "," (q "MoveTerms" "z") fun
        | [s, r, b, k], e => return (mkAppN (q "MoveTerms" "c")
            #[← bool s, ← lit r, ← lit b, ← lit k, e])
        | l, _ => bad l
      ms := ms.push (← decl n "MomentumChange" (mkAppN (q "MomentumChange" "mk")
        #[← lit la, ← lit v, ← lit li, p, ← lit c0, ← lit D, e]))
    | l => bad l
  let trees (n m t : String) (a : Array Expr) : CoreM Unit := do
    let some d := a[0]? | throwError "no entries for {n}"
    addDef (ns ++ .mkSimple m) (mkApp (F "LookupTree") (F t)) (tree (F t) a 0 1)
    addDef (ns ++ .mkSimple n) (mkForall `i .default (mkConst ``Nat) (F t))
      (mkApp3 (q "LookupTree" "get") (F t) d (mkConst (ns ++ .mkSimple m)))
  trees "templates" "templateTree" "Template" ts
  trees "changes" "changeTree" "MomentumChange" ms
  trees "zeroSectors" "zeroSectorTree" "ZeroSector" zs
  trees "factors" "factorTree" "Factor" fs

/-- What the lines of a sector have given so far. -/
structure State where
  /-- names of definitions -/
  names : Std.HashSet String := {}
  /-- names that stand for an expression -/
  loc : Std.HashMap String Expr := {}
  /-- parameters of the groups -/
  params : Array Expr := #[]
  /-- lanes of the groups -/
  lanes : Array Expr := #[]
  /-- the groups of the present stored label -/
  groups : Array (String × (Expr → Expr)) := #[]
  /-- meanings of the relations, by the name of the relation -/
  meanings : Std.HashMap String Expr := {}
  /-- relations -/
  relations : Array Expr := #[]
  /-- meanings of the relations in the same order -/
  sources : Array Expr := #[]
  /-- stored labels -/
  stored : Array Expr := #[]

/-- The constant with a name. -/
def State.const (S : State) (ns : Name) (s : String) : CoreM Expr := do
  if let some e := S.loc[s]? then return e
  if s.startsWith "^" then
    let n := ((s.drop 1).toString.splitOn ".").foldl (fun n x => n ++ .mkSimple x) ns.getPrefix
    unless (← getEnv).contains n do throwError "unknown constant {n}"
    return mkConst n
  unless S.names.contains s do throwError "unknown name {s}"
  return mkConst (ns ++ .mkSimple s)

/-- Adds a definition with the type `t` of the tests. -/
def State.decl (S : State) (ns : Name) (n t : String) (e : Expr) : CoreM State := do
  if S.loc.contains n then throwError "the name {n} is used twice"
  addDef (ns ++ .mkSimple n) (F t) e
  return { S with names := S.names.insert n }

/-- Gives an expression a name in the text, without a constant. -/
def State.keep (S : State) (n : String) (e : Expr) : CoreM State := do
  if S.loc.contains n || S.names.contains n then throwError "the name {n} is used twice"
  return { S with loc := S.loc.insert n e }

/-- The terms of a relation. -/
def State.terms (S : State) (ns : Name) (p : String) : CoreM Expr :=
  fields (semi p) "," (q "ShortTerms" "z") fun
    | ["o", d], e => return mkApp2 (q "ShortTerms" "o") (← S.const ns d) e
    | [a, d], e => return mkApp3 (q "ShortTerms" "c") (← S.const ns a) (← S.const ns d) e
    | l, _ => bad l

/-- The lanes of a stored label. -/
def State.storedLanes (S : State) (ns : Name) (p : String) : CoreM Expr :=
  fields (semi p) "," (q "StoredLanes" "z") fun
    | [d, p, B, r, i], e => return (mkAppN (q "StoredLanes" "c")
        #[← lit d, ← lit p, ← S.const ns B, ← lit r, ← S.const ns i, e])
    | l, _ => bad l

/-- The parameters of the group `g`. -/
def paramsOf (ns : Name) (g : String) : CoreM Expr :=
  return mkApp (mkConst (ns ++ `params)) (← lit g)

/-- The difference of two natural numbers, or one of them. -/
def subE (a b : Expr) : Expr := mkApp2 (mkConst ``Nat.sub) a b

/-- Lines with blocks and functions. -/
def valueLine (ns : Name) (S : State) : List String → CoreM State
  | ["b", n, b, z, l1, l2, x] => do
    S.decl ns n "DigitBlock" (mkAppN (q "DigitBlock" "mk")
      #[← lit b, ← lit z, ← lit l1, ← lit l2, ← big x])
  | "V" :: n :: k :: x :: bs => do
    let B ← fields bs "," (q "DigitBlocks" "z") fun
      | [b], e => return mkApp2 (q "DigitBlocks" "c") (← S.const ns b) e
      | l, _ => bad l
    S.decl ns n "StoredValue" (mkApp3 (q "StoredValue" "mk") (← lit k) B (← big x))
  | l => bad l

/-- Lines with parameters, powers, cofactors and large blocks. -/
def baseLine (ns : Name) (S : State) : List String → CoreM State
  | ["P", w, nz, nh, ht, zm, em, t, nr] => do
    let a ← [w, nz, nh, ht, zm, em, t, nr].mapM lit
    return { S with params := S.params.push (mkAppN (q "PackParams" "mk") a.toArray) }
  | ["E", dz, de] => do
    addDef (ns ++ `degZ) (mkConst ``Nat) (← lit dz)
    addDef (ns ++ `degE) (mkConst ``Nat) (← lit de)
    addDef (ns ++ `paramList) (listType (F "PackParams")) (listOf (F "PackParams") S.params)
    let some d := S.params[0]? | throwError "no parameters"
    addDef (ns ++ `params) (mkForall `g .default (mkConst ``Nat) (F "PackParams"))
      (mkApp2 (F "paramsAt") d (mkConst (ns ++ `paramList)))
    return S
  | ["C", n, w, nz] => do
    S.decl ns n "DigitClass" (mkApp2 (q "DigitClass" "mk") (← lit w) (← lit nz))
  | ["w", n, f, k, v, b] => do
    S.keep n (mkAppN (q "FactorPower" "mk")
      #[← lit f, ← lit k, ← big v, ← lit b])
  | ["i", n, r, b, t] => do
    let e ← fields (semi t) "," (mkApp2 (q "Cofactor" "o") (← lit r) (← lit b)) fun
      | [x], e => return mkApp2 (q "Cofactor" "c") (← S.const ns x) e
      | l, _ => bad l
    S.keep n e
  | ["j", n, i, t] => do
    let e ← fields (semi t) "," (← S.const ns i) fun
      | [x], e => return mkApp2 (q "Cofactor" "c") (← S.const ns x) e
      | l, _ => bad l
    S.keep n e
  | "u" :: n :: b :: z :: l1 :: l2 :: bs => do
    let B ← bs.toArray.mapM (S.const ns)
    S.keep n (mkAppN (q "DigitBlock" "mk") #[← lit b, ← lit z, ← lit l1, ← lit l2,
      mkApp (F "joinBlocks") (listOf (F "DigitBlock") B)])
  | ["G", x] => return { S with lanes := S.lanes.push (← big x) }
  | l => valueLine ns S l

/-- Lines with labels. -/
def labelLine (ns : Name) (S : State) : List String → CoreM State
  | ["a", n, L, V, g, cl, pos, p, m] => do
    let p' ← S.storedLanes ns p
    let m' ← S.storedLanes ns m
    let cl' ← S.const ns cl
    let C := mkApp (F "C") (← paramsOf ns g)
    let v ← S.const ns V
    let x := mkAppN (F "lanesValue") #[v, cl', C, mkConst ``true, p']
    let y := mkAppN (F "lanesValue") #[v, cl', C, mkConst ``false, m']
    let e := if m == "-" then x else if p == "-" then y else
      if pos == "1" then subE x y else subE y x
    let g' ← lit g
    let f := fun e => mkAppN (q "StoredGroups" "c") #[g', cl', p', m', e]
    return { S with loc := S.loc.insert n e, groups := S.groups.push (L, f) }
  | ["A", L, g, cl, p, m] => do
    let p' ← S.storedLanes ns p
    let m' ← S.storedLanes ns m
    let cl' ← S.const ns cl
    let g' ← lit g
    let f := fun e => mkAppN (q "StoredGroups" "c") #[g', cl', p', m', e]
    return { S with groups := S.groups.push (L, f) }
  | ["t", L, V] => do
    unless S.groups.all (·.1 == L) do throwError "values of another label at {L}"
    let G := S.groups.foldr (fun u e => u.2 e) (q "StoredGroups" "z")
    let t := mkApp3 (q "StoredLabel" "mk") (← S.const ns L) (← S.const ns V) G
    return { S with stored := S.stored.push t, groups := #[] }
  | "l" :: n :: id :: key :: t => do
    let e ← fields t "," (q "GroupValues" "z") fun
      | [g, h, s, v], e => return (mkAppN (q "GroupValues" "c")
          #[← lit g, ← lit h, ← bool s, ← S.const ns v, e])
      | l, _ => bad l
    S.decl ns n "Label" (mkApp3 (q "Label" "mk") (← lit id) (← lit key) e)
  | l => baseLine ns S l

/-- Lines with relations. -/
def relationLine (ns : Name) (S : State) : List String → CoreM State
  | ["k", n, p] => return { S with loc := S.loc.insert n (← mo p) }
  | ["p", i, p, n] => do
    let l := S.loc.insert ("P" ++ i) (← S.terms ns p)
    return { S with loc := l.insert ("N" ++ i) (← S.terms ns n) }
  | ["x", n, i, a, b, g, s] => do
    let P ← paramsOf ns g
    let cv (x : String) : CoreM Expr := if x == "-" then lit "0" else if x == "o" then lit "1" else
      return mkApp2 (F "shortPolyNumber") P (← S.const ns x)
    let A ← cv a
    let B ← cv b
    let d := if b == "-" then A else if a == "-" then B else
      mkApp2 (mkConst ``Nat.add) (subE A B) (subE B A)
    let p ← S.const ns ("P" ++ i)
    let m ← S.const ns ("N" ++ i)
    let x := mkAppN (F "relationSideFast") #[P, p, m, ← lit g]
    let y := mkAppN (F "relationSideFast") #[P, m, p, ← lit g]
    let e := if s == "1" then subE x y else subE y x
    let one := (a == "o" && b == "-") || (a == "-" && b == "o")
    return { S with loc := S.loc.insert n (if one then e else mkApp2 (mkConst ``Nat.div) e d) }
  | ["r", n, i, L, kp, kn, gs] => do
    let g (k T : String) : CoreM Expr := do
      let t ← S.const ns (T ++ i)
      if k == "-" then return t
      if k == "o" then return mkApp2 (q "ShortTerms" "o") (← S.const ns L) t
      return mkApp3 (q "ShortTerms" "c") (← S.const ns k) (← S.const ns L) t
    let G ← fields (semi gs) "," (q "GroupList" "z") fun
      | [x], e => return mkApp2 (q "GroupList" "c") (← lit x) e
      | l, _ => bad l
    S.decl ns n "Relation" (mkApp3 (q "Relation" "mk") (← g kp "P") (← g kn "N") G)
  | "q" :: r :: t :: x :: K :: ps :: nn :: al :: be :: sw :: hs => do
    let H ← fields hs "/" (q "TermSteps" "z") fun
      | ["n"], e => return mkApp (q "TermSteps" "n") e
      | [c, z], e => do
        unless c == "o" || c == "k" || c == "m" do throwError "unknown step {c}"
        return mkApp2 (q "TermSteps" c) (← lit z) e
      | l, _ => bad l
    let m := mkAppN (q "RelationSource" "mk") #[← S.const ns r, ← lit t, ← lit x, H, ← lit K,
      ← lit ps, ← lit nn, ← lit al, ← lit be, ← bool sw]
    return { S with meanings := S.meanings.insert r m }
  | "O" :: rs => do
    let R ← rs.toArray.mapM (S.const ns)
    let Q ← rs.toArray.mapM fun r => do
      let some m := S.meanings[r]? | throwError "no meaning of {r}"
      return m
    unless R.size == S.meanings.size do throwError "{S.meanings.size} meanings, {R.size} relations"
    return { S with relations := R, sources := Q }
  | l => labelLine ns S l

/-- See the head of the file. -/
elab "path_values " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut S : State := {}
  for l in entries s.getString do
    S ← valueLine ns S (l.splitOn " ")

/-- See the head of the file. -/
elab "path_sector " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut S : State := {}
  for l in entries s.getString do
    S ← relationLine ns S (l.splitOn " ")
  unless S.groups.isEmpty do throwError "values without a label"
  addDef (ns ++ `laneTable) (listType (mkConst ``Nat)) (listOf (mkConst ``Nat) S.lanes)
  many (ns ++ `relations) (F "Relation") S.relations
  many (ns ++ `sources) (F "RelationSource") S.sources
  many (ns ++ `storedLabels) (F "StoredLabel") S.stored

end QED.FourLoop.GroupV.Path.Text

end
