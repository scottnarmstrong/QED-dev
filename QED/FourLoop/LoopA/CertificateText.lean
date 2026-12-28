/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Certificate
public import QED.FourLoop.LoopB.LabelSeedText
public import QED.FourLoop.LoopB.LabelProved
public meta import QED.FourLoop.LoopA.RowTable
public meta import QED.FourLoop.LoopB.LabelSeedText
public meta import QED.FourLoop.LoopB.LabelProved

/-!
# The certificates of the two families, from a text

The commands of this file compute definitions. Nothing has to be trusted here: the tests of
`Certificate.lean` compare the definitions with the statement.

* `mass_side s "…"`: the combination `s : Side` with the labels and coefficients of the text. The
  text has for each label its hexadecimal digits with a colon, and then words `i.j=c` for the terms
  `c T ^ i (d - 4) ^ j` of its coefficient;
* `mass_tables V W H D S c mv labels "k₁i₁j₁ …"`: the shared tables `V : SysTab` with the box
  `W H D S` and the bound `2 ^ c` for the coefficients of the blocks. The text has the relations of
  integration by parts, by the family `k`, the loop momentum `i` and the vector `j`; `mv` is the
  table of moves, and `labels` has the packed labels of the functions. The further blocks are the
  derivatives of all functions. With names `s₀ s₁ …` at the end, they are these combinations;
* `mass_proved V u "c₁ ;; c₂ ;; …"`: the certificates `V.n` of the text, and for each one the
  theorem `n_ok : OrdCert.Ok label X M V u V.n`. The names `label`, `X` and `M` are those of the
  namespace in which the command stands.

The text of a certificate is that of `system_proved` with several orders in `d - 4`:
`orders n k name g₀ j=p … ; seed: r=p …`. Here every multiplier is `p₀/p₁/…`, which stands for
`∑ j, p_j (d - 4) ^ (j - k)`, and `p_j` has the coefficients `a,b,c,…` of the powers of `T`. The
words `j=p` in front of the semicolon are the functions, and the words behind it are the relations
`ij` and the moves `mk` at the seeds. A seed is the difference to the seed before, with the base 64.
A name `d<i>` stands for the derivative of the function `i`. Any other name stands for the
combination `s₀ + (d - 4) (s₁ + …)` of all further blocks.
-/

public meta section

namespace QED.FourLoop.LoopA.Families.Text

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE intE listE prodE pairE
open QED.FourLoop.LoopB QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.NumberB
  QED.FourLoop.LoopB.NumberB.Text QED.FourLoop.LoopB.NumberB.Orders
open QED.FourLoop.LoopA.Families

/-! ### The shared tables -/

/-- The derivative of the label `κ` in the mass: labels and coefficients, as in `slopeSide`. -/
def slope (κ : ℕ) : List (ℕ × Option ℤ) :=
  (κ, none) :: (((loops.getD (κ / 16 ^ 14) []).filter fun h => κ / 16 ^ h % 16 != 6).map fun h =>
    (κ + 16 ^ h, some (6 - ((κ / 16 ^ h % 16 : ℕ) : ℤ))))

/-- The label belongs to a sector whose integrals vanish. -/
def isZero (L : ℕ) : Bool :=
  let m := (L + 4803839602528529) &&& 1080873293068142728
  (masks.getD (m >>> 56) []).any fun z => m &&& z == 0

/-- The type of the coefficients in a combination of labels. -/
def polyT : Expr :=
  let n := mkConst ``Nat
  mkApp (mkConst ``List [.zero]) (prodE n (prodE n (mkConst ``Int)))

/-- `mass_side s "…"`, see the head of the file. -/
elab "mass_side " s:ident t:str : command => do
  let n := (← getCurrNamespace) ++ s.getId
  let mut l : Array (ℕ × Array (ℕ × ℕ × ℤ)) := #[]
  for w in words t.getString do
    if w.endsWith ":" then l := l.push (hexOf (w.dropEnd 1).toString, #[]) else
      let [e, c] := w.splitOn "=" | throwErrorAt t "wrong word {w}"
      let [i, j] := e.splitOn "." | throwErrorAt t "wrong word {w}"
      if l.isEmpty then throwErrorAt t "there is no label in front of {w}"
      l := l.modify (l.size - 1) fun u => (u.1, u.2.push (i.toNat!, j.toNat!, c.toInt!))
  let N := mkConst ``Nat
  let Z := mkConst ``Int
  let v := listE (prodE N polyT) (l.toList.map fun u => pairE N polyT (natE u.1) <|
    listE (prodE N (prodE N Z)) (u.2.toList.map fun a =>
      pairE N (prodE N Z) (natE a.1) (pairE N Z (natE a.2.1) (intE a.2.2))))
  liftCoreM <| addDef n (mkConst ``Side) v
  logInfo m!"{l.size} labels"

/-- An integer. -/
def intOf (e : Expr) : CoreM ℤ := do
  match e.getAppFnArgs with
  | (``Int.ofNat, #[n]) => return ((← natOf n : ℕ) : ℤ)
  | (``Int.negSucc, #[n]) => return -((← natOf n : ℕ) : ℤ) - 1
  | _ => throwError "not an integer"

/-- The labels of a combination with their coefficients `p + p' (d - 4)`. -/
def sideOf (e : Expr) : CoreM (List (ℕ × Pol × Pol)) := do
  (← listOf e).mapM fun u => do
    let #[_, _, κ, c] := u.getAppArgs | throwError "not a label with a coefficient"
    let mut p : Pol := #[]
    let mut p' : Pol := #[]
    for a in ← listOf c do
      let #[_, _, i, r] := a.getAppArgs | throwError "not a term"
      let #[_, _, j, z] := r.getAppArgs | throwError "not a term"
      let i ← natOf i
      let z ← intOf z
      match ← natOf j with
      | 0 => p := addTo p z i #[1]
      | 1 => p' := addTo p' z i #[1]
      | _ => throwError "a power of d - 4 is too large"
    return (← natOf κ, p, p')

/-- `mass_tables V W H D S c mv labels "…" s₀ s₁ …`, see the head of the file. -/
elab "mass_tables " v:ident W:num H:num D:num S:num c:num mv:ident ls:ident r:str
    ss:(ppSpace ident)* : command => do
  let V := (← getCurrNamespace) ++ v.getId
  let mvN ← liftCoreM <| realizeGlobalConstNoOverload mv
  let lsN ← liftCoreM <| realizeGlobalConstNoOverload ls
  liftCoreM do
    let B : Dims := ⟨W.getNat, H.getNat, D.getNat, S.getNat⟩
    let labs ← if (← getConstInfo lsN).type.isConstOf ``Nat then
        unpack <$> natOf (mkConst lsN) else
      (← listOf (mkConst lsN)).toArray.mapM fun e => natOf e
    -- the relations, then the moves, then the blocks
    let mut src : Array (List Tpl → ℕ → Expr) := #[]
    let mut ts : Array (List Tpl) := #[]
    let mut key : Std.HashMap ℕ ℕ := {}
    for w in words r.getString do
      let [k, i, j] := w.toList.map fun c => c.toNat - 48 | throwErrorAt r "wrong word {w}"
      let l := (tplOf (Fin.ofNat 2 k) (5 * i + j)).2.2.map ofTm
      let isD (t : Tpl) := t.k == ``Term.dp || t.k == ``Term.dn
      let c := (l.filter (!isD ·)).length
      let ds := (List.range 14).filterMap fun a =>
        let n := (l.filter fun t => isD t && t.a == 4 * a).length
        if n = 0 then none else some (4 * a, n)
      key := key.insert (2 * (8 * (5 * i + j) + k)) ts.size
      ts := ts.push l
      src := src.push fun _ q => mkAppN (mkConst ``Src.ip)
        #[natE (8 * (5 * i + j) + k), natE q, natE l.length, natE c, digsE ds]
    let mvs ← leavesOf (← valOf mvN)
    for u in mvs.toArray.qsort fun a b => a.n < b.n do
      key := key.insert (2 * u.n + 1) ts.size
      ts := ts.push (← u.terms)
      src := src.push fun l q => mkApp3 (mkConst ``Src.mv) (natE u.n) (natE q) (natE l.length)
    let nR := ts.size
    let mut rnd := 4711
    let mut T : Array Expr := #[]
    let mut Ls : Array Expr := #[]
    for (l, o) in ts.zipIdx do
      Ls := Ls.push (src[o]! l T.size)
      T := T ++ (l.map fun t => t.expr o).toArray
    -- the blocks
    let own ← if ss.isEmpty then
        pure <| labs.toList.map fun κ => (slope κ).map fun (L, a) =>
          (L, (a.elim #[] fun a => #[a] : Pol), (#[] : Pol))
      else ss.toList.mapM fun s => do sideOf (mkConst (← realizeGlobalConstNoOverload s))
    let bl := (labs.toList.map fun κ => [(κ, (#[1] : Pol), (#[] : Pol))]) ++ own
    let mut mx := 0
    let mut o := nR
    for b in bl do
      let mut w := 0
      let q := T.size
      for (κ, p, p') in b do
        rnd := next rnd
        let (e, a) := blockE B κ p p' o (rnd / 2)
        T := T.push e
        w := w + a
        mx := (p ++ p').foldl (fun m a => max m a.natAbs) mx
        for p in [p, p'] do
          for i in [B.S + 1 - B.D:p.size] do
            if p[i]! != 0 then
              throwError "block {o - nR}, label {κ}: the coefficient {p} has a too large power"
      Ls := Ls.push (mkAppN (mkConst ``Src.bk) #[natE (o - nR), natE q, natE b.length, natE w])
      o := o + 1
    if 2 ^ c.getNat ≤ mx then throwErrorAt c "a coefficient of a combination is {mx}"
    let M := ((List.range (2 * B.S)).map fun k =>
      if B.D + k % B.S ≤ B.S then (2 ^ c.getNat - 1) <<< (B.W * k) else 0).sum
    let (T', dT, d) := tableE (mkConst ``ByLabel.Term) (mkConst ``ByLabel.Term.none) T
    if 12 < d then throwError "there are too many terms: {T.size}"
    -- the table of terms has always the depth 12
    let T' := (List.range (12 - d)).foldl (fun e _ => mkApp3 (mkConst ``BT.nd)
      (mkConst ``ByLabel.Term) e (mkApp (mkConst ``BT.nil) (mkConst ``ByLabel.Term))) T'
    let (L', dL, dS) := tableE (mkConst ``Src) (mkConst ``Src.nil) Ls
    let (tT, tB) := tableT (mkConst ``ByLabel.Term)
    let (tL, tC) := tableT (mkConst ``Src)
    let P ← defE (V ++ `box) (mkConst ``QED.Algebra.RowCert.Box) (mkAppN (mkConst ``Box.mk)
      #[natE B.W, natE B.H, natE B.D, natE B.S, natE 2])
    addDef V (mkConst ``SysTab) (mkAppN (mkConst ``SysTab.mk) #[P, natE c.getNat, natE M,
      mkConst mvN, ← defE (V ++ `T) tT T', ← defE (V ++ `dT) tB dT, ← defE (V ++ `L) tL L',
      ← defE (V ++ `dL) tC dL, natE dS, natE T.size, natE nR, natE (o - nR), natE Ls.size])
    addDef (V ++ `sizes) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
      (natsE [labs.size, own.length, 0])
    logInfo m!"{nR} templates, {o - nR} blocks, {T.size} terms, largest coefficient {mx}"

/-! ### The rows -/

/-- The data of a certificate, as a term of the type `SysRows`, with the parts as definitions
below the name `F`. The blocks have the numbers and multipliers `own`, the first with the
multiplier `g₀`, and then `more`, the further parts of the own combination. The relations have the
multipliers of the list `vs`, with `e` orders. The second result has the numbers of rows, places
and labels. -/
def rowsOrdersE (C : Ctx) (F : Name) (e : ℕ) (own more : List (ℕ × Array Pol)) (us : Array RowT)
    (vs : Array (Array Pol)) (rnd : ℕ) : CoreM (Expr × ℕ × ℕ × ℕ) := do
  let B := C.B
  let mut rows : Array (ℕ × ℕ × ℕ × Array Pol) := #[]
  for (u, v) in us.zip vs do
    if u.key.2 then throwError "null combinations are not allowed here"
    let some o := C.key[u.key.1]? | throwError "a relation has no template"
    rows := rows.push (o, u.κ, u.im, v)
  let n := rows.size
  for (k, p) in own ++ more do rows := rows.push (C.nR + k, 0, 0, p)
  let N := rows.size
  -- the labels
  let mut lab : Std.HashMap ℕ (Array ℕ × ℕ) := {}
  let mut Wt := 0
  for ((o, κ, im, p), j) in rows.zipIdx do
    if e < p.size then throwError "the multiplier {p} has more than {e} orders"
    if p.any fun p => B.D < p.size || p.any fun a => 2 ^ (B.H - 1) ≤ a.natAbs then
      throwError "the multiplier {p} does not fit into the box"
    let (q, k) := C.ts[o]!
    for m in [q:q + k] do
      let (img, d, dg, a₀) := C.T[m]!
      let wt := (dg.map fun b => (digit κ b - 6).natAbs).getD a₀
      if wt = 0 then continue
      let L := (if img then im else κ) + o * rn + d
      let (a, u) := lab.getD L (#[], 0)
      lab := lab.erase L
      lab := lab.insert L (a.push ((j + 1) * 2 ^ 20 + m), u + wt)
      Wt := Wt + wt
  let comp := 2 ^ 64 * (2 ^ ((e + 1) * B.W * B.S) - ((List.range e).map fun j =>
    ((List.range B.D).map fun i => 2 ^ (B.H - 1 + B.W * (B.S * j + i))).sum).sum) + 2 ^ 25
  -- the table of rows
  let mut rnd := rnd
  let mut R : Array Expr := #[]
  let rw := mkConst ``ByLabel.Row
  for (o, κ, im, p) in rows do
    rnd := next rnd
    let K := natE (κ + o * rn)
    R := R.push (mkApp4 (mkConst ``ByLabel.Row.mk) (natE κ) K
      (if im = κ then K else natE (im + o * rn)) (natE (multNs B e p rnd + comp)))
  let z := natE 0
  let (R', dR, d) := tableE rw (mkApp4 (mkConst ``ByLabel.Row.mk) z z z z) R
  let (tR, tB) := tableT rw
  -- the lists of the labels
  let la := lab.toArray.qsort fun a b => a.1 < b.1
  let mut nd : Array Expr := #[]
  let mut places := 0
  for (L, a, _) in la do
    let mut x := (N + 1) * 2 ^ 20
    let mut P := 0
    let mut c := 0
    for q in a.qsort (· > ·) do
      P := P + (x - q - 1) * 2 ^ (44 * c)
      x := q
      c := c + 1
    places := places + c
    let k := if isZero (L - 2 ^ 20 * rn) then ``Labs.zer else ``Labs.cons
    nd := nd.push (mkApp3 (mkConst k) (natE L) (natE c) (natE P))
  let mut ls : List Expr := []
  let tL := mkConst ``Labs
  for k in [0:(nd.size + 63) / 64] do
    let l := (nd.extract (64 * k) (64 * k + 64)).foldr (fun f r => mkApp f r) (mkConst ``Labs.nil)
    ls := (← defE (F ++ .mkSimple s!"l{k}") tL l) :: ls
  let g₀ := (own.head?.map (·.2)).getD #[]
  let n₂ := mkConst ``Nat
  let r := mkAppN (mkConst ``SysRows.mk) #[natE (multNs B e g₀ 0),
    listE (prodE n₂ n₂) (more.map fun u => pairE n₂ n₂ (natE u.1) (natE (multNs B e u.2 0))),
    ← defE (F ++ `R) tR R', ← defE (F ++ `dR) tB dR, natE d, natE n, natE N, natE Wt,
    natE (2 ^ 20 * rn - 1), natE la.back!.1,
    ← defE (F ++ `ls) (mkApp (mkConst ``List [.zero]) tL) (listE tL ls.reverse)]
  return (r, n, places, la.size)

/-- Defines the certificate `V.b` with `nn + 1` orders and poles of the order `kk`, from the words
of its text. -/
def addCert (V : Name) (nn kk : ℕ) (ws : List String) : CoreM Unit := do
  let C ← tabOf V
  let (h, t) := (ws.takeWhile (· != ";"), (ws.dropWhile (· != ";")).drop 1)
  let b :: q :: fs := h | throwError "a certificate has no own block"
  let num := if b.startsWith "d" then (b.drop 1).toString.toNat? else none
  let g₀ := polsOf q
  let own := C.K + num.getD 0
  let more := if num.isSome then [] else
    (List.range (C.N - 1)).map fun i => (C.K + i + 1, #[#[]] ++ g₀)
  let fs ← fs.mapM fun w => do
    let [j, p] := w.splitOn "=" | throwError "wrong word {w}"
    return (j.toNat!, polsOf p)
  let F := V ++ .mkSimple b
  let us ← rowsOf C.mv (t.map fun w => (w.splitOn "/").headD "")
  let vs := (t.filter (!·.endsWith ":")).map fun w => polsOf ((w.splitOn "=").getD 1 w)
  let (r, n, places, l) ← rowsOrdersE C F (nn + 1) ((own, g₀) :: fs) more us vs.toArray
    (7919 * (own + 1))
  let nat := mkConst ``Nat
  addDef F (mkConst ``OrdCert) (mkApp3 (mkConst ``OrdCert.mk) (natE nn) (natE kk) <|
    mkApp3 (mkConst ``SysCert.mk) (natE own)
    (listE (prodE nat nat) (fs.map fun u =>
      pairE nat nat (natE u.1) (natE (multNs C.B (nn + 1) u.2 0)))) r)
  logInfo m!"{b}: {n} rows, {fs.length} functions, {places} places, {l} labels"

/-- `mass_proved V u "…"`, see the head of the file. -/
elab "mass_proved " v:ident ppSpace u:term:max ppSpace s:str : command => do
  let cs := certsOf (words s.getString)
  let V ← liftCoreM <| realizeGlobalConstNoOverload v
  for c in cs do
    let "orders" :: n :: k :: ws := c | throwErrorAt s "a certificate has no orders"
    let (some n, some k) := (n.toNat?, k.toNat?) | throwErrorAt s "wrong orders"
    let b :: _ := ws | throwErrorAt s "a certificate has no name"
    match fullSeeds ws with
    | .ok ws => liftCoreM <| addCert V n k ws
    | .error e => throwErrorAt s e
    let q := mkIdentFrom s (v.getId ++ .mkSimple b)
    let ok := mkIdentFrom s (.mkSimple s!"{b}_ok")
    elabCommand (← `(theorem $ok : OrdCert.Ok $(mkIdent `label) $(mkIdent `X) $(mkIdent `M) $v $u
      $q := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩))

end QED.FourLoop.LoopA.Families.Text

end
