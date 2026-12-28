/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelHigher
public import QED.FourLoop.LoopB.LabelText
public meta import QED.FourLoop.LoopB.LabelText

/-!
# The rows of a certificate with several orders in `d - 4`, from a short text

`system_rows_orders V n k "…"` defines a certificate `OrdCert` for the tables `V`, whose
multipliers have the orders from `-k` to `n - k` in `d - 4`. Nothing has to be trusted here:
the tests of `LabelHigher.lean` compare the definitions with the statement.

The text is that of `system_rows`, see `LabelText.lean`, with two differences.
* Every multiplier is `p₀/p₁/…`, which stands for `∑ j, p_j (d - 4) ^ (j - k)`. The last parts may
  be missing. The first `k` parts of the common factor and of the functions have to be zero.
* Null combinations are not allowed.

A label that converges may keep terms of a positive order in `d - 4`. It is not named in the text.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Orders

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE intE listE prodE pairE
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.NumberB.Text

/-- The number for the polynomial `∑ j < e, p_j (d - 4) ^ j` and a tag. -/
def multNs (B : Dims) (e : ℕ) (ps : Array Pol) (tag : ℕ) : ℕ := Id.run do
  let mut a : ℤ := 0
  for j in [0:e] do
    let p := ps.getD j #[]
    for i in [0:B.D] do
      a := a + (p.getD i 0 + 2 ^ (B.H - 1)) * 2 ^ (B.W * (B.S * j + i))
  return (a * 2 ^ 64).toNat + tag % 2 ^ 24

/-- The data of a certificate, as a term of the type `SysRows`, with the parts as definitions
below the name `F`. The blocks have the numbers and multipliers `own`, the first with the
multiplier `g₀`, and the relations have the multipliers of the list `vs`, with `e` orders. The
second result has the numbers of rows, places and labels. -/
def rowsOrdersE (C : Ctx) (F : Name) (e : ℕ) (own : List (ℕ × Array Pol)) (us : Array RowT)
    (vs : Array (Array Pol)) (rnd : ℕ) : CoreM (Expr × ℕ × ℕ × ℕ) := do
  let B := C.B
  let mut rows : Array (ℕ × ℕ × ℕ × Array Pol) := #[]
  for (u, v) in us.zip vs do
    if u.key.2 then throwError "null combinations are not allowed here"
    let some o := C.key[u.key.1]? | throwError "a relation has no template"
    rows := rows.push (o, u.κ, u.im, v)
  let n := rows.size
  for (k, p) in own do rows := rows.push (C.nR + k, 0, 0, p)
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
    listE (prodE n₂ n₂) [],
    ← defE (F ++ `R) tR R', ← defE (F ++ `dR) tB dR, natE d, natE n, natE N, natE Wt,
    natE (2 ^ 20 * rn - 1), natE la.back!.1,
    ← defE (F ++ `ls) (mkApp (mkConst ``List [.zero]) tL) (listE tL ls.reverse)]
  return (r, n, places, la.size)

/-- The polynomials of the word `p₀/p₁/…`. -/
def polsOf (w : String) : Array Pol := ((w.splitOn "/").map polyOf).toArray

/-- See the head of the file. -/
elab "system_rows_orders " v:ident nn:num kk:num s:str : command => liftCoreM do
  let V ← realizeGlobalConstNoOverload v
  let C ← readTab V
  let ws := words s.getString
  let (h, t) := (ws.takeWhile (· != ";"), (ws.dropWhile (· != ";")).drop 1)
  let b :: q :: fs := h | throwErrorAt s "no own block"
  let i := (b.drop 1).toString.toNat!
  let k := if b.startsWith "d" then C.K + i else C.K + C.N
  let fs ← fs.mapM fun w => do
    let [j, p] := w.splitOn "=" | throwErrorAt s "wrong word {w}"
    return (j.toNat!, polsOf p)
  let F := V ++ .mkSimple b
  let us ← rowsOf C.mv (t.map fun w => (w.splitOn "/").headD "")
  let vs := (t.filter (!·.endsWith ":")).map fun w => polsOf ((w.splitOn "=").getD 1 w)
  let (r, n, places, l) ← rowsOrdersE C F (nn.getNat + 1) ((k, polsOf q) :: fs) us vs.toArray
    (7919 * (k + 1))
  let nat := mkConst ``Nat
  addDef F (mkConst ``OrdCert) (mkApp3 (mkConst ``OrdCert.mk) (natE nn.getNat) (natE kk.getNat) <|
    mkApp3 (mkConst ``SysCert.mk) (natE k)
    (listE (prodE nat nat) (fs.map fun u =>
      pairE nat nat (natE u.1) (natE (multNs C.B (nn.getNat + 1) u.2 0)))) r)
  logInfo m!"{b}: {n} rows, {fs.length} functions, {places} places, {l} labels"

end QED.FourLoop.LoopB.NumberB.Orders
