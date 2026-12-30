/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Matrix
public meta import Lean.Elab.Command
public meta import Lean.Compiler.NoncomputableAttr

/-!
# Building closed witnesses for integer point tests

Input words in the text use little-endian pieces of 1,000 bits. The first line of a layer
contains the two coordinates, the word width, the number of doublings, the coefficient
bounds, the allowed positions and the six scale factors. A matrix starts with the point.
Each subsequent line starts with the leading polynomial and continues with indexed entries.
For binary layers the header is separate. Each pair of words is stored as two little-endian
sequences of 64-bit limbs, each sequence rounded up to the next whole limb.
-/

public meta section

namespace QED.FourLoop.GroupV.LegsA.Reader

open Lean Elab Command

/-- Add a closed data definition in the current environment. -/
def add (n : Name) (ty val : Expr) : CoreM Unit := do
  addDecl (.defnDecl {
    name := n, levelParams := [], type := ty, value := val,
    hints := .abbrev, safety := .safe }) (forceExpose := true)
  modifyEnv (addNoncomputable · n)

/-- Construct a signed integer literal. -/
def intE : Int → Expr
  | .ofNat x => mkApp (mkConst ``Int.ofNat) (mkRawNatLit x)
  | .negSucc x => mkApp (mkConst ``Int.negSucc) (mkRawNatLit x)

private def listE (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x y => mkApp3 (mkConst ``List.cons [0]) ty x y)
    (mkApp (mkConst ``List.nil [0]) ty)

private def prodE (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0,0]) a b x y

private def nat (s : String) : CoreM Nat := do
  let some k := s.toNat? | throwError "bad natural number"
  return k

private def int (s : String) : CoreM Int := do
  if s.startsWith "-" then return -Int.ofNat (← nat (s.drop 1).toString)
  return Int.ofNat (← nat s)

/-- Build a balanced table for a nonempty slice of an array. -/
partial def tree (xs : Array Expr) (i j : Nat) : Expr :=
  if j ≤ i + 1 then mkApp (mkConst ``Table.leaf) xs[i]! else
    let k := (i+j)/2
    mkApp3 (mkConst ``Table.fork) (mkRawNatLit k) (tree xs i k) (tree xs k j)

private partial def join (xs : Array Nat) (i j : Nat) : Nat :=
  if j ≤ i + 1 then xs[i]! else
    let k := (i+j)/2
    join xs i k + (join xs k j) <<< (1000 * (k-i))

private def number (s : String) : CoreM Nat := do
  let a := (← (s.splitOn ",").mapM nat).toArray
  if a.isEmpty || a.any (· ≥ 2^1000) then throwError "bad pieces"
  return join a 0 a.size

private def lines (path : String) : CoreM (List String) := do
  return ((← IO.FS.readFile path).splitOn "\n").filter (· != "")

private def ones (w n : Nat) : Nat := ((1 <<< (w*n)) - 1) / ((1 <<< w) - 1)

private def expandSteps (v w t : Nat) : List (Nat × Nat × Nat) :=
  (List.range t).reverse.map fun j =>
    let n := 2^j
    let mask := (2^(v*n) - 1) * ones (w*2*n) (2^(t-j-1))
    (mask,v*n,w*n)

private def expand (st : List (Nat × Nat × Nat)) (x off : Nat) : Nat := Id.run do
  let mut y := x
  for (mask,l,r) in st do
    y := (y &&& mask) + (((y >>> l) &&& mask) <<< r)
  return y <<< off

private abbrev Stages := List (Nat × Nat × Nat × Nat × Nat)

private def staging (a b w t : Nat) : Stages :=
  (List.range t).map fun i =>
    let n := 2^i
    let s := n*w
    (((1 <<< (w * 2^t)) - 1) / ((1 <<< s)+1),s,a^n,b^n,n)

private def eval (st : Stages) (raw : Nat) (slope := true) : Nat × Nat := Id.run do
  let mut x := raw
  let mut d := 0
  for (m,s,pa,pb,n) in st do
    let hi := ((x >>> s) &&& m) * pa
    x := (x &&& m) * pb + hi
    if slope then d := (d &&& m) * pb + ((d >>> s) &&& m) * pa + n * hi
  return (x,d)

private def shape (st : Stages) (w v n lo : Nat) : Expr × Nat × Nat := Id.run do
  let z := (ones w n) <<< (w*lo)
  let raw := z * 2^(v-1)
  let (u,d) := eval st raw
  let data := [z * (2^v - 1),raw,u,d]
  return (mkAppN (mkConst ``Shape.mk) (data.map mkRawNatLit).toArray,u,d)

/-- Read the indicated number of little-endian 64-bit limbs at a byte offset. -/
partial def fromLimbs (data : ByteArray) (offset len : Nat) : Nat :=
  if len == 0 then 0 else if len == 1 then
    (data.extract offset (offset+8)).toUInt64LE!.toNat
  else
    let mid := len / 2
    fromLimbs data offset mid + (fromLimbs data (offset+8*mid) (len-mid) <<< (64*mid))

private def readLayer (ns : Name) (path : String) : CoreM Unit := do
  let hdr :: ls ← lines path | throwError "empty layer"
  let [aa,bb,ww,tt,vv,mm,qq,nn,ee,y0,y1,y2,y3,y4,y5] := hdr.splitOn " "
    | throwError "bad header"
  let a ← nat aa
  let b ← nat bb
  let w ← nat ww
  let t ← nat tt
  let v ← nat vv
  let m ← nat mm
  let q ← nat qq
  let n ← nat nn
  let e ← nat ee
  let binary := path.endsWith ".hdr"
  let data ← if binary then IO.FS.readBinFile (path ++ ".bin") else pure ByteArray.empty
  let il := (m*v+63)/64
  let rl := (n*(e+1)+63)/64
  let len := 8*(il+rl)
  let size := if binary then data.size / len else ls.length
  if binary && (!ls.isEmpty || data.size != size*len) then throwError "bad byte count"
  unless 0 < m && m ≤ 2^t && q+n ≤ 2^t && 0 < v && 0 < w && size > 0 do
    throwError "bad lengths"
  let st := staging a b w t
  let ei := expandSteps v w t
  let eo := expandSteps (e+1) w t
  let (si,bi,di) := shape st w v m 0
  let (so,bo,_) := shape st w (e+1) n q
  let mut us := #[]
  let mut ds := #[]
  let mut rs := #[]
  let mut xs := #[]
  let base := mkConst ``Nat
  let pair := mkApp2 (mkConst ``Prod [0,0]) base base
  let rows := ls.toArray
  for j in [:size] do
    let (ix,ir) ← if binary then
        pure (fromLimbs data (len*j) il, fromLimbs data (len*j+il*8) rl)
      else do
        let [px,pr] := rows[j]!.splitOn " " | throwError "bad word"
        pure (← number px, ← number pr)
    unless ix < 2^(m*v) && ir < 2^((e+1)*n) do throwError "word overflow"
    let x := expand ei ix 0
    let r := expand eo ir (w*q)
    let (u,d) := eval st x
    let (z,_) := eval st r false
    us := us.push (intE (Int.subNatNat u bi))
    ds := ds.push (intE (Int.subNatNat d di))
    rs := rs.push (intE (Int.subNatNat z bo))
    xs := xs.push (prodE base base (mkRawNatLit x) (mkRawNatLit r))
  for (s,vs) in [("u",us),("d",ds),("r",rs)] do
    add (ns ++ .mkSimple s) (mkConst ``Table) (tree vs 0 vs.size)
  add (ns ++ `ws) (mkApp (mkConst ``List [0]) pair) (listE pair xs.toList)
  add (ns ++ `i) (mkConst ``Shape) si
  add (ns ++ `o) (mkConst ``Shape) so
  let sc := mkAppN (mkConst ``Scale.mk) #[mkRawNatLit (← nat y0),mkRawNatLit (← nat y1),
    intE (← int y2),mkRawNatLit (← nat y3),mkRawNatLit (← nat y4),intE (← int y5)]
  add (ns ++ `sc) (mkConst ``Scale) sc

/-- Build closed data for one layer from its compact words. -/
elab "la_layer " n:ident path:str : command =>
  liftCoreM do readLayer ((← getCurrNamespace) ++ n.getId) path.getString

private def pol (t : Int) (s : String) : CoreM (Int × Int × Expr) := do
  let xs ← (s.splitOn ",").mapM int
  let mut y := 0
  let mut z := 0
  for x in xs.reverse do
    z := z*t + y
    y := y*t + x
  return (y,z,listE (mkConst ``Int) (xs.map intE))

private def readMatrix (ns : Name) (path : String) : CoreM Unit := do
  let hdr :: ls ← lines path | throwError "empty matrix"
  let t ← int hdr
  let pt := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkConst ``Int)
  let mut cs := #[]
  let mut raw := #[]
  let ps := mkApp (mkConst ``List [0]) (mkConst ``Int)
  let qp := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) ps
  for l in ls do
    let e :: xs := l.splitOn " " | throwError "empty column"
    let (p,d,co) ← pol t e
    let ys ← xs.mapM fun x => do
      let [i,s] := x.splitOn ":" | throwError "bad entry"
      let (y,_,r) ← pol t s
      let j := mkRawNatLit (← nat i)
      return (prodE (mkConst ``Nat) (mkConst ``Int) j (intE y), prodE (mkConst ``Nat) ps j r)
    let name := ns ++ .mkSimple s!"c{cs.size}"
    let src := ns ++ .mkSimple s!"r{cs.size}"
    add name (mkConst ``Image)
      (mkApp3 (mkConst ``Image.mk) (intE p) (intE d) (listE pt (ys.map Prod.fst)))
    add src (mkConst ``Raw)
      (mkApp2 (mkConst ``Raw.mk) co (listE qp (ys.map Prod.snd)))
    cs := cs.push (mkConst name)
    raw := raw.push (mkConst src)
  add (ns ++ `src) (mkApp (mkConst ``List [0]) (mkConst ``Raw)) (listE (mkConst ``Raw) raw.toList)
  add (ns ++ `point) (mkConst ``Nat) (mkRawNatLit t.toNat)
  add ns (mkApp (mkConst ``List [0]) (mkConst ``Image)) (listE (mkConst ``Image) cs.toList)

/-- Build the closed integer images of a consecutive slice of a matrix. -/
elab "la_matrix " n:ident path:str : command =>
  liftCoreM do readMatrix ((← getCurrNamespace) ++ n.getId) path.getString


private def signed (s : String) : CoreM Int := do
  if s.startsWith "-" then return -Int.ofNat (← number (s.drop 1).toString)
  return Int.ofNat (← number s)

/-- Read dense test weights and exact column sums for a timing trial. -/
elab "la_probe " n:ident path:str : command => liftCoreM do
  let ns := (← getCurrNamespace) ++ n.getId
  let mut us := #[]
  let mut rs := #[]
  for line in ← lines path.getString do
    let [a,b] := line.splitOn " " | throwError "bad pair"
    us := us.push (intE (← signed a))
    rs := rs.push (intE (← signed b))
  if us.isEmpty then throwError "empty input"
  add (ns ++ `u) (mkConst ``Table) (tree us 0 us.size)
  add (ns ++ `r) (mkConst ``Table) (tree rs 0 rs.size)

end QED.FourLoop.GroupV.LegsA.Reader
