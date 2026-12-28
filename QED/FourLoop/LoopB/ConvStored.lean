/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineMinors
public import QED.FourLoop.LoopB.ConvText
public meta import QED.DimReg.GaussCert.LineMinors
public meta import QED.FourLoop.LoopB.ConvText

/-!
# The table of patterns from stored lists of monomials

* `conv_minors k` stores the tables of minors of the family `k` in `ConvLists.f{k}` and
  `ConvLists.t{k}`. The theorem `ConvLists.m{k}` says that they are correct.
* `conv_list k a …` computes the monomials of the family `k` with the numerators `a`, …, in all
  lines, and stores them in `ConvLists.c{k}_{a}…`. The theorem `ConvLists.c{k}_{a}…_ok` says that
  the list is correct. For one numerator the tables of minors are used if there are any.
* `conv_fast T "…"` makes the same definitions and theorems as `conv_table T "…"`, but without
  the data `T.a0`, …. It uses the stored lists for the families and numerators of the labels. Their
  files must be imported.

Only the kernel computations matter for the proof. A label which does not converge is an error.

* `leafSwap`, `LeafGood.of_swap`: the test of the numbers of one pattern with a stored list.
-/

@[expose] public section

open QED.DimReg.GaussCert (CvLeaf numsL smallC basesOk multis)
open QED.FourLoop.LoopB.Families (prob baseTable)

namespace QED.FourLoop.LoopB

/-- **The test of the numbers of a pattern** with the family `k`, the numerators `z`, the stored
list `M`, and the set `p` of its lines. -/
noncomputable def leafSwap (k : ℕ) (z : List ℕ) (M : List (ℕ × ℕ × List (List (List ℕ)))) (p : ℕ)
    (l : CvLeaf) : Bool :=
  Nat.beq (l.base / 16 ^ 14) k && Nat.blt k 8 && decide (numsL 14 l.base = z) &&
    prob.leafSwap 14 baseTable M p l

/-- **The test of a stored list.** -/
def listOk (k : ℕ) (z : List ℕ) (M : List (ℕ × ℕ × List (List (List ℕ)))) : Bool :=
  decide (prob.fullC k z = M) && smallC M && basesOk 14 (baseTable k)

theorem stored_of_test {k : ℕ} {z : List ℕ} {M : List (ℕ × ℕ × List (List (List ℕ)))}
    (h : listOk k z M = true) : prob.Stored 14 baseTable k z M := .of_test h

/-- **The test of the tables of minors** of the family `k`. -/
def minorsOk (k : ℕ) (F : List (List ℕ × List ℤ))
    (T : List (List ℕ × List ℤ × List (ℤ × ℤ × List ℤ))) : Bool :=
  let S := prob.sec k
  ((List.range S.N).all fun i => decide ((S.var i).u = (S.var i).v)) &&
    decide (((multis (List.range S.N) 3).map fun q => (q, S.cofW 3 q)) = F) &&
      decide (((multis (List.range S.N) 4).map fun q => (q, S.cofW 4 q, S.cofs 3 [] q)) = T)

theorem table_of_test {k : ℕ} {F : List (List ℕ × List ℤ)}
    {T : List (List ℕ × List ℤ × List (ℤ × ℤ × List ℤ))} (h : minorsOk k F T = true) :
    (prob.sec k).Table 3 F T := .of_test h

/-- **The test of a stored list for one numerator** with the tables of minors. -/
def oneOk (k a : ℕ) (F : List (List ℕ × List ℤ))
    (T : List (List ℕ × List ℤ × List (ℤ × ℤ × List ℤ)))
    (M : List (ℕ × ℕ × List (List (List ℕ)))) : Bool :=
  let S := prob.sec k
  decide ([(1, 11, [(F.filter fun r => S.relF 3 a r.2).map Prod.fst]),
      (1, 10, [(T.filter fun r => S.relT 3 a r.2.1 r.2.2).map Prod.fst])] = M) && smallC M &&
    basesOk 14 (baseTable k)

theorem stored_of_table {k a : ℕ} {F : List (List ℕ × List ℤ)}
    {T : List (List ℕ × List ℤ × List (ℤ × ℤ × List ℤ))}
    {M : List (ℕ × ℕ × List (List (List ℕ)))} (hT : (prob.sec k).Table 3 F T)
    (h : oneOk k a F T M = true) : prob.Stored 14 baseTable k [a] M := .of_table rfl hT h

theorem LeafGood.of_swap {k : ℕ} {z : List ℕ} {M : List (ℕ × ℕ × List (List (List ℕ)))}
    (hM : prob.Stored 14 baseTable k z M) {p : ℕ} {l : CvLeaf}
    (h : leafSwap k z M p l = true) : LeafGood l := by
  rw [leafSwap, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  subst h1 h3
  exact ⟨h2, .of_swap hM h4⟩

end QED.FourLoop.LoopB

end

public meta section

namespace QED.FourLoop.LoopB.ConvText

open Lean Elab Command Meta
open QED.Algebra.RowCert.ByLabel (Digs)
open QED.DimReg.GaussCert (CvLeaf laneDigs laneOnes multis)
open QED.FourLoop.LoopB.Families (prob baseTable)

/-- The choices with their lists of monomials. -/
abbrev Choices := List (Nat × Nat × List (List (List Nat)))

/-! ### Terms -/

/-- A list as a term. -/
def listE (T : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) T a r) (mkApp (mkConst ``List.nil [0]) T)

/-- The type of lists. -/
def listT (T : Expr) : Expr := mkApp (mkConst ``List [0]) T

/-- The type of the lists of monomials of the factors. -/
def monsT : Expr := listT (listT (listT (mkConst ``Nat)))

/-- The type of the second and the third entry of a choice. -/
def restT : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) monsT

/-- The type of a choice. -/
def choiceT : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) restT

/-- A list of numbers as a term. -/
def natsE (l : List Nat) : Expr := listE (mkConst ``Nat) (l.map mkRawNatLit)

/-- The choices as a term. -/
def choicesE (M : Choices) : Expr :=
  let N := mkConst ``Nat
  listE choiceT <| M.map fun c =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) N restT (mkRawNatLit c.1) <|
      mkApp4 (mkConst ``Prod.mk [0, 0]) N monsT (mkRawNatLit c.2.1) <|
        listE (listT (listT N)) <| c.2.2.map fun A => listE (listT N) (A.map natsE)

/-- An integer as a term. -/
def intE : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-- A pair as a term. -/
def pairE (A B a b : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) A B a b

/-- The type of pairs. -/
def pairT (A B : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) A B

/-- The entries of a list in a term. -/
partial def ofListE (e : Expr) : CoreM (List Expr) := do
  match e.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, a, r]) => return a :: (← ofListE r)
  | _ => throwError "not a list"

/-- The entries of a pair in a term. -/
def ofPairE (e : Expr) : CoreM (Expr × Expr) := do
  match e.getAppFnArgs with
  | (``Prod.mk, #[_, _, a, b]) => return (a, b)
  | _ => throwError "not a pair"

/-- The number in a term. -/
def ofNatE (e : Expr) : CoreM Nat := do
  let .lit (.natVal n) := e | throwError "not a number"
  return n

/-- The choices in a term. -/
def ofChoicesE (e : Expr) : CoreM Choices := do
  (← ofListE e).mapM fun c => do
    let (j, r) ← ofPairE c
    let (v, Ms) ← ofPairE r
    let Ms ← (← ofListE Ms).mapM fun A => do
      (← ofListE A).mapM fun m => do (← ofListE m).mapM ofNatE
    return (← ofNatE j, ← ofNatE v, Ms)

/-! ### Stored lists -/

/-- The name of the stored list for a family and given numerators. -/
def listName (k : Nat) (z : List Nat) : Name :=
  `QED.FourLoop.LoopB.ConvLists ++ .mkSimple (z.foldl (fun s a => s!"{s}_{a}") s!"c{k}")

/-- `conv_minors k`: the tables of minors of the family `k`. -/
elab "conv_minors " k:num : command => do
  let k := k.getNat
  let S := prob.sec k
  let nm := fun s : String => `QED.FourLoop.LoopB.ConvLists ++ Name.mkSimple s!"{s}{k}"
  let Z := mkConst ``Int
  let W := listT Z
  let Q := listT (mkConst ``Nat)
  let ints (l : List Int) := listE Z (l.map intE)
  let R := pairT Z (pairT Z W)
  let F := (multis (List.range S.N) 3).map fun q => pairE Q W (natsE q) (ints (S.cofW 3 q))
  let T := (multis (List.range S.N) 4).map fun q =>
    pairE Q (pairT W (listT R)) (natsE q) <| pairE W (listT R) (ints (S.cofW 4 q)) <|
      listE R <| (S.cofs 3 [] q).map fun m =>
        pairE Z (pairT Z W) (intE m.1) (pairE Z W (intE m.2.1) (ints m.2.2))
  liftCoreM do
    addV (nm "f") (listT (pairT Q W)) (listE (pairT Q W) F)
    let U := pairT Q (pairT W (listT R))
    addV (nm "t") (listT U) (listE U T)
    let ke := mkRawNatLit k
    addDecl (.thmDecl
      { name := nm "m", levelParams := []
        type := mkApp4 (mkConst ``QED.DimReg.GaussCert.Sec.Table)
          (mkApp2 (mkConst ``QED.DimReg.GaussCert.Prob.sec) (mkConst ``prob) ke) (mkRawNatLit 3)
            (mkConst (nm "f")) (mkConst (nm "t"))
        value := mkApp4 (mkConst ``table_of_test) ke (mkConst (nm "f")) (mkConst (nm "t")) <|
          mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) })
  logInfo m!"{F.length} and {T.length} lists of lines"

/-- `conv_list k a …`: the stored list of the family `k` and the numerators `a`, …. -/
elab "conv_list " k:num z:(ppSpace num)* : command => do
  let k := k.getNat
  let z := z.toList.map (·.getNat)
  let n := listName k z
  let M : Choices := prob.fullC k z
  let ke := mkRawNatLit k
  let me := mkConst n
  liftCoreM <| addV n (listT choiceT) (choicesE M)
  let h := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let nm := fun s : String => mkConst (`QED.FourLoop.LoopB.ConvLists ++ Name.mkSimple s!"{s}{k}")
  let tab := (← getEnv).contains (nm "m").constName!
  let value := match z, tab with
    | [a], true => mkAppN (mkConst ``stored_of_table)
        #[ke, mkRawNatLit a, nm "f", nm "t", me, nm "m", h]
    | _, _ => mkApp4 (mkConst ``stored_of_test) ke (natsE z) me h
  liftCoreM <| addDecl (.thmDecl
    { name := n.appendAfter "_ok", levelParams := [], value := value
      type := mkAppN (mkConst ``QED.DimReg.GaussCert.Prob.Stored)
        #[mkConst ``prob, mkRawNatLit 14, mkConst ``baseTable, ke, natsE z, me] })
  logInfo m!"{M.map fun c => c.2.2.map List.length} monomials"

/-! ### The numbers of a pattern -/

/-- The sum of the numbers in a list of weights. -/
def sumOf : Digs → Nat
  | .nil => 0
  | .cons _ x r => x + sumOf r

/-- The number of a line in a list of weights. -/
def getOf (b : Nat) : Digs → Nat
  | .nil => 0
  | .cons b' x r => if b = b' then x else getOf b r

/-- The numbers of a pattern as in `Prob.mkCv`, with the lists of monomials of the pattern. -/
def leafOf (κ : Nat) (cs : List (List Nat)) (chs : Choices) : CvLeaf := Id.run do
  let ls := prob.posL 14 κ
  let us := prob.upL 14 κ
  let low := laneDigs (ls.map fun i => (i, 1)) 1
  let up := laneDigs us 1
  let one := laneDigs (us.map fun e => (e.1, 1)) 1
  let pos (H a b : Nat) : Nat := let d := a + H - b; d &&& (((d &&& H) >>> 11) * 2047)
  let cnt (W : Digs) (m : List Nat) : Nat := m.foldl (fun s i => s + getOf (4 * i) W) 0
  let mins (H : Nat) (W : Digs) (A : List (List Nat)) (v : Nat) : Nat :=
    A.foldl (fun v m => v - pos H v (cnt W m)) v
  let maxs (H : Nat) (W : Digs) (A : List (List Nat)) : Nat :=
    A.foldl (fun v m => let c := cnt W m; c + pos H v c) 0
  let O := laneOnes ls.length
  let H := 2048 * O
  let b := mins H low cs (15 * O)
  let z := 63 * O + sumOf low
  let mut v := 64 * O
  for c in chs do
    let x := z + (c.2.2.map fun A => mins H low A (15 * O)).sum - (2 + c.1) * b
    v := v - pos H v x
  let O' := laneOnes us.length
  let H' := 2048 * O'
  let b₁ := maxs H' one cs
  let mut u := 1024 * O'
  for c in chs do
    let x := 1023 * O' + 2 * (2 + c.1) * b₁ - (8 * sumOf up + (c.2.2.map fun A => maxs H' up A).sum)
    u := u - pos H' u x
  let e := 2 * b₁ - maxs H' up cs
  return {
    base := κ, m := (ls.map fun i => 7 * 16 ^ i).sum, n := ls.length
    v := (chs.map fun c => c.2.1).foldr Nat.max 0
    cl := v + 1984 * O + 1, gl := H, low := low
    cu := u + 1024 * O' + 1, d := 8 * O' - pos H' (8 * O') e, gu := H', up := up }

/-- `conv_fast T "…"`: the table for the labels in the text, see the head of the file. -/
elab "conv_fast " nm:ident s:str : command => do
  let nm := (← getCurrNamespace) ++ nm.getId
  let ws := ((s.getString.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter
    fun w => w != ""
  let mut B : Std.HashSet Nat := {}
  let mut K : Array (String × Nat) := #[]
  for w in ws do
    let some κ := label? w | throwError "{w} is not a number"
    unless Nat.blt (κ / 16 ^ 14) 8 do throwError "the label {w} has no family"
    B := B.insert (baseOf κ)
    K := K.push (w, κ)
  let b := B.toArray.qsort (· < ·)
  let mut lists : Std.HashMap Name Choices := {}
  for (κ, i) in b.zipIdx do
    let k := κ / 16 ^ 14
    let z := QED.DimReg.GaussCert.numsL 14 κ
    let c := listName k z
    unless lists.contains c do
      let some (.defnInfo d) := (← getEnv).find? c
        | throwError "there is no list {c} for the family {k} and the numerators {z}"
      lists := lists.insert c (← liftCoreM <| ofChoicesE d.value)
    let p := ((prob.posL 14 κ).map fun i => 2 ^ i).sum
    let sel (A : List (List Nat)) := A.filter fun m => m.all fun i => p.testBit i
    let chs := (lists.getD c []).map fun c => (c.1, c.2.1, c.2.2.map sel)
    let l := leafOf κ (sel (baseTable k)) (chs.filter fun c => c.2.2.all fun A => !A.isEmpty)
    let n := nm ++ Name.mkSimple s!"l{i}"
    let le := mkConst n
    let args := #[mkRawNatLit k, natsE z, mkConst c]
    let h := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    liftCoreM do
      addV n (mkConst ``CvLeaf) (leafE l)
      addDecl (.thmDecl
        { name := n.appendAfter "_ok", levelParams := [], type := mkApp (mkConst ``LeafGood) le
          value := mkAppN (mkConst ``LeafGood.of_swap)
            (args ++ #[mkConst (c.appendAfter "_ok"), mkRawNatLit p, le, h]) })
  let (t, h) := tree nm 0 b.size
  liftCoreM do
    addV nm (mkConst ``CvSet) t
    addDecl (.thmDecl
      { name := nm.appendAfter "_all", levelParams := [],
        type := mkApp (mkConst ``CvSet.All) (mkConst nm), value := h })
    for (w, κ) in K do
      let e := mkApp2 (mkConst ``CvSet.has) (mkConst nm) (mkRawNatLit κ)
      let r ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
      unless r.isConstOf ``Bool.true do throwError "the label {w} does not converge"
  logInfo m!"{ws.length} labels, {b.size} patterns"

end QED.FourLoop.LoopB.ConvText

end
