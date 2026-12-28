/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.Certificate
public meta import QED.FourLoop.LoopB.Rows
public meta import Lean.Elab.Command

/-!
# The tables of the relations of a family

The command `row_table nm k fr` computes the templates of the twenty relations of integration by
parts of the family `k` and defines

* `nm.src o`: the list `Prob.relTerms`, written out, for the relation `o = 5 i + j` with the loop
  momentum `i` and the momentum `j` which is added to it;
* `nm.tpl o`: its template, and `nm.rel o`: the function which computes its terms;
* `nm`: the table (`Tab`) of these relations, with five levels; the numbers from `20` to `31` are
  not used;
* `nm.fitsAt`, `nm.sound`, `nm.seeds`: the conditions of the soundness theorem for certificates by
  rows, and `nm.all`: these conditions together, as `OpFree` or `OpOne`.

If `fr` is `false`, then the mass is `1`. The kernel checks the templates against
`Prob.relTerms`.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert
open QED.DimReg.TwoLoopSESector (Irr)

/-- A condition with a parameter for each relation of a table. -/
theorem all_forall {ι : Type*} {A : ι → (ℕ → Bool) → (ℕ → Terms) → Prop} :
    ∀ {t : Tab}, (∀ i, t.All (A i)) → t.All fun ok T => ∀ i, A i ok T
  | .nil, _ => trivial
  | .leaf _ _, h => h
  | .nd _ _, h => ⟨all_forall fun i => (h i).1, all_forall fun i => (h i).2⟩

/-- Two conditions for each relation of a table. -/
theorem all_and {A B : (ℕ → Bool) → (ℕ → Terms) → Prop} {t : Tab} (h : t.All A) (h' : t.All B) :
    t.All fun ok T => A ok T ∧ B ok T := by
  induction t with
  | nil => trivial
  | leaf => exact ⟨h, h'⟩
  | nd l r il ir => exact ⟨il h.1 h'.1, ir h.2 h'.2⟩

variable {P : QED.Algebra.RowCert.Box} {tab : Tab}

theorem allFree_of (h1 : tab.All (OpFitsAt (16 ^ 14) P Lab))
    (h2 : tab.All fun ok _ => ∀ κ, ok κ = true → RemLab κ)
    (h3 : ∀ {d t : ℝ}, Irr d → 0 < t →
      tab.All (OpSound (16 ^ 14) (prob.packVal 14 d t) (t : ℂ) ((d : ℂ) - 4))) :
    tab.All (OpFree P) := by
  have h4 : tab.All fun ok T => ∀ w : {w : ℝ × ℝ // Irr w.1 ∧ 0 < w.2},
      OpSound (16 ^ 14) (prob.packVal 14 w.1.1 w.1.2) (w.1.2 : ℂ) ((w.1.1 : ℂ) - 4) ok T :=
    all_forall fun w => h3 w.2.1 w.2.2
  exact (all_and h1 (all_and h2 h4)).imp fun _ _ h =>
    ⟨h.1, h.2.1, fun d t hd _ ht => h.2.2 ⟨(d, t), hd, ht⟩⟩

theorem allOne_of (h1 : tab.All (OpFitsAt (16 ^ 14) P Lab))
    (h2 : tab.All fun ok _ => ∀ κ, ok κ = true → RemLab κ)
    (h3 : ∀ {d : ℝ}, Irr d → tab.All (OpSound (16 ^ 14) (prob.packVal 14 d 1) 1 ((d : ℂ) - 4))) :
    tab.All (OpOne P) := by
  have h4 : tab.All fun ok T => ∀ d : {d : ℝ // Irr d},
      OpSound (16 ^ 14) (prob.packVal 14 d 1) 1 (((d : ℝ) : ℂ) - 4) ok T :=
    all_forall fun d => h3 d.2
  exact (all_and h1 (all_and h2 h4)).imp fun _ _ h => ⟨h.1, h.2.1, fun d hd _ => h.2.2 ⟨d, hd⟩⟩

end QED.FourLoop.LoopB.Families

end

public meta section

namespace QED.FourLoop.LoopB.Families

open Lean Elab Command
open QED.Algebra.RowCert QED.DimReg.GaussCert

/-- A numeral. -/
def natE (n : ℕ) : Expr := mkRawNatLit n

/-- An integer. -/
def intE : ℤ → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (natE n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (natE n)

/-- A pair. -/
def pairE (α β a b : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) α β a b

/-- A product of types. -/
def prodE (α β : Expr) : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) α β

/-- A list. -/
def listE (α : Expr) (l : List Expr) : Expr :=
  l.foldr (mkApp3 (mkConst ``List.cons [.zero]) α) (mkApp (mkConst ``List.nil [.zero]) α)

/-- A coefficient as an expression. -/
def tripE (c : ℤ × ℤ × ℤ) : Expr :=
  let z := mkConst ``Int
  pairE z (prodE z z) (intE c.1) (pairE z z (intE c.2.1) (intE c.2.2))

/-- The type of the entries of a template. -/
def entT : Expr :=
  let z := mkConst ``Int
  prodE (mkConst ``Nat) (prodE z (prodE z z))

/-- An entry of a template as an expression. -/
def entE (u : ℕ × ℤ × ℤ × ℤ) : Expr :=
  let z := mkConst ``Int
  pairE (mkConst ``Nat) (prodE z (prodE z z)) (natE u.1) (tripE u.2)

/-- A term of a template as an expression. -/
def tmE (m : Tm) : Expr :=
  mkApp3 (mkConst ``Tm.mk) (natE m.s) (tripE m.c) (listE entT (m.l.map entE))

/-- A term of a relation as an expression. -/
def termE (u : QED.Algebra.CompactCert.Term) : Expr :=
  let z := mkConst ``Int
  let n := mkConst ``Nat
  mkApp3 (mkConst ``QED.Algebra.CompactCert.Term.mk) (natE u.op) (listE z (u.sh.map intE))
    (listE (prodE n (prodE n z)) (u.lin.map fun w =>
      pairE n (prodE n z) (natE w.1) (pairE n z (natE w.2.1) (intE w.2.2))))

/-- The function which computes the terms of a template from the function of the digits. -/
def relE (N : ℕ) (tp : List Tm) : Expr :=
  let mul (j n : ℕ) := mkApp2 (mkConst ``Nat.mul) (.bvar (N - 1 - j)) (natE n)
  let word (m : Tm) : Expr :=
    let p := m.l.foldr (fun u e => match (num3 u.2).toNat with
      | 0 => e
      | n => mkApp2 (mkConst ``Nat.add) e (mul u.1 n)) (natE (zeroW + num3 m.c).toNat)
    m.l.foldr (fun u e => match (-num3 u.2).toNat with
      | 0 => e
      | n => mkApp2 (mkConst ``Nat.sub) e (mul u.1 n)) p
  let b := tp.foldr (fun m e => mkApp3 (mkConst ``Terms.lin) (natE m.s) (word m) e)
    (mkConst ``Terms.nil)
  let b := (List.range N).foldr (fun j e => mkApp3 (mkConst ``QED.Algebra.CompactCert.force)
    (mkConst ``Terms) (.app (.bvar j) (natE j)) (.lam `n (mkConst ``Nat) e .default)) b
  .lam `d (.forallE `j (mkConst ``Nat) (mkConst ``Nat) .default) b .default

/-- The proof of `b = true` or `b = false` by evaluation. -/
def evalE (b : Bool) : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool)
  (mkConst (if b then ``Bool.true else ``Bool.false))

/-- The word for the digits `d`, and the proof for the positive (`neg = false`) or the negative
entries, starting from `n`. -/
def goE (neg : Bool) (d n : Expr) : List (ℕ × ℤ × ℤ × ℤ) → Expr × Expr
  | [] => (n, mkApp2 (mkConst (if neg then ``goN_nil else ``goP_nil)) d n)
  | u :: l =>
    let (w, h) := goE neg d n l
    let q := (if neg then -num3 u.2 else num3 u.2).toNat
    let ⟨j, a, b, c⟩ := u
    let abc := #[d, intE a, intE b, intE c, natE j]
    let l' := listE entT (l.map entE)
    if q = 0 then
      (w, mkAppN (mkConst (if neg then ``goN_skip else ``goP_skip))
        (abc ++ #[w, n, l', evalE true, h]))
    else
      (mkApp2 (mkConst (if neg then ``Nat.sub else ``Nat.add)) w
        (mkApp2 (mkConst ``Nat.mul) (.app d (natE j)) (natE q)),
        mkAppN (mkConst (if neg then ``goN_sub else ``goP_add))
          (abc ++ #[natE q, w, n, l', evalE true, evalE false, h]))

/-- The terms for the digits `d`, and the proof that they are those of the template. -/
def bodyE (d : Expr) : List Tm → Expr × Expr
  | [] => (mkConst ``Terms.nil, mkApp (mkConst ``step_nil) d)
  | m :: tp =>
    let (r, h) := bodyE d tp
    let n := natE (zeroW + num3 m.c).toNat
    let (w, h1) := goE false d n m.l
    let (w', h2) := goE true d w m.l
    (mkApp3 (mkConst ``Terms.lin) (natE m.s) w' r,
      mkAppN (mkConst ``step_lin) #[d, intE m.c.1, intE m.c.2.1, intE m.c.2.2, w, w', n, natE m.s,
        listE entT (m.l.map entE), listE (mkConst ``Tm) (tp.map tmE), r, evalE true, h1, h2, h])

/-- The proof that `relE` computes the terms of the template. -/
def proofE (N : ℕ) (tp : List Tm) : Expr :=
  let d := .bvar 0
  let t := mkApp2 (mkConst ``Tpl.body) d (listE (mkConst ``Tm) (tp.map tmE))
  let rec go : ℕ → ℕ → Expr → Expr
    | 0, _, _ => (bodyE d tp).2
    | k + 1, j, e =>
      let f := e.appArg!
      let v := .app d (natE j)
      mkApp4 (mkConst ``step_force) v f t (go k (j + 1) (f.bindingBody!.instantiate1 v))
  .lam `d (.forallE `j (mkConst ``Nat) (mkConst ``Nat) .default)
    (go N 0 (relE N tp).bindingBody!) .default

/-- The word of a term at the seed `κ`, for compiled programs: the number `Tm.word m (digK κ)`. The
function `Tm.word` itself is made for the kernel and must not be compiled. -/
def wordAt (m : Tm) (κ : ℕ) : ℕ :=
  (zeroW + num3 m.c + (m.l.map fun u => ((κ >>> (4 * u.1)) % 16 : ℕ) * num3 u.2).sum).toNat

/-- The relation `o = 5 i + j` of the family `k`, with the loop momentum `i` and the momentum `j`:
the list of terms, their common factor and the template. The terms at the seed `κ` are `m.s` and
`wordAt m κ` for the entries `m` of the template, in the same order as in the certificate. -/
def tplOf (k : Fin 8) (fr : Bool) (o : ℕ) : List QED.Algebra.CompactCert.Term × ℕ × List Tm :=
  let ts := prob.relTerms k (scal k) 0 (o / 5) (o % 5)
  let D := gcdOf ts
  (ts, D, ts.map (tmOf 14 D fr))

/-- A definition whose value can be used in other files. -/
def addDef (n : Name) (t v : Expr) : CoreM Unit :=
  addDecl (.defnDecl
    { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe })
    (forceExpose := true)

/-- The tree of the relations, the lowest bit of the number first. -/
partial def tabE : List Expr → Expr
  | [] => mkConst ``Tab.nil
  | [e] => e
  | l =>
    let e := l.zipIdx
    mkApp2 (mkConst ``Tab.nd) (tabE ((e.filter (·.2 % 2 == 0)).map (·.1)))
      (tabE ((e.filter (·.2 % 2 == 1)).map (·.1)))

/-- The proof that all relations of `tabE` satisfy a condition, from the proofs for each one. -/
partial def allE : List (Option (TSyntax `term)) → CommandElabM (TSyntax `term)
  | [] | [none] => `(trivial)
  | [some e] => return e
  | l => do
    let e := l.zipIdx
    let a ← allE ((e.filter (·.2 % 2 == 0)).map (·.1))
    let b ← allE ((e.filter (·.2 % 2 == 1)).map (·.1))
    `(And.intro $a $b)

/-- `row_table nm k fr`: the table of the relations of the family `k`, see the head of the file. -/
elab "row_table " nm:ident k:num fr:ident : command => do
  let ns ← getCurrNamespace
  let nm := nm.getId
  let kn := k.getNat
  unless kn < 8 do throwError "there are eight families"
  let kf := Fin.ofNat 8 kn
  let frb ← match fr.getId with
    | `true => pure true
    | `false => pure false
    | _ => throwError "the last argument is true or false"
  let nat := mkConst ``Nat
  let tT := .forallE `κ nat (mkConst ``Terms) .default
  for o in [0:20] do
    let (ts, D, tp) := tplOf kf frb o
    let tpN := ns ++ nm ++ Name.mkSimple s!"tpl{o}"
    let tN := ns ++ nm ++ Name.mkSimple s!"rel{o}"
    let srN := ns ++ nm ++ Name.mkSimple s!"src{o}"
    let tm := mkConst ``QED.Algebra.CompactCert.Term
    liftCoreM do
      addDef srN (mkApp (mkConst ``List [.zero]) tm) (listE tm (ts.map termE))
      addDef tpN (mkApp (mkConst ``List [.zero]) (mkConst ``Tm)) (listE (mkConst ``Tm) (tp.map tmE))
      let fN := tN ++ `fn
      let dT := .forallE `j nat nat .default
      addDef fN (.forallE `d dT (mkConst ``Terms) .default) (relE 14 tp)
      addDef tN tT (.lam `κ nat (mkApp (mkConst fN) (mkApp (mkConst ``digK) (.bvar 0))) .default)
      let e (d : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Terms)
        (mkApp (mkConst fN) d) (mkApp2 (mkConst ``Tpl.body) d (mkConst tpN))
      let t := .forallE `d dT (e (.bvar 0)) .default
      addDecl (.thmDecl
        { name := fN ++ `eq, levelParams := [], type := t, value := proofE 14 tp })
    let tpI := mkIdent (nm ++ Name.mkSimple s!"tpl{o}")
    let srI := mkIdent (nm ++ Name.mkSimple s!"src{o}")
    let ok := mkIdent (nm ++ Name.mkSimple s!"ok{o}")
    let relI := mkIdent (nm ++ Name.mkSimple s!"rel{o}")
    elabCommand (← `(theorem $(mkIdent (nm ++ Name.mkSimple s!"rel{o}" ++ `eq)) (κ : ℕ) :
      $relI κ = Tpl.body (digK κ) $tpI :=
        $(mkIdent (nm ++ Name.mkSimple s!"rel{o}" ++ `fn ++ `eq)) (digK κ)))
    let i := quote (o / 5)
    let j := quote (o % 5)
    let d := quote D
    elabCommand (← `(theorem $(mkIdent (nm ++ Name.mkSimple s!"src{o}" ++ `eq)) :
      prob.relTerms ($k : Fin 8) (scal $k) 0 $i $j = $srI := by decide +kernel))
    elabCommand (← `(theorem $ok : tplOk 14 $d $fr $srI $tpI = true := by decide +kernel))
  let leaf (o : ℕ) : Expr := mkApp2 (mkConst ``Tab.leaf)
    (mkApp3 (mkConst ``seedOk) (mkConst ``seedC) (natE 56) (natE kn))
    (mkConst (ns ++ nm ++ Name.mkSimple s!"rel{o}"))
  liftCoreM <| addDef (ns ++ nm) (mkConst ``QED.Algebra.RowCert.Tab)
    (tabE ((List.range 32).map fun o =>
    if o < 20 then leaf o else mkConst ``Tab.nil))
  let he (o : ℕ) := mkIdent (nm ++ Name.mkSimple s!"src{o}" ++ `eq)
  let hy (o : ℕ) := (mkIdent (nm ++ Name.mkSimple s!"ok{o}"),
    mkIdent (nm ++ Name.mkSimple s!"rel{o}" ++ `eq))
  let f ← allE (← (List.range 32).mapM fun o => do
    if o < 20 then
      let (ok, eq) := hy o
      return some (← `(row_fits $k (by decide) $(he o) $ok (by decide +kernel) $eq hB seedC_eq))
    else return none)
  elabCommand (← `(theorem $(mkIdent (nm ++ `fitsAt)) {B : QED.Algebra.RowCert.Box}
    (hB : $fr = true → B.D + 1 ≤ B.S) :
      Tab.All (OpFitsAt (16 ^ 14) B Lab) $(mkIdent nm) := $f))
  let g ← allE (← (List.range 32).mapM fun o => do
    if o < 20 then
      let (ok, eq) := hy o
      return some (← `(row_sound hd ht $k (by decide) (by decide) (by decide) $(he o) $ok $eq
        h1 h2 seedC_eq))
    else return none)
  elabCommand (← `(theorem $(mkIdent (nm ++ `sound)) {d t : ℝ}
    (hd : QED.DimReg.TwoLoopSESector.Irr d) (ht : 0 < t) {x : ℂ} (h1 : $fr = true → x = t)
    (h2 : $fr = false → t = 1) :
      Tab.All (OpSound (16 ^ 14) (prob.packVal 14 d t) x ((d : ℂ) - 4)) $(mkIdent nm) := $g))
  let e ← allE (← (List.range 32).mapM fun o => do
    if o < 20 then return some (← `(fun _ => seedOk_lab seedC_eq $k)) else return none)
  elabCommand (← `(theorem $(mkIdent (nm ++ `seeds)) :
    Tab.All (fun ok _ => ∀ κ, ok κ = true → RemLab κ) $(mkIdent nm) := $e))
  let fi := mkIdent (nm ++ `fitsAt)
  let se := mkIdent (nm ++ `seeds)
  let so := mkIdent (nm ++ `sound)
  if frb then
    elabCommand (← `(theorem $(mkIdent (nm ++ `all)) {P : QED.Algebra.RowCert.Box}
      (hP : P.D + 1 ≤ P.S) : Tab.All (OpFree P) $(mkIdent nm) := allFree_of ($fi fun _ => hP) $se
        fun hd ht => $so hd ht (fun _ => rfl) (fun h => absurd h (by decide))))
  else
    elabCommand (← `(theorem $(mkIdent (nm ++ `all)) {P : QED.Algebra.RowCert.Box} :
      Tab.All (OpOne P) $(mkIdent nm) := allOne_of ($fi fun h => absurd h (by decide)) $se
        fun hd => $so hd one_pos (fun h => absurd h (by decide)) (fun _ => rfl)))

end QED.FourLoop.LoopB.Families

end
