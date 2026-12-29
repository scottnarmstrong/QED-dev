/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Check
public meta import QED.FourLoop.LineTrace.Check
public import QED.DimReg.GaussCert.MapText
public meta import QED.DimReg.GaussCert.MapText

/-!
# Programs and coefficients from a short text

The functions of this file read programs and lists of coefficients from texts. The elaborators
compute a value and write it with constructors and numerals. They only return a term and add no
declaration; the term is checked like any other. Nothing has to be trusted here: all conditions are
tested by the kernel for the values.

* `codeOf vs s`: the program of the text `s`, or `none`: every word must be read
  completely. Each word is an instruction: a letter and numbers, separated by commas. The vectors
  are given by their numbers in the list `vs`;
* `targetOf s`: the list of coefficients of the text `s`. Each word is a key, a colon, and the terms
  of this key, separated by semicolons; a term is a number for the exponents and the coefficients of
  the powers of the dimension, separated by commas. Here too any other text gives `none`, and the
  elaborators `code%` and `target%` then stop with an error;
* `code% t`, `words% t`, `prog% t`, `basis% T`, `target% t`: the values, written with numerals.
-/

@[expose] public section

open QED.FourLoop.TraceKernel (Dot)

namespace QED.FourLoop.LineTrace

/-- One list from several. The kernel unfolds it entry by entry. -/
noncomputable def glue {α : Type} (L : List (List α)) : List α :=
  List.rec (motive := fun _ => List α) []
    (fun l _ r => List.rec (motive := fun _ => List α) r (fun a _ t => a :: t) l) L

/-- The words of a text: they are separated by spaces and ends of lines. -/
def wordsOf (s : String) : List String :=
  ((s.map fun c => if c = '\n' then ' ' else c).splitOn " ").filter fun w => w != ""

/-- A natural number in the usual form: digits only, without zeros in front. -/
def natOf (s : String) : Option ℕ := s.toNat?.filter fun n => toString n == s

/-- An integer in the usual form. -/
def intOf (s : String) : Option ℤ := s.toInt?.filter fun n => toString n == s

/-- A logical value, `0` or `1`. -/
def boolOf (s : String) : Option Bool :=
  if s = "0" then some false else if s = "1" then some true else none

/-- An instruction from a letter and numbers. Any other text gives `none`: an unknown letter, a
number that cannot be read, too many or too few numbers, a vector that is not in the list. -/
def insOf (vs : List (List (ℕ × ℤ))) (w : String) : Option Ins :=
  match w.splitOn "," with
  | ["v", i, s, g, v] => do return .vec (← natOf i) (← boolOf s) (← natOf g) (← vs[← natOf v]?)
  | ["o", i, s, g, q] => do return .opn (← natOf i) (← boolOf s) (← natOf g) (← natOf q)
  | ["c", i, s, g, q] => do return .cls (← natOf i) (← boolOf s) (← natOf g) (← natOf q)
  | ["d", i, g, q] => do return .dia (← natOf i) (← natOf g) (← natOf q)
  | "l" :: i :: c :: l => do return .lin (← natOf i) (← (c :: l).mapM intOf)
  | ["a", i, j] => do return .add (← natOf i) (← natOf j)
  | ["q", i, j] => do return .div (← natOf i) (← natOf j)
  | ["r", i, p, q] => do return .ren (← natOf i) (← natOf p) (← natOf q)
  | ["x", i] => do return .drop (← natOf i)
  | _ => none

/-- **The program of a text**, or `none` if a word cannot be read. -/
def codeOf (vs : List (List (ℕ × ℤ))) (s : String) : Option (List Ins) :=
  (wordsOf s).mapM (insOf vs)

/-- The terms of one key. -/
def termOf (e : String) : Option (ℕ × List ℤ) :=
  match e.splitOn "," with
  | c :: x :: l => do return (← natOf c, ← (x :: l).mapM intOf)
  | _ => none

/-- **The list of coefficients of a text**, or `none` if a word cannot be read. -/
def targetOf (s : String) : Option Target := (wordsOf s).mapM fun w => match w.splitOn ":" with
  | [k, t] => do return (← natOf k, ← (t.splitOn ";").mapM termOf)
  | _ => none

end QED.FourLoop.LineTrace

end

public meta section

namespace QED.FourLoop.LineTrace

open Lean Elab Term Meta QED.DimReg.GaussCert
open QED.FourLoop.TraceKernel (Dot)

/-- A logical value as a term. -/
def boolE (b : Bool) : Expr := Lean.mkConst (if b then ``Bool.true else ``Bool.false)

/-- A list of numbers. -/
def natsE (l : List ℕ) : Expr := listE (Lean.mkConst ``Nat) (l.map natE)

/-- A list of integers. -/
def intsE (l : List ℤ) : Expr := listE (Lean.mkConst ``Int) (l.map intE)

/-- A vector or a linear form. -/
def formE (v : List (ℕ × ℤ)) : Expr :=
  let n := Lean.mkConst ``Nat
  let z := Lean.mkConst ``Int
  listE (prodE n z) (v.map fun e => pairE n z (natE e.1) (intE e.2))

/-- An instruction of the formal program. -/
def insE : LineTrace.Ins → Expr
  | .vec i s g v => mkApp4 (Lean.mkConst ``LineTrace.Ins.vec) (natE i) (boolE s) (natE g) (formE v)
  | .opn i s g q => mkApp4 (Lean.mkConst ``LineTrace.Ins.opn) (natE i) (boolE s) (natE g) (natE q)
  | .cls i s g q => mkApp4 (Lean.mkConst ``LineTrace.Ins.cls) (natE i) (boolE s) (natE g) (natE q)
  | .dia i g q => mkApp3 (Lean.mkConst ``LineTrace.Ins.dia) (natE i) (natE g) (natE q)
  | .lin i c => mkApp2 (Lean.mkConst ``LineTrace.Ins.lin) (natE i) (intsE c)
  | .add i j => mkApp2 (Lean.mkConst ``LineTrace.Ins.add) (natE i) (natE j)
  | .div i j => mkApp2 (Lean.mkConst ``LineTrace.Ins.div) (natE i) (natE j)
  | .ren i p q => mkApp3 (Lean.mkConst ``LineTrace.Ins.ren) (natE i) (natE p) (natE q)
  | .drop i => mkApp (Lean.mkConst ``LineTrace.Ins.drop) (natE i)

/-- A letter of a word. -/
def itemE : Item → Expr
  | .line v => mkApp (Lean.mkConst ``Item.line) (formE v)
  | .idx q => mkApp (Lean.mkConst ``Item.idx) (natE q)

/-- A word with its coefficient. -/
def termE (t : LineTrace.Term) : Expr :=
  mkApp4 (Lean.mkConst ``LineTrace.Term.mk) (listE (listT (Lean.mkConst ``Int)) (t.c.map intsE))
    (natsE t.d) (natsE t.q) (listE (Lean.mkConst ``Item) (t.w.map itemE))

/-- The components of a vector or a list of indices of the kernel. -/
def compE : Kernel.Comp → Expr
  | .nil => Lean.mkConst ``Kernel.Comp.nil
  | .cons i n t => mkApp3 (Lean.mkConst ``Kernel.Comp.cons) (natE i) (natE n) (compE t)

/-- A scalar product of the kernel. -/
def dotE : Dot → Expr
  | .nil => Lean.mkConst ``QED.FourLoop.TraceKernel.Dot.nil
  | .cons n k c h t => mkApp5 (Lean.mkConst ``QED.FourLoop.TraceKernel.Dot.cons) (natE n) (natE k)
      (natE c) (natE h) (dotE t)

/-- The scalar products of a vector. -/
def dotsE : Kernel.Dots → Expr
  | .nil => Lean.mkConst ``Kernel.Dots.nil
  | .cons j d t => mkApp3 (Lean.mkConst ``Kernel.Dots.cons) (natE j) (dotE d) (dotsE t)

/-- A vector of the kernel. -/
def vE : Kernel.V → Expr
  | .mk c d => mkApp2 (Lean.mkConst ``Kernel.V.mk) (compE c) (dotsE d)

/-- An instruction of the kernel. -/
def kinsE : Kernel.Ins → Expr
  | .vec i s g v o => mkApp5 (Lean.mkConst ``Kernel.Ins.vec) (natE i) (natE s) (natE g) (vE v)
      (compE o)
  | .opn i s g q o => mkApp5 (Lean.mkConst ``Kernel.Ins.opn) (natE i) (natE s) (natE g) (natE q)
      (compE o)
  | .cls i s g q o => mkApp5 (Lean.mkConst ``Kernel.Ins.cls) (natE i) (natE s) (natE g) (natE q)
      (compE o)
  | .dia i g => mkApp2 (Lean.mkConst ``Kernel.Ins.dia) (natE i) (natE g)
  | .lin i n c h => mkApp4 (Lean.mkConst ``Kernel.Ins.lin) (natE i) (natE n) (natE c) (natE h)
  | .add i j => mkApp2 (Lean.mkConst ``Kernel.Ins.add) (natE i) (natE j)
  | .subk i k h => mkApp3 (Lean.mkConst ``Kernel.Ins.subk) (natE i) (natE k) (natE h)
  | .ren i p q o => mkApp4 (Lean.mkConst ``Kernel.Ins.ren) (natE i) (natE p) (natE q) (compE o)

/-- A program of the kernel. -/
def progE : Kernel.Prog → Expr
  | .done => Lean.mkConst ``Kernel.Prog.done
  | .ins a t => mkApp2 (Lean.mkConst ``Kernel.Prog.ins) (kinsE a) (progE t)
  | .drop n t => mkApp2 (Lean.mkConst ``Kernel.Prog.drop) (natE n) (progE t)

/-- The parts of a list, with `1000` entries each. -/
def cut1000 {α : Type} : ℕ → List α → List (List α)
  | 0, l => [l]
  | n + 1, l => if l.length ≤ 1000 then [l] else l.take 1000 :: cut1000 n (l.drop 1000)

/-- A list of coefficients. A long list is written as `glue` of parts: a term with more than about
`12000` nested entries is too deep for the kernel. -/
def targetE (T : Target) : Expr :=
  let n := Lean.mkConst ``Nat
  let zs := listT (Lean.mkConst ``Int)
  let a := prodE n zs
  let t := prodE n (listT a)
  let f (T : Target) : Expr := listE t (T.map fun g => pairE n (listT a) (natE g.1)
    (listE a (g.2.map fun e => pairE n zs (natE e.1) (intsE e.2))))
  if T.length ≤ 1000 then f T
  else mkApp2 (Lean.mkConst ``glue) t (listE (listT t) ((cut1000 1000 T).map f))

/-- `code% t`: the value of the program `t`. -/
syntax (name := codeLit) "code% " term : term

/-- `words% t`: the words of the program `t`. -/
syntax (name := wordsLit) "words% " term : term

/-- `prog% T l t`: the program of the kernel for the tables `T`, the key `l` at the start, and the
formal program `t`. -/
syntax (name := progLit) "prog% " term:max term:max term:max : term

/-- `basis% T`: the generators for the tables `T`. -/
syntax (name := basisLit) "basis% " term : term

/-- `target% t`: the value of the list of coefficients `t`. -/
syntax (name := targetLit) "target% " term : term

/-- The type of the programs. -/
def codeT : Expr := listT (Lean.mkConst ``LineTrace.Ins)

/-- The elaborator of `code%`. The resulting term is a closed list of type `List Ins`: `List.cons`,
`List.nil`, the constructors of `Ins`, and numerals. -/
@[term_elab codeLit] unsafe def elabCode : TermElab := fun s _ => do
  match ← evalAs (Option (List LineTrace.Ins)) (mkApp (Lean.mkConst ``Option [0]) codeT) s[1] with
  | some l => return listE (Lean.mkConst ``LineTrace.Ins) (l.map insE)
  | none => throwError "the text of the program cannot be read"

/-- The elaborator of `words%`. The resulting term is a closed list of type `List Term`: the words
that `words` gives for the program, with constructors and numerals only. -/
@[term_elab wordsLit] unsafe def elabWords : TermElab := fun s _ => do
  match words (← evalAs (List LineTrace.Ins) codeT s[1]) with
  | some l => return listE (Lean.mkConst ``LineTrace.Term) (l.map termE)
  | none => throwError "the conditions of the program are not satisfied"

/-- The elaborator of `prog%`. The resulting term is a closed term of type `Kernel.Prog`:
the program that `Tab.compile` gives, with constructors and numerals only. -/
@[term_elab progLit] unsafe def elabProg : TermElab := fun s _ => do
  let T ← evalAs Kernel.Tab (Lean.mkConst ``Kernel.Tab) s[1]
  let l ← evalAs ℕ (Lean.mkConst ``Nat) s[2]
  match T.compile (← evalAs (List LineTrace.Ins) codeT s[3]) [⟨[], l⟩] with
  | some q => return progE q
  | none => throwError "the program cannot be translated"

/-- The elaborator of `basis%`. The resulting term is `basisOf v₀ v₁ v₂ v₃ v₄` with five closed
terms `vᵢ` of type `Kernel.V`: the generators with their scalar products, constructors and
numerals only. -/
@[term_elab basisLit] unsafe def elabBasis : TermElab := fun s _ => do
  let T ← evalAs Kernel.Tab (Lean.mkConst ``Kernel.Tab) s[1]
  return mkAppN (Lean.mkConst ``basisOf) (([0, 1, 2, 3, 4].map fun i =>
    vE (.mk (Kernel.compOf [(i, 1)]) (T.dots [(i, 1)]))).toArray)

/-- The elaborator of `target%`. The resulting term is a closed list of type `Target`, or
`glue` of such lists: keys, numbers of exponents and integer coefficients as numerals. -/
@[term_elab targetLit] unsafe def elabTarget : TermElab := fun s _ => do
  let n := Lean.mkConst ``Nat
  let t := listT (prodE n (listT (prodE n (listT (Lean.mkConst ``Int)))))
  match ← evalAs (Option Target) (mkApp (Lean.mkConst ``Option [0]) t) s[1] with
  | some T => return targetE T
  | none => throwError "the text of the coefficients cannot be read"

end QED.FourLoop.LineTrace

end
