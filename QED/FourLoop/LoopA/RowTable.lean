/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Relations
public import QED.FourLoop.LoopB.RowTable
public import QED.FourLoop.LoopB.LabelTemplates
public meta import QED.FourLoop.LoopA.Relations
public meta import QED.FourLoop.LoopB.RowTable
public meta import QED.FourLoop.LoopB.LabelRelations
public meta import Lean.Elab.Command

/-!
# The tables of the relations of a family

* `mass_row_table nm k`: the table `nm` of the twenty relations of integration by parts of the
  family `k`. For the relation `o = 5 i + j`, with the loop momentum `i` and the momentum `j` which
  is added to it, `nm.src o` is the list `Prob.relTerms`, `nm.tpl o` is its template, and `nm.rel o`
  is the function which computes its terms. The numbers from `20` to `31` are not used. The theorem
  `nm.all` has the conditions of the soundness theorem for certificates by rows (`OpFree`). The
  kernel checks the templates against `Prob.relTerms`.
* `mass_part_table p nm k`: the table `p` of the templates of the relations `nm` of the family `k`,
  for certificates by labels, with `p.of : p.Of nm`.
-/

public section

namespace QED.FourLoop.LoopA.Families

open QED.FourLoop.LoopB.Families
open QED.Algebra.RowCert
open QED.DimReg.TwoLoopSESector (Irr)

variable {P : QED.Algebra.RowCert.Box} {tab : Tab}

/-- The conditions for each relation of a table give the conditions together. -/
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

/-- An accepted seed is below `2^62`. -/
theorem seed_lt (k : Fin 2) {κ : ℕ} (h : seedOk seedC 56 k κ = true) : κ < 2 ^ 62 := by
  have h1 := (seedOk_lab seedC_eq k h).1
  rw [Nat.div_lt_iff_lt_mul (by norm_num)] at h1
  exact h1.trans (by norm_num)

end QED.FourLoop.LoopA.Families

end

public meta section

namespace QED.FourLoop.LoopA.Families

open Lean Elab Command
open QED.FourLoop.LoopB.Families
open QED.Algebra.RowCert QED.DimReg.GaussCert

/-- The relation `o = 5 i + j` of the family `k`, with the loop momentum `i` and the momentum `j`:
the list of terms, their common factor and the template. The terms at the seed `κ` are `m.s` and
`wordAt m κ` for the entries `m` of the template, in the same order as in the certificate. -/
def tplOf (k : Fin 2) (o : ℕ) : List QED.Algebra.CompactCert.Term × ℕ × List Tm :=
  let ts := prob.relTerms k (scal k) 0 (o / 5) (o % 5)
  let D := gcdOf ts
  (ts, D, ts.map (tmOf 14 D true))

/-- `mass_row_table nm k`: the table of the relations of the family `k`, see the head of the
file. -/
elab "mass_row_table " nm:ident k:num : command => do
  let ns ← getCurrNamespace
  let nm := nm.getId
  let kn := k.getNat
  unless kn < 2 do throwError "there are two families"
  let kf := Fin.ofNat 2 kn
  let nat := mkConst ``Nat
  let tT := .forallE `κ nat (mkConst ``Terms) .default
  for o in [0:20] do
    let (ts, D, tp) := tplOf kf o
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
      prob.relTerms ($k : Fin 2) (scal $k) 0 $i $j = $srI := by decide +kernel))
    elabCommand (← `(theorem $ok : tplOk 14 $d true $srI $tpI = true := by decide +kernel))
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
    (hB : true = true → B.D + 1 ≤ B.S) :
      Tab.All (OpFitsAt (16 ^ 14) B Lab) $(mkIdent nm) := $f))
  let g ← allE (← (List.range 32).mapM fun o => do
    if o < 20 then
      let (ok, eq) := hy o
      return some (← `(row_sound hd ht $k (by decide) (by decide) (by decide) $(he o) $ok $eq
        h1 h2 seedC_eq))
    else return none)
  elabCommand (← `(theorem $(mkIdent (nm ++ `sound)) {d t : ℝ}
    (hd : QED.DimReg.TwoLoopSESector.Irr d) (ht : 0 < t) {x : ℂ} (h1 : true = true → x = t)
    (h2 : true = false → t = 1) :
      Tab.All (OpSound (16 ^ 14) (prob.packVal 14 d t) x ((d : ℂ) - 4)) $(mkIdent nm) := $g))
  let e ← allE (← (List.range 32).mapM fun o => do
    if o < 20 then return some (← `(fun _ => seedOk_lab seedC_eq $k)) else return none)
  elabCommand (← `(theorem $(mkIdent (nm ++ `seeds)) :
    Tab.All (fun ok _ => ∀ κ, ok κ = true → RemLab κ) $(mkIdent nm) := $e))
  let fi := mkIdent (nm ++ `fitsAt)
  let se := mkIdent (nm ++ `seeds)
  let so := mkIdent (nm ++ `sound)
  elabCommand (← `(theorem $(mkIdent (nm ++ `all)) {P : QED.Algebra.RowCert.Box}
    (hP : P.D + 1 ≤ P.S) : Tab.All (OpFree P) $(mkIdent nm) := allFree_of ($fi fun _ => hP) $se
      fun hd ht => $so hd ht (fun _ => rfl) (fun h => absurd h (by decide))))

/-- `mass_part_table p nm k`: the table `p` for the relations `nm` of the family `k`. -/
elab "mass_part_table " p:ident nm:ident k:num : command => do
  let ns ← getCurrNamespace
  let n := nm.getId
  let leaf (o : ℕ) : Expr := mkApp2 (mkConst ``PTab.leaf)
    (mkApp3 (mkConst ``seedOk) (mkConst ``seedC) (natE 56) (natE k.getNat))
    (mkConst (ns ++ n ++ Name.mkSimple s!"tpl{o}"))
  liftCoreM <| addDef (ns ++ p.getId) (mkConst ``PTab)
    (ptabE ((List.range 32).map fun o => if o < 20 then leaf o else mkConst ``PTab.nil))
  let f ← allE (← (List.range 32).mapM fun o => do
    if o < 20 then
      let eq := mkIdent (n ++ Name.mkSimple s!"rel{o}" ++ `eq)
      return some (← `(⟨rfl, fun _ => seed_lt $k, $eq⟩))
    else return none)
  elabCommand (← `(theorem $(mkIdent (p.getId ++ `of)) : PTab.Of $p $nm := $f))

end QED.FourLoop.LoopA.Families

end
