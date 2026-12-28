/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelTemplates
public import QED.FourLoop.LoopB.TablesTwo
public meta import QED.FourLoop.LoopB.RowTable

/-!
# The relations of a certificate by labels

The theorem `reduces_of_sources` needs the relations of integration by parts with their lists of
terms (`PTab`), and the templates of the moves have to give relations of the system (`MovesGood`).

* `part_table p nm k`: the command which defines the table `p` for the relations `nm` of the
  family `k` (`row_table`), and proves `p.of : p.Of nm`;
* `partsOneTwo`, `partsFreeTwo`: the tables for `tabOneTwo` and `tabFreeTwo`;
* `movesGood_one`, `movesGood_free`: the condition for the moves, at `t = 1` and for every `t > 0`;

Since `tabOneTwo mv` and `tabFreeTwo mv` are `Tab.nd T₀ mv` with the tables `T₀` of
`partsOneTwo_of` and `partsFreeTwo_of`, the theorem `reduces_of_sources` applies to both.
-/

public section

namespace QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert

/-- An accepted seed is below `2^62`. -/
theorem seed_lt (k : Fin 8) {κ : ℕ} (h : seedOk seedC 56 k κ = true) : κ < 2 ^ 62 := by
  have h1 := (seedOk_lab seedC_eq k h).1
  rw [Nat.div_lt_iff_lt_mul (by norm_num)] at h1
  exact h1.trans (by norm_num)

end QED.FourLoop.LoopB.Families

end

public meta section

namespace QED.FourLoop.LoopB.Families

open Lean Elab Command
open QED.Algebra.RowCert

/-- The tree of the relations, in the order of `tabE`. -/
partial def ptabE : List Expr → Expr
  | [] => mkConst ``PTab.nil
  | [e] => e
  | l =>
    let e := l.zipIdx
    mkApp2 (mkConst ``PTab.nd) (ptabE ((e.filter (·.2 % 2 == 0)).map (·.1)))
      (ptabE ((e.filter (·.2 % 2 == 1)).map (·.1)))

/-- `part_table p nm k`: the table `p` for the relations `nm` of the family `k`. -/
elab "part_table " p:ident nm:ident k:num : command => do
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

end QED.FourLoop.LoopB.Families

end

@[expose] public section

namespace QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert
open QED.DimReg.GaussCert hiding Tab

part_table one3P one3 3

part_table one4P one4 4

part_table free3P free3 3

part_table free4P free4 4

/-- The relations of integration by parts in `tabOneTwo`. -/
noncomputable def partsOneTwo : PTab :=
  .nd (.nd (.nd .nil one4P) .nil) (.nd .nil (.nd one3P .nil))

/-- The relations of integration by parts in `tabFreeTwo`. -/
noncomputable def partsFreeTwo : PTab :=
  .nd (.nd (.nd .nil free4P) .nil) (.nd .nil (.nd free3P .nil))

theorem partsOneTwo_of :
    partsOneTwo.Of (.nd (.nd (.nd .nil one4) .nil) (.nd .nil (.nd one3 .nil))) :=
  ⟨⟨⟨trivial, one4P.of⟩, trivial⟩, trivial, one3P.of, trivial⟩

theorem partsFreeTwo_of :
    partsFreeTwo.Of (.nd (.nd (.nd .nil free4) .nil) (.nd .nil (.nd free3 .nil))) :=
  ⟨⟨⟨trivial, free4P.of⟩, trivial⟩, trivial, free3P.of, trivial⟩

variable {P : QED.Algebra.RowCert.Box} {ms : List Chg} {t : MTab} {T₀ : Tab} {zero : ℕ → Bool}

/-- The templates of the moves, for every `t > 0`. -/
theorem movesGood_free (hc : ∀ m ∈ ms, prob.ChgOk m) (ht : t.ok 14 8 true ms = true)
    (hP : P.ok = true) (hS : P.D + 1 ≤ P.S) :
    MovesGood P ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) t :=
  fun _ _ _ _ _ _ _ hj ho h => (template_free hc ht hP hS hj ho h).2

/-- The templates of the moves at `t = 1`. -/
theorem movesGood_one (hc : ∀ m ∈ ms, prob.one.ChgOk m) (ht : t.ok 14 8 false ms = true)
    (hP : P.ok = true) : MovesGood P ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) t :=
  fun _ _ _ _ _ _ _ hj ho h => (template_one hc ht hP hj ho h).2

end QED.FourLoop.LoopB.Families
