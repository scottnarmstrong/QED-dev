/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.MoveRows
public import QED.FourLoop.LoopB.RowsOne
public import QED.FourLoop.LoopB.RowsFree0
public import QED.FourLoop.LoopB.RowsFree1
public import QED.FourLoop.LoopB.RowsFree2
public import QED.FourLoop.LoopB.RowsFree3

/-!
# The tables of a certificate for the graphs with a closed electron loop

The relations of integration by parts are proved for all eight families. Here they are joined with
a table `mv` of moves between sectors and of symmetries. The numbers of the relations are

* `4 (5 i + j) + 2 (k - 3)` in `tabOne mv`, for the families `k = 3, 4` at `t = 1`,
* `16 (5 i + j) + 2 k` in `tabFree mv`, for the families `k = 0, …, 7` and every `t > 0`,

for the loop momentum `i < 4` and the added momentum `j ≤ 4`, and `2 o + 1` for the relation `o` of
`mv`.

`target_limit` and `system_limit` are the reductions with these tables: if the finite checks of the
certificate pass and the relations of `mv` hold, then the target is the combination of the master
integrals divided by the common denominator, up to a term that tends to zero for `d → 4`.

`target_limit_moves` and `system_reduction_moves` have as `mv` a table of changes of the loop
momenta. Then all hypotheses are finite checks of data: of the changes (`ChgOk`), of the table
(`MTab.ok`) and of the certificate.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

open Filter Topology
open QED.Algebra.RowCert
open QED.DimReg.GaussCert (Chg MTab)
open QED.DimReg.TwoLoopSESector (Irr)

variable {mv : Tab} {P : QED.Algebra.RowCert.Box} {m n g z : ℕ} {u : ℕ → Side}
  {ms : ℕ → List (ℕ × ℕ)} {r : ℕ → List (List Row)} {s : ℕ → R}

/-- The relations of the families `3` and `4` at `t = 1`, and the relations of `mv`. -/
noncomputable def tabOne (mv : Tab) : Tab := .nd (.nd one3 one4) mv

/-- The relations of the eight families for every `t > 0`, and the relations of `mv`. -/
noncomputable def tabFree (mv : Tab) : Tab :=
  .nd (.nd (.nd (.nd free0 free4) (.nd free2 free6)) (.nd (.nd free1 free5) (.nd free3 free7))) mv

theorem tabOne_all (h : mv.All (OpOne P)) : (tabOne mv).All (OpOne P) := ⟨⟨one3.all, one4.all⟩, h⟩

theorem tabFree_all (hP : P.D + 1 ≤ P.S) (h : mv.All (OpFree P)) : (tabFree mv).All (OpFree P) :=
  ⟨⟨⟨⟨free0.all hP, free4.all hP⟩, ⟨free2.all hP, free6.all hP⟩⟩,
    ⟨⟨free1.all hP, free5.all hP⟩, ⟨free3.all hP, free7.all hP⟩⟩⟩, h⟩

/-- **The reduction of a target at `t = 1`**, for `d → 4`. -/
theorem target_limit
    (h : Checks P (sys (tabOne mv)) (fun i => blocks g (u i) (ms i)) m n r s)
    (hm : mv.All (OpOne P)) (hl : ∀ i < m, labsOk (blocks g (u i) (ms i)) = true)
    (hz : P.low z g = true) (hg : ∑ i ∈ Finset.range P.D, P.digit g i z ≠ 0) (hE : z + 4 < P.E)
    {L : Filter ℝ} (hL : L ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in L, Irr d) :
    Tendsto (fun d : ℝ =>
      ∑ i ∈ Finset.range m, sideVal (prob.packVal 14 d 1) 1 ((d : ℂ) - 4) (u i) -
        (∑ i ∈ Finset.range m, mastersVal P (prob.packVal 14 d 1) 1 ((d : ℂ) - 4) (ms i)) /
          ev 1 ((d : ℂ) - 4) (P.pol g)) L (𝓝 0) :=
  limit_one h (tabOne_all hm) hl hz hg hE hL hi

/-- **The reduction for every `t > 0`**, for `d → 4`, locally uniformly in `t`. -/
theorem system_limit
    (h : Checks P (sys (tabFree mv)) (fun i => blocks g (u i) (ms i)) m n r s)
    (hP : P.D + 1 ≤ P.S) (hm : mv.All (OpFree P))
    (hl : ∀ i < m, labsOk (blocks g (u i) (ms i)) = true) (hz : P.low z g = true) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hg : ∑ i ∈ Finset.range P.D, (P.digit g i z : ℂ) * (t₀ : ℂ) ^ i ≠ 0)
    (hE : z + 4 < P.E) {L : Filter ℝ} (hL : L ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in L, Irr d) :
    Tendsto (fun w : ℝ × ℝ =>
      ∑ i ∈ Finset.range m,
        sideVal (prob.packVal 14 w.1 w.2) (w.2 : ℂ) ((w.1 : ℂ) - 4) (u i) -
        (∑ i ∈ Finset.range m,
          mastersVal P (prob.packVal 14 w.1 w.2) (w.2 : ℂ) ((w.1 : ℂ) - 4) (ms i)) /
          ev (w.2 : ℂ) ((w.1 : ℂ) - 4) (P.pol g)) (L ×ˢ 𝓝 t₀) (𝓝 0) :=
  limit_free h (tabFree_all hP hm) hl hz ht₀ hg hE hL hi

/-- **The exact reduction for every `t > 0`**, for blocks of any form: the system of differential
equations needs the identity itself. -/
theorem system_reduction {l : ℕ → List (ℕ × Side)} (h : Checks P (sys (tabFree mv)) l m n r s)
    (hP : P.D + 1 ≤ P.S) (hm : mv.All (OpFree P)) (hl : ∀ i < m, labsOk (l i) = true) :
    ∃ f : ℕ →₀ Pol2, (∀ L ∈ f.support, RemLab L) ∧
      ∀ d t : ℝ, Irr d → 0 < d → 0 < t →
        ∑ i ∈ Finset.range m, sidesVal P (prob.packVal 14 d t) (t : ℂ) ((d : ℂ) - 4) (l i) =
          ((d : ℂ) - 4) ^ P.E *
            f.sum fun L p => ev (t : ℂ) ((d : ℂ) - 4) p * prob.packVal 14 d t L := by
  obtain ⟨f, h1, h2⟩ := reduction_free h (tabFree_all hP hm) hl
  exact ⟨f, fun L hL => remLab_of_rem
    (Tab.seeds ((tabFree_all hP hm).imp fun _ _ h => h.2.1)) hl (h1 L hL), h2⟩

/-! ### The table of moves given by changes of the loop momenta -/

/-- **The reduction of a target at `t = 1`**, for `d → 4`. The changes `cs` have to be good at mass
`1`. -/
theorem target_limit_moves {cs : List Chg} {t : MTab} (hc : ∀ c ∈ cs, prob.one.ChgOk c)
    (ht : t.ok 14 8 false cs = true)
    (h : Checks P (sys (tabOne (t.tab 56))) (fun i => blocks g (u i) (ms i)) m n r s)
    (hl : ∀ i < m, labsOk (blocks g (u i) (ms i)) = true)
    (hz : P.low z g = true) (hg : ∑ i ∈ Finset.range P.D, P.digit g i z ≠ 0) (hE : z + 4 < P.E)
    {L : Filter ℝ} (hL : L ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in L, Irr d) :
    Tendsto (fun d : ℝ =>
      ∑ i ∈ Finset.range m, sideVal (prob.packVal 14 d 1) 1 ((d : ℂ) - 4) (u i) -
        (∑ i ∈ Finset.range m, mastersVal P (prob.packVal 14 d 1) 1 ((d : ℂ) - 4) (ms i)) /
          ev 1 ((d : ℂ) - 4) (P.pol g)) L (𝓝 0) :=
  target_limit h (moves_one hc ht) hl hz hg hE hL hi

/-- **The exact reduction for every `t > 0`**, with changes `cs` that are good for every mass. -/
theorem system_reduction_moves {cs : List Chg} {t : MTab} (hc : ∀ c ∈ cs, prob.ChgOk c)
    (ht : t.ok 14 8 true cs = true) {l : ℕ → List (ℕ × Side)}
    (h : Checks P (sys (tabFree (t.tab 56))) l m n r s) (hP : P.D + 1 ≤ P.S)
    (hl : ∀ i < m, labsOk (l i) = true) :
    ∃ f : ℕ →₀ Pol2, (∀ L ∈ f.support, RemLab L) ∧
      ∀ d t : ℝ, Irr d → 0 < d → 0 < t →
        ∑ i ∈ Finset.range m, sidesVal P (prob.packVal 14 d t) (t : ℂ) ((d : ℂ) - 4) (l i) =
          ((d : ℂ) - 4) ^ P.E *
            f.sum fun L p => ev (t : ℂ) ((d : ℂ) - 4) p * prob.packVal 14 d t L :=
  system_reduction h hP (moves_free hc hP ht) hl

end QED.FourLoop.LoopB.Families
