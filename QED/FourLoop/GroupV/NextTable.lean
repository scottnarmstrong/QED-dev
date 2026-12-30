/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.NextFiles
public import QED.FourLoop.GroupV.Relations.StoredDigits

/-!
# A table with the orders -19 to 4

The structure `WideTab` of `TableReduction.lean` for the format `Relations.Next` with 24 orders. If
the tests of the kernel hold, the combination of labels tends to zero (`NextTab.Good.limit`), in the
form with a free first order that the sum of the tables takes.
-/

open Finset Filter Topology
open QED.FourLoop.SetThree.Num (toFour)

@[expose] public section

namespace QED.FourLoop.GroupV

/-- One table in the format with 24 orders: files `F` with the denominators `p`, whose chunks before
`stop` are repeated in the closing rows `J` with the denominators `q`, the remaining chunks `R`, and
the coefficients `order y` of the remaining rows at the label `y` in each order. -/
structure NextTab where
  {ι κ : Type}
  [fι : Fintype ι]
  [fκ : Fintype κ]
  F : ι → Relations.File
  J : κ → Relations.File
  p : ι → ℤ
  q : κ → ℤ
  φ : ι → ℕ → κ × ℕ
  stop : ι → ℕ
  R : Finset (κ × ℕ)
  order : ℕ → ℤ → ℚ

attribute [instance] NextTab.fι NextTab.fκ

/-- What the kernel tests of the table give. -/
structure NextTab.Good (A : NextTab) (K : Finset ℕ) : Prop where
  joined : Relations.Next.Joined A.F A.J A.p A.q A.φ A.stop A.R
  files : ∀ i, Relations.Next.File.Good (A.F i)
  labs : ∀ x ∈ A.R, ∀ L ∈ (A.J x.1).labs x.2, Relations.unp (A.J x.1).fam L ∈ K
  rest : ∀ y ∈ K, Relations.zeroLab y = false → ∀ k < 24, ∑ x ∈ A.R, ∑ r ∈ range 32,
    (if (((A.J x.1).labs x.2)[r]?).map (Relations.unp (A.J x.1).fam) = some y then
      (Relations.Next.zd ((Relations.dat (A.J x.1).T x.2).v.sel r) k : ℚ) / A.q x.1 else 0) =
        -A.order y ((k : ℤ) - 19)

/-- The combination of labels of a table with the orders `-19` to `4` tends to zero. -/
theorem NextTab.Good.limit {A : NextTab} {K : Finset ℕ} (h : A.Good K) :
    Tendsto (fun d : ℝ => ∑ y ∈ K,
      laurentFrom 19 (A.order y) ((d : ℂ) - 4) * Relations.val d y) toFour (𝓝 0) :=
  have good {F : Relations.File} (hF : Relations.Next.File.Good F) :
      Relations.Stored.FileGood 19 Relations.Next.zd F := ⟨hF.right, hF.fam_lt, hF.chunk⟩
  have hj := h.joined
  have joined : Relations.Stored.Joined 19 Relations.Next.zd A.F A.J A.p A.q A.φ A.stop A.R :=
    ⟨hj.file_ne, hj.table_ne, fun x => good (hj.good x), hj.only, hj.same, hj.inj, hj.rest,
      hj.small, hj.vanish⟩
  joined.tendsto_laurentFrom (fun i => good (h.files i)) K A.order h.labs h.rest

end QED.FourLoop.GroupV
