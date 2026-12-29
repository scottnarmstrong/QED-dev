/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.NextFiles
public import QED.FourLoop.GroupV.Relations.StoredDigits

/-!
# A table with the orders -17 to 4

The structure `WideTab` of `TableReduction.lean` for the format `Relations.Next` with 22 orders. If
the tests of the kernel hold, the combination of labels tends to zero (`NextTab.Good.limit`), in the
form with a free first order that the sum of the tables takes.
-/

open Finset Filter Topology
open QED.FourLoop.SetThree.Num (toFour)

@[expose] public section

namespace QED.FourLoop.GroupV

/-- One table in the format with 22 orders: files `F`, whose chunks before `stop` are repeated in
the closing rows `J`, the remaining chunks `R`, and the numbers `g` of the remaining rows at each
label, all with the denominator `Den`. -/
structure NextTab where
  {ι κ : Type}
  [fι : Fintype ι]
  [fκ : Fintype κ]
  F : ι → Relations.File
  J : κ → Relations.File
  φ : ι → ℕ → κ × ℕ
  stop : ι → ℕ
  R : Finset (κ × ℕ)
  Den : ℤ
  g : ℕ → List ℤ

attribute [instance] NextTab.fι NextTab.fκ

/-- What the kernel tests of the table give. -/
structure NextTab.Good (A : NextTab) (K : Finset ℕ) : Prop where
  joined : Relations.Next.Joined A.F A.J A.φ A.stop A.R
  files : ∀ i, Relations.Next.File.Good (A.F i)
  den : A.Den ≠ 0
  labs : ∀ x ∈ A.R, ∀ L ∈ (A.J x.1).labs x.2, Relations.unp (A.J x.1).fam L ∈ K
  rest : ∀ y ∈ K, Relations.zeroLab y = false → ∀ k < 22, ∑ x ∈ A.R, ∑ r ∈ range 32,
    (if (((A.J x.1).labs x.2)[r]?).map (Relations.unp (A.J x.1).fam) = some y then
      Relations.Next.zd ((Relations.dat (A.J x.1).T x.2).v.sel r) k else 0) = -(A.g y).getD k 0

/-- A good table of this format is good in the sense of `StoredDigits.lean`. -/
theorem NextTab.Good.stored {A : NextTab} {K : Finset ℕ} (h : A.Good K) :
    Relations.Stored.Table.Good 17 Relations.Next.zd ⟨A.F, A.J, A.φ, A.stop, A.R, A.Den, A.g⟩ K :=
  have good {F : Relations.File} (hF : Relations.Next.File.Good F) :
      Relations.Stored.FileGood 17 Relations.Next.zd F := ⟨hF.right, hF.fam_lt, hF.chunk⟩
  have hj := h.joined
  ⟨⟨fun x => good (hj.good x), hj.only, hj.same, hj.inj, hj.rest, hj.small, hj.vanish⟩,
    fun i => good (h.files i), h.labs, h.rest⟩

/-- The combination of labels of a table with the orders `-17` to `4` tends to zero. -/
theorem NextTab.Good.limit {A : NextTab} {K : Finset ℕ} (h : A.Good K) :
    Tendsto (fun d : ℝ => ∑ y ∈ K,
      laurentFrom 17 (Relations.Stored.storedOrder 17 A.Den (A.g y)) ((d : ℂ) - 4) *
        Relations.val d y) toFour (𝓝 0) :=
  h.stored.limit

end QED.FourLoop.GroupV
