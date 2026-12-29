/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetData
public import QED.FourLoop.GroupV.TargetCoefficients
public import QED.FourLoop.GroupV.Relations.LaurentExpansionCheck
public import QED.FourLoop.GroupV.Relations.JoinedClosingSum
public import QED.FourLoop.GroupV.Relations.WideLimit

/-!
# The reduction of a target by tables of relations

A table whose tests hold is a combination of labels that tends to zero (`Tab.Good.limit`). If the
target is the sum of tables and of the final integrals with their coefficients, in each order in `d
- 4`, it tends to the sum of the final integrals at `d = 4` (`isReduced_of_tables`).
-/

open Finset Filter Topology Asymptotics
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)

open QED.FourLoop.GroupV

@[expose] public section

namespace QED.FourLoop.GroupV

/-! ### Tables -/

/-- One table: files `F`, closing rows `J`, the remaining chunks `R`, and the numbers `g` of the
remaining rows at each label, all with the denominator `Den`. -/
structure Tab where
  {ι κ : Type}
  [fι : Fintype ι]
  [fκ : Fintype κ]
  F : ι → Relations.File
  J : κ → Relations.File
  φ : ι → ℕ → κ × ℕ
  R : Finset (κ × ℕ)
  Den : ℤ
  g : ℕ → List ℤ

attribute [instance] Tab.fι Tab.fκ

/-- What the kernel tests of one table give. -/
structure Tab.Good (A : Tab) (K : Finset ℕ) : Prop where
  joined : Relations.Joined A.F A.J A.φ A.R
  files : ∀ i, (A.F i).Good
  den : A.Den ≠ 0
  labs : ∀ x ∈ A.R, ∀ L ∈ (A.J x.1).labs x.2, Relations.unp (A.J x.1).fam L ∈ K
  rest : ∀ y ∈ K, Relations.zeroLab y = false → ∀ k < 16, ∑ x ∈ A.R, ∑ r ∈ range 32,
    (if (((A.J x.1).labs x.2)[r]?).map (Relations.unp (A.J x.1).fam) = some y then
      Relations.zd ((Relations.dat (A.J x.1).T x.2).v.sel r) k else 0) = -(A.g y).getD k 0

/-- A combination of labels with the orders `o` tends to zero. -/
def TabLimit (K : Finset ℕ) (o : ℕ → ℤ → ℚ) : Prop :=
  Tendsto (fun d : ℝ => ∑ y ∈ K, laurent (o y) ((d : ℂ) - 4) * Relations.val d y) toFour (𝓝 0)

/-- **`Relations.Joined.target` for one table.** The free functions `t` are here the numbers
themselves. -/
theorem Tab.Good.limit {A : Tab} {K : Finset ℕ} (h : A.Good K) (hK : ∀ y ∈ K, Relations.LabOk y) :
    TabLimit K fun y => tableOrder A.Den (A.g y) := by
  refine h.joined.target' h.files toFour_nhds toFour_irr_real K hK
    (fun y d => laurent (tableOrder A.Den (A.g y)) ((d : ℂ) - 4)) h.den A.g h.labs (fun y _ _ =>
        ?_) h.rest
  have hD : (A.Den : ℂ) ≠ 0 := by exact_mod_cast h.den
  refine (isBigO_zero _ _).congr_left fun d => ?_
  rw [laurent_tableOrder, mul_div_cancel₀ _ hD, sub_self]

/-- A table may enter with a sign or another factor. -/
theorem TabLimit.scale {K : Finset ℕ} {o : ℕ → ℤ → ℚ} (h : TabLimit K o) (s : ℚ) :
    TabLimit K fun y k => s * o y k := by
  have h1 := h.const_mul (s : ℂ)
  rw [mul_zero] at h1
  refine h1.congr fun d => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [laurent, laurent, ← mul_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => by push_cast; ring

/-- One table in the wide format: files `F`, closing rows `J`, the remaining chunks `R`, and the
numbers `g` of the remaining rows at each label, all with the denominator `Den`. -/
structure WideTab where
  {ι κ : Type}
  [fι : Fintype ι]
  [fκ : Fintype κ]
  F : ι → Relations.File
  J : κ → Relations.File
  φ : ι → ℕ → κ × ℕ
  R : Finset (κ × ℕ)
  Den : ℤ
  g : ℕ → List ℤ

attribute [instance] WideTab.fι WideTab.fκ

/-- What the kernel tests of the table give. -/
structure WideTab.Good (A : WideTab) (K : Finset ℕ) : Prop where
  joined : Relations.Wide.Joined A.F A.J A.φ A.R
  files : ∀ i, Relations.Wide.File.Good (A.F i)
  den : A.Den ≠ 0
  labs : ∀ x ∈ A.R, ∀ L ∈ (A.J x.1).labs x.2, Relations.unp (A.J x.1).fam L ∈ K
  rest : ∀ y ∈ K, Relations.zeroLab y = false → ∀ k < 17, ∑ x ∈ A.R, ∑ r ∈ range 32,
    (if (((A.J x.1).labs x.2)[r]?).map (Relations.unp (A.J x.1).fam) = some y then
      Relations.Wide.zd ((Relations.dat (A.J x.1).T x.2).v.sel r) k else 0) = -(A.g y).getD k 0

/-- The combination of labels of a table in the wide format tends to zero. -/
theorem WideTab.Good.limit {A : WideTab} {K : Finset ℕ} (h : A.Good K)
    (hK : ∀ y ∈ K, Relations.LabOk y) :
    TabLimit K fun y => Relations.Wide.ordC A.Den (A.g y) :=
  h.joined.tabLimit h.files K hK h.den A.g h.labs h.rest

/-- The coefficient of the order `n` in a polynomial in `d - 4`. -/
def polynomialOrder (P : List ℤ) (n : ℤ) : ℚ := if 0 ≤ n then (P.getD n.toNat 0 : ℚ) else 0

/-- The orders of the padded list are those of the polynomial. -/
theorem tableOrder_paddedCoefficients (P : List ℤ) {k : ℕ} (hk : k < 17) :
    tableOrder 1 (TargetRows.Data.paddedCoefficients P) ((k : ℤ) - 12) =
        polynomialOrder P ((k : ℤ) - 12) := by
  interval_cases k <;> simp [tableOrder, polynomialOrder, TargetRows.Data.paddedCoefficients,
      List.range_succ]

/-- **The reduction for a set whose labels are those of the seventeen hosts.** The tables `A` have
the orders `-11` to `4`, the tables `o'` more. The test `seam` compares whole numbers after
multiplication with the denominators. -/
theorem isReduced_of_tables {S : SetData} (hval : S.val = Relations.val)
    (hK : ∀ y ∈ S.K, Relations.LabOk y)
    {J J' : Type} [Fintype J] [Fintype J'] {A : J → Tab} (hA : ∀ j, (A j).Good S.K) (s : J → ℚ)
    {o' : J' → ℕ → ℤ → ℚ} (hA' : ∀ j, TabLimit S.K (o' j))
    {DT : ℤ} (hDT : DT ≠ 0) {gT : ℕ → List ℤ} {vT : ℕ → ℕ}
    (hT : ∀ y ∈ S.K, Relations.zeroLab y = false →
      Relations.expOk DT (S.num y) (S.den y) (vT y) (gT y) = true)
    {cof : ℕ → ℤ → ℚ} {q : ℕ → ℕ → ℚ}
    (seam : ∀ y ∈ S.K, Relations.zeroLab y = false → ∀ k : ℕ, k < 17 →
      tableOrder DT (gT y) ((k : ℤ) - 12) = ∑ j, s j * tableOrder (A j).Den ((A j).g y)
          ((k : ℤ) - 12) +
        ∑ j, o' j y ((k : ℤ) - 12) + ∑ i ∈ S.I, cof i ((k : ℤ) - 12) * q i y)
    (hneg : ∀ i ∈ S.I, ∀ k : ℕ, k < 12 → cof i ((k : ℤ) - 12) = 0)
    (hC : ∀ i ∈ S.I, cof i 0 = S.C i)
    (hx : ∀ i ∈ S.I, S.C i ≠ 0 → Tendsto (fun d => ∑ y ∈ S.K,
        (q i y : ℂ) * Relations.val d y) toFour
      (𝓝 (S.G 0 (S.loc i) : ℂ)))
    (hb : ∀ i ∈ S.I, S.C i = 0 →
      (fun d => ∑ y ∈ S.K, (q i y : ℂ) * Relations.val d y) =O[toFour] fun _ => (1 : ℂ)) :
    S.IsReduced := by
  have h1 := tendsto_target_of_tables (val := Relations.val) (K := S.K)
      (Z := fun y => Relations.zeroLab y = true) (T := S.targetCoefficient)
    (oT := fun y => tableOrder DT (gT y))
    (o := Sum.elim (fun j y k => s j * tableOrder (A j).Den ((A j).g y) k) o') (I := S.I)
        (cof := cof) (q := q)
    (x := fun i => (S.G 0 (S.loc i) : ℂ))
    (fun y _ hz => by
      filter_upwards [toFour_irr_real, Relations.TermLimit.eventually_pos toFour_nhds] with d h1 h2
      exact Relations.zero_val' hz h1 h2)
    (fun y hy => Relations.TermLimit.pole (hK y hy) toFour_nhds toFour_irr_real)
    (fun y hy hz => sub_laurent_isBigO hDT (Relations.exp_ok' (hT y hy (by simpa using hz))
      (tendsto_nhdsWithin_iff.2 ⟨toFour_nhds,
          Relations.TermLimit.eventually_ne_four toFour_irr_real⟩)))
    (fun j => match j with
      | .inl j => ((hA j).limit hK).scale (s j)
      | .inr j => hA' j)
    (fun y hy hz k hk => by
      rw [Fintype.sum_sum_type]
      exact seam y hy (by simpa using hz) k hk)
    hneg (fun i hi h => hx i hi (hC i hi ▸ h)) (fun i hi h => hb i hi (hC i hi ▸ h))
  rw [SetData.IsReduced, hval]
  refine h1.trans_eq (congrArg 𝓝 ?_)
  rw [SetData.total]
  push_cast
  exact sum_congr rfl fun i hi => by rw [hC i hi]

end QED.FourLoop.GroupV
