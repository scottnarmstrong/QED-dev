/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.WideAnalysis
public import QED.FourLoop.GroupV.Relations.WideCompactRecords
public import QED.FourLoop.SetThree.Num.SectorSlope

/-!
# Table Limit

The unfolded limit of the rational Laurent polynomials stored in the table.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Wide

open QED.FourLoop.GroupV.Relations Finset Filter Topology
open scoped Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.SetThree.Num (toFour toFour_dims irr_of_dims)

private theorem toFour_nhds : toFour ≤ 𝓝 4 := nhdsWithin_le_nhds

private theorem toFour_irr_real : ∀ᶠ d : ℝ in toFour, Irr d :=
  toFour_dims.mono fun _ hd => irr_of_dims hd

/-- A Laurent polynomial with integer coefficients starting at order `-lo`. -/
noncomputable def lau (n lo : ℕ) (o : ℤ → ℤ) (e : ℂ) : ℂ :=
  ∑ k ∈ range n, (o ((k : ℤ) - lo) : ℂ) * e ^ ((k : ℤ) - lo)

/-- The stored integer numerator at an order from `-12` through `4`. -/
def intOrdC (g : List ℤ) (j : ℤ) : ℤ :=
  if -12 ≤ j ∧ j ≤ 4 then g.getD (j + 12).toNat 0 else 0

/-- The rational Laurent coefficient at the given order. -/
def ordC (Den : ℤ) (g : List ℤ) (j : ℤ) : ℚ :=
  (intOrdC g j : ℚ) / Den

private theorem intOrdC_index (g : List ℤ) {k : ℕ} (hk : k < 17) :
    intOrdC g ((k : ℤ) - 12) = g.getD k 0 := by
  have hr : -12 ≤ (k : ℤ) - 12 ∧ (k : ℤ) - 12 ≤ 4 := by omega
  have hi : ((k : ℤ) - 12 + 12).toNat = k := by omega
  rw [intOrdC, ite_eq_left hr, hi]

/-- Evaluates the stored numerators as the integer Laurent polynomial. -/
theorem lau_intOrdC (g : List ℤ) (e : ℂ) :
    lau 17 12 (intOrdC g) e =
      ∑ k ∈ range 17, (g.getD k 0 : ℂ) * e ^ ((k : ℤ) - 12) := by
  unfold lau
  refine sum_congr rfl fun k hk => ?_
  simp only [Nat.cast_ofNat, intOrdC_index g (mem_range.mp hk)]

/-- Dividing by the common denominator gives the Laurent polynomial of rational coefficients. -/
theorem lau_ordC (Den : ℤ) (g : List ℤ) (e : ℂ) :
    (∑ k ∈ range 17, (ordC Den g ((k : ℤ) - 12) : ℂ) * e ^ ((k : ℤ) - 12)) =
      lau 17 12 (intOrdC g) e / (Den : ℂ) := by
  rw [lau, sum_div]
  refine sum_congr rfl fun k _ => ?_
  simp only [ordC, Rat.cast_div, Rat.cast_intCast, Nat.cast_ofNat]
  ring

/-- The integer Laurent polynomials from the table give a combination tending to zero. -/
theorem Joined.target_lau {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : ι → File} {J : κ → File} {φ : ι → ℕ → κ × ℕ} {R : Finset (κ × ℕ)}
    (h : Joined F J φ R) (hF : ∀ i, QED.FourLoop.GroupV.Relations.Wide.File.Good (F i))
        (K : Finset ℕ)
    (hK : ∀ y ∈ K, LabOk y) (g : ℕ → List ℤ)
    (hR : ∀ x ∈ R, ∀ L ∈ (J x.1).labs x.2, unp (J x.1).fam L ∈ K)
    (hg : ∀ y ∈ K, zeroLab y = false → ∀ k < 17, ∑ x ∈ R, ∑ r ∈ range 32,
      (if (((J x.1).labs x.2)[r]?).map (unp (J x.1).fam) = some y then
        zd ((dat (J x.1).T x.2).v.sel r) k else 0) = -(g y).getD k 0) :
    Tendsto (fun d : ℝ => ∑ y ∈ K, lau 17 12 (intOrdC (g y)) ((d : ℂ) - 4)
        * QED.FourLoop.GroupV.Relations.val d y)
      toFour (𝓝 0) := by
  refine h.target' hF toFour_nhds toFour_irr_real K hK _ (Den := 1) one_ne_zero g hR
    (fun y _ _ => ?_) hg
  refine (Asymptotics.isBigO_zero _ _).congr_left fun d => ?_
  rw [Int.cast_one, one_mul, lau_intOrdC, sub_self]

/-- The unfolded table limit for the rational coefficients `fun y => ordC Den (g y)`. -/
theorem Joined.tabLimit {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : ι → File} {J : κ → File} {φ : ι → ℕ → κ × ℕ} {R : Finset (κ × ℕ)}
    (h : Joined F J φ R) (hF : ∀ i, QED.FourLoop.GroupV.Relations.Wide.File.Good (F i))
        (K : Finset ℕ)
    (hK : ∀ y ∈ K, LabOk y) {Den : ℤ} (hD : Den ≠ 0) (g : ℕ → List ℤ)
    (hR : ∀ x ∈ R, ∀ L ∈ (J x.1).labs x.2, unp (J x.1).fam L ∈ K)
    (hg : ∀ y ∈ K, zeroLab y = false → ∀ k < 17, ∑ x ∈ R, ∑ r ∈ range 32,
      (if (((J x.1).labs x.2)[r]?).map (unp (J x.1).fam) = some y then
        zd ((dat (J x.1).T x.2).v.sel r) k else 0) = -(g y).getD k 0) :
    Tendsto (fun d : ℝ => ∑ y ∈ K,
      (∑ k ∈ range 17,
        (ordC Den (g y) ((k : ℤ) - 12) : ℂ) * ((d : ℂ) - 4) ^ ((k : ℤ) - 12)) *
        QED.FourLoop.GroupV.Relations.val d y) toFour (𝓝 0) := by
  refine h.target' hF toFour_nhds toFour_irr_real K hK _ hD g hR (fun y _ _ => ?_) hg
  have hD' : (Den : ℂ) ≠ 0 := by exact_mod_cast hD
  refine (Asymptotics.isBigO_zero _ _).congr_left fun d => ?_
  rw [lau_ordC, mul_div_cancel₀ _ hD', lau_intOrdC, sub_self]

end QED.FourLoop.GroupV.Relations.Wide
