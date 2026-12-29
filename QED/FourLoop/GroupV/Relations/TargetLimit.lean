/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.JoinedClosingSum
public import QED.FourLoop.GroupV.Relations.ClosingFileLimit
public import QED.FourLoop.GroupV.Relations.ZeroSectorValues

/-!
# Target Limit

How the closing-row identities give the limiting relation for the target integrals.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV Finset Filter Topology QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)
open scoped Asymptotics

namespace QED.FourLoop.GroupV.Relations

/-- The sum of the remaining closing rows tends to zero near dimension four. -/
theorem Joined.tendsto' {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → File} {J : κ → File} {φ : ι →
    ℕ → κ × ℕ} {R : Finset (κ × ℕ)} (h : Joined F J φ R) (hF : ∀ i, (F i).Good)
    {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) :
    Tendsto (fun d : ℝ => restSum J R (val d) ((d : ℂ) - 4)) l (𝓝 0) := by
  have h1 : Tendsto (fun d : ℝ => ∑ i, (F i).closing (val d) ((d : ℂ) - 4)) l (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ => (hF i).tendsto' hl hi
  have h2 := h1.neg
  rw [neg_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hi] with d hd
  have he : (d : ℂ) - 4 ≠ 0 := by
    rw [sub_ne_zero]; intro h4; exact hd 4 (by rw [h4]; norm_num)
  linear_combination -(h.sum' (val d) he)

/-- Reads the packed host label at a remaining closing-row index, if present. -/
private def restKey {κ : Type} (J : κ → File) (x : (κ × ℕ) × ℕ) : Option ℕ :=
  (((J x.1.1).labs x.1.2)[x.2]?).map (unp (J x.1.1).fam)

/-- The sum of the remaining closing-row multipliers for one host label. -/
private noncomputable def restWeight {κ : Type} (J : κ → File) (R : Finset (κ × ℕ))
    (y : ℕ) (e : ℂ) : ℂ :=
  ∑ x ∈ R ×ˢ range 32, if restKey J x = some y then mu (J x.1.1).T x.1.2 x.2 e else 0

private theorem sum_label (K : Finset ℕ) (o : Option ℕ) (f : ℕ → ℕ) (v : ℕ → ℂ)
    (m : ℂ) (h : ∀ L, o = some L → f L ∈ K) :
    m * o.elim 0 (fun L => v (f L)) =
      ∑ y ∈ K, (if o.map f = some y then m else 0) * v y := by
  cases o with
  | none => simp
  | some L =>
    symm
    rw [sum_eq_single (f L)]
    · simp
    · intro y _ hne
      simp [Ne.symm hne]
    · exact fun hn => (hn (h L rfl)).elim

private theorem restSum_by_label {κ : Type} (J : κ → File) (R : Finset (κ × ℕ))
    (K : Finset ℕ) (hR : ∀ x ∈ R, ∀ L ∈ (J x.1).labs x.2, unp (J x.1).fam L ∈ K)
    (v : ℕ → ℂ) (e : ℂ) : restSum J R v e = ∑ y ∈ K, restWeight J R y e * v y := by
  rw [restSum, ← sum_product']
  simp only [restWeight, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  exact sum_label K _ _ v _ fun L he =>
    hR x.1 (mem_product.mp hx).1 L (List.mem_of_getElem? he)

private theorem restWeight_eq {κ : Type} (J : κ → File) (R : Finset (κ × ℕ))
    (y : ℕ) (g : List ℤ) (e : ℂ)
    (hg : ∀ k < 16, ∑ x ∈ R, ∑ r ∈ range 32,
      (if restKey J (x,r) = some y then zd ((dat (J x.1).T x.2).v.sel r) k else 0) =
      -g.getD k 0) :
    restWeight J R y e = -(∑ k ∈ range 16, (g.getD k 0 : ℂ) * e ^ ((k : ℤ) - 11)) := by
  have hf (x : (κ × ℕ) × ℕ) :
      (if restKey J x = some y then mu (J x.1.1).T x.1.2 x.2 e else 0) =
      ∑ k ∈ range 16,
        ((if restKey J x = some y then zd ((dat (J x.1.1).T x.1.2).v.sel x.2) k else 0 : ℤ) : ℂ) *
          e ^ ((k : ℤ) - 11) := by
    by_cases hx : restKey J x = some y <;> simp [hx, mu, lam]
  rw [restWeight, sum_congr rfl (fun x _ => hf x), sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_mul, ← Int.cast_sum, Finset.sum_product R (range 32)]
  rw [hg k (mem_range.mp hk), Int.cast_neg, neg_mul]

/-- The target combination of integrals tends to zero when the checked Laurent coefficients cancel.
-/
theorem Joined.target' {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → File} {J : κ → File} {φ : ι → ℕ
    → κ × ℕ} {R : Finset (κ × ℕ)} (h : Joined F J φ R) (hF : ∀ i, (F i).Good)
    {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (K : Finset ℕ) (hK : ∀ y ∈ K, LabOk y)
        (t : ℕ → ℝ → ℂ) {Den : ℤ} (hD : Den ≠ 0) (g : ℕ → List ℤ)
    (hR : ∀ x ∈ R, ∀ L ∈ (J x.1).labs x.2, unp (J x.1).fam L ∈ K)
    (ht : ∀ y ∈ K, zeroLab y = false → (fun d : ℝ => (Den : ℂ) * t y d - ∑ k ∈ range 16, ((g y).getD
        k 0 : ℂ) * ((d : ℂ) - 4) ^ ((k : ℤ) - 11)) =O[l] fun d => ((d : ℂ) - 4) ^ 5)
    (hg : ∀ y ∈ K, zeroLab y = false → ∀ k < 16, ∑ x ∈ R, ∑ r ∈ range 32, (if (((J x.1).labs
        x.2)[r]?).map (unp (J x.1).fam) = some y then zd ((dat (J x.1).T x.2).v.sel r) k else 0) =
        -(g y).getD k 0) :
    Tendsto (fun d : ℝ => ∑ y ∈ K, t y d * val d y) l (𝓝 0) := by
  have he0 : Tendsto (fun d : ℝ => (d : ℂ) - 4) l (𝓝 0) := by
    have he := (Complex.continuous_ofReal.tendsto 4).comp
      (show Tendsto (fun d : ℝ => d) l (𝓝 4) from hl)
    simpa using he.sub_const (4 : ℂ)
  have hprod : (fun d : ℝ => ((d : ℂ) - 4) ^ 5 * ((d : ℂ) - 4) ^ (-4 : ℤ)) =ᶠ[l]
      fun d => (d : ℂ) - 4 := by
    filter_upwards [TermLimit.eventually_ne_four hi] with d hd
    have he : (d : ℂ) - 4 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd)
    rw [← zpow_natCast, ← zpow_add₀ he]
    norm_num
  have hterm (y : ℕ) (hy : y ∈ K) :
      Tendsto (fun d : ℝ => ((Den : ℂ) * t y d + restWeight J R y ((d : ℂ) - 4)) * val d y)
        l (𝓝 0) := by
    cases hz : zeroLab y with
    | true =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hi, TermLimit.eventually_pos hl] with d hd hdpos
      rw [zero_val' hz hd hdpos, mul_zero]
    | false =>
      have hO := (ht y hy hz).mul (TermLimit.pole (hK y hy) hl hi)
      refine ((hO.congr' (EventuallyEq.rfl) hprod).trans_tendsto he0).congr fun d => ?_
      change (_ - _) * val d y = _
      rw [restWeight_eq J R y (g y) _ (hg y hy hz), sub_eq_add_neg]
  have hsum : Tendsto
      (fun d : ℝ => ∑ y ∈ K, ((Den : ℂ) * t y d + restWeight J R y ((d : ℂ) - 4)) * val d y)
      l (𝓝 0) := by
    simpa using tendsto_finsetSum K hterm
  have htotal := (hsum.sub (h.tendsto' hF hl hi)).const_mul ((Den : ℂ)⁻¹)
  simp only [sub_zero, mul_zero] at htotal
  refine htotal.congr fun d => ?_
  have hDen : (Den : ℂ) ≠ 0 := by exact_mod_cast hD
  have hsplit :
      (∑ y ∈ K, ((Den : ℂ) * t y d + restWeight J R y ((d : ℂ) - 4)) * val d y) =
        (Den : ℂ) * (∑ y ∈ K, t y d * val d y) + restSum J R (val d) ((d : ℂ) - 4) := by
    rw [restSum_by_label J R K hR, Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by rw [add_mul, mul_assoc]
  change (Den : ℂ)⁻¹ *
    ((∑ y ∈ K, ((Den : ℂ) * t y d + restWeight J R y ((d : ℂ) - 4)) * val d y) -
      restSum J R (val d) ((d : ℂ) - 4)) = _
  rw [hsplit, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hDen, one_mul]


end QED.FourLoop.GroupV.Relations
