/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cJ
public import QED.ThreeLoopE.SetEI1LP
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.DimReg.F3cJetSym
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The master `I₁` as a value of `f3c`

`f3cLRI1` combines four labels of `f3c` that lower one of the lines `1, 4, 5, 9` of the label with
all eight powers equal to one. In dimension `d + 2` each of them is a sum over the monomials of
`∂ᵢG` of integrals with all powers at least one (`val_lowered`, `val_ninth`). In the combination
only the monomials of `i1Q` remain (`lowered_combination`), and `i1_lp_eq_i1PInt` gives `I₁`.

The integrals over the seven-line faces are not used: the values at labels with a zero power are
the continued ones, given by raising that line.
-/

public section

open Complex MeasureTheory QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.F3cJet QED.DimReg.ThreeLoop QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr poch)
open scoped Nat

namespace QED.ThreeLoopE

/-! ### Sums over lists of exponents -/

/-- `ZPoly.isZeroB` is sound for every function of the exponents, not only for monomials. -/
private theorem sum_eq_zero_of_isZeroB {P : ZPoly} (hP : ZPoly.isZeroB P = true)
    (h : List ℕ → ℂ) : (P.map fun t => (t.2 : ℂ) * h t.1).sum = 0 := by
  have h1 : LinComb.eval (fun l => h (l.map Int.toNat)) 0 (ZPoly.toLC P) =
      (P.map fun t => (t.2 : ℂ) * h t.1).sum := by
    rw [ZPoly.toLC, LinComb.eval_sumTree, List.map_map]
    clear hP
    induction P with
    | nil => rfl
    | cons t P ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
      cases h0 : intIsZero t.2
      · simp only [Function.comp_apply, h0, Bool.cond_false, LinComb.eval_cons,
          LinComb.eval_nil, Poly.eval_cons, Poly.eval_nil]
        simp [Function.comp_def]
      · rw [Function.comp_apply, h0, Bool.cond_true, LinComb.eval_nil, eq_zero_of_intIsZero h0]
        simp
  simp only [ZPoly.isZeroB, List.isEmpty_iff] at hP
  rw [← h1, hP]
  rfl

/-! ### Labels with one lowered line -/

variable {N : ℕ}

private theorem poch_one (k : ℕ) : poch 1 k = (k ! : ℂ) := by
  have h := TwoLoopSESector.inv_Gamma_eq_poch 1 k
  rw [Gamma_one, inv_one, add_comm, Gamma_nat_eq_factorial] at h
  exact ((eq_mul_inv_iff_mul_eq₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero)).1 h).symm.trans
    (one_mul _)

/-- The continued integral with the powers `1 + β`. -/
private noncomputable def shiftJ (F : FacetFamily N) (D : ℂ) (β : List ℕ) : ℂ :=
  F.Jline (fun j => 1 + (β.getD j 0 : ℤ)) D 0

/-- The value at the powers `1 + β` in dimension `d + 2`, with the factors that come from a lowered
line in dimension `d`. -/
private theorem poch_mul_val (F : FacetFamily N) {d : ℂ} (hd : Irr d) (β : List ℕ) (z : ℂ)
    (hz : z = F.Lp * d / 2 - (N - 1)) (hβ : ∑ j : Fin N, β.getD j 0 + 1 ≤ F.Lp) :
    poch z (F.Lp - (∑ j : Fin N, β.getD j 0 + 1)) * (∏ j : Fin N, ((β.getD j 0)! : ℂ)) *
      F.toLineFamily.val (fun j => 1 + (β.getD j 0 : ℤ)) (d + 2) =
      Gamma (d / 2 + 1) * (Gamma z)⁻¹ * shiftJ F (d + 2) β := by
  have h1 : ∏ j : Fin N, ((β.getD j 0)! : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 (j : Fin N) : Gamma (((1 + (β.getD j 0 : ℤ) : ℤ) : ℂ)) = ((β.getD j 0)! : ℂ) := by
    rw [← Gamma_nat_eq_factorial]; push_cast; rw [add_comm]
  have h3 : (F.Lp : ℂ) * (d + 2) / 2 - ∑ j : Fin N, ((1 + (β.getD j 0 : ℤ) : ℤ) : ℂ) =
      z + (F.Lp - (∑ j : Fin N, β.getD j 0 + 1) : ℕ) := by
    rw [hz, Nat.cast_sub hβ]
    push_cast
    rw [Finset.sum_add_distrib]
    simp
    ring
  rw [F.toLineFamily.val_of_pos (fun j => by omega) hd.add_two, LineFamily.normF,
    FacetFamily.lineNu_at_zero, FacetFamily.lineD_at_zero,
    show F.toLineFamily.Lp = F.Lp from rfl, h3,
    TwoLoopSESector.inv_Gamma_eq_poch z (F.Lp - (∑ j : Fin N, β.getD j 0 + 1)),
    show (d + 2) / 2 = d / 2 + 1 by ring]
  simp only [h2, Finset.prod_inv_distrib]
  change _ * _ * (_ * _ * _ * shiftJ F (d + 2) β) = _
  field_simp

/-- The exponent `α` with one power of the line `i` removed. -/
private def lowerL (N i : ℕ) (α : List ℕ) : List ℕ :=
  (List.range N).map fun j => α.getD j 0 - if j = i then 1 else 0

/-- **The value with the line `i` removed from the label `(1, …, 1)`**, by the monomials of `∂ᵢG` in
dimension `d + 2`. -/
private theorem val_lowered (F : FacetFamily N) (i : Fin N) {d : ℂ} (hd : Irr d) :
    F.toLineFamily.val (fun j => if j = i then 0 else 1) d =
      Gamma (d / 2 + 1) * (Gamma (F.Lp * d / 2 - (N - 1)))⁻¹ *
        ((jetRaise i (ZPoly.ofN F.G)).map fun t =>
          (t.2 : ℂ) * shiftJ F (d + 2) (lowerL N i t.1)).sum := by
  rw [F.toLineFamily.val_eq_raised i _ hd, ← List.sum_map_mul_left]
  change ((ZPoly.toML (jetRaise i (ZPoly.ofN F.G))).map _).sum = _
  rw [ZPoly.toML, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  obtain ⟨h1, h2⟩ := F.toLineFamily.raise_spec i _ (List.mem_map_of_mem ht)
  replace h1 : 1 ≤ t.1.getD i 0 := h1
  replace h2 : ∑ j : Fin N, t.1.getD j 0 ≤ F.Lp := h2
  have hg (j : Fin N) : (lowerL N i t.1).getD j 0 = t.1.getD j 0 - if j = i then 1 else 0 := by
    simp [lowerL, Fin.ext_iff]
  have hs : ∑ j : Fin N, (lowerL N i t.1).getD j 0 + 1 = ∑ j : Fin N, t.1.getD j 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j : Fin N => t.1.getD j 0) (Finset.mem_univ i),
      Finset.sum_congr rfl fun j hj => (hg j).trans
        (by rw [ite_eq_right (Finset.ne_of_mem_erase hj), Nat.sub_zero]), hg, ite_eq_left rfl]
    omega
  have hz : (F.Lp : ℂ) * d / 2 - ∑ j : Fin N, ((if j = i then 0 else 1 : ℤ) : ℂ) =
      F.Lp * d / 2 - (N - 1) := by
    simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem]
    rw [Nat.cast_sub (by have := i.pos; omega), Nat.cast_one]
  have hv : (fun j => if j = i then 0 else 1 : Fin N → ℤ) + LineFamily.natZ
      (fun j : Fin N => t.1.getD j 0) = fun j : Fin N => 1 + ((lowerL N i t.1).getD j 0 : ℤ) := by
    funext j
    simp only [Pi.add_apply, LineFamily.natZ, hg]
    split_ifs with h
    · subst h; omega
    · omega
  have hp : poch ((if i = i then 0 else 1 : ℤ) + 1 : ℂ) (t.1.getD i 0 - 1) *
      ∏ j ∈ Finset.univ.erase i, poch ((if j = i then 0 else 1 : ℤ) : ℂ) (t.1.getD j 0) =
      ∏ j : Fin N, (((lowerL N i t.1).getD j 0)! : ℂ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hg, ite_eq_left rfl, ite_eq_left rfl]
    simp only [Int.cast_zero, zero_add, poch_one]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hg, ite_eq_right (Finset.ne_of_mem_erase hj), ite_eq_right (Finset.ne_of_mem_erase hj),
      Int.cast_one, poch_one, Nat.sub_zero]
  have h := poch_mul_val F hd (lowerL N i t.1) _ rfl (hs.trans_le h2)
  rw [hs, ← hp, ← hv, ← hz] at h
  simp only [Function.comp_apply, LineFamily.rho', FacetFamily.lineNu_at_zero,
    FacetFamily.lineD_at_zero]
  rw [← hz]
  refine (Eq.trans ?_ (congrArg ((t.2 : ℂ) * ·) h)).trans (by ring)
  simp only [mul_assoc]
  rfl

/-! ### The four labels -/

/-- The monomials of `∂₉G` at `x₉ = 0` (generated). -/
private def ninthL : ZPoly := [
  ([1, 0, 1, 0, 0, 0, 0, 0], 1), ([1, 0, 0, 0, 0, 1, 0, 0], 1), ([1, 0, 0, 0, 0, 0, 1, 0], 1),
  ([1, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 1, 1, 0, 0, 0, 0, 0], 1), ([0, 1, 0, 0, 0, 1, 0, 0], 1),
  ([0, 1, 0, 0, 0, 0, 1, 0], 1), ([0, 1, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 1, 1, 0, 0, 0, 0], 1),
  ([0, 0, 1, 0, 0, 0, 1, 0], 1), ([0, 0, 0, 1, 0, 1, 0, 0], 1), ([0, 0, 0, 1, 0, 0, 1, 0], 1),
  ([0, 0, 0, 1, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 0, 1, 1, 0], 1), ([0, 0, 0, 0, 0, 0, 1, 1], 1),
  ([1, 0, 0, 0, 0, 2, 0, 0], 1), ([1, 0, 0, 0, 0, 1, 1, 0], 2), ([1, 0, 0, 0, 0, 1, 0, 1], 2),
  ([1, 0, 0, 0, 0, 0, 2, 0], 1), ([1, 0, 0, 0, 0, 0, 1, 1], 2), ([1, 0, 0, 0, 0, 0, 0, 2], 1),
  ([0, 1, 0, 0, 0, 2, 0, 0], 1), ([0, 1, 0, 0, 0, 1, 1, 0], 2), ([0, 1, 0, 0, 0, 1, 0, 1], 2),
  ([0, 1, 0, 0, 0, 0, 2, 0], 1), ([0, 1, 0, 0, 0, 0, 1, 1], 2), ([0, 1, 0, 0, 0, 0, 0, 2], 1),
  ([0, 0, 1, 2, 0, 0, 0, 0], 1), ([0, 0, 1, 1, 0, 0, 1, 0], -2), ([0, 0, 1, 0, 0, 0, 2, 0], 1),
  ([0, 0, 0, 2, 0, 1, 0, 0], 1), ([0, 0, 0, 2, 0, 0, 1, 0], 1), ([0, 0, 0, 2, 0, 0, 0, 1], 1),
  ([0, 0, 0, 1, 0, 2, 0, 0], 1), ([0, 0, 0, 1, 0, 1, 1, 0], 2), ([0, 0, 0, 1, 0, 1, 0, 1], 2),
  ([0, 0, 0, 1, 0, 0, 2, 0], 1), ([0, 0, 0, 1, 0, 0, 1, 1], 2), ([0, 0, 0, 1, 0, 0, 0, 2], 1),
  ([0, 0, 0, 0, 0, 2, 1, 0], 1), ([0, 0, 0, 0, 0, 1, 2, 0], 1), ([0, 0, 0, 0, 0, 1, 1, 1], 2),
  ([0, 0, 0, 0, 0, 0, 2, 1], 1), ([0, 0, 0, 0, 0, 0, 1, 2], 1)]

private theorem ninthL_eq : jetTermList 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3cU9 ++ f3cΦ9)
    [1, 1, 1, 1, 1, 1, 1, 1, -1] 8 1 = ninthL.map fun t =>
      (t.2 * ((∏ j : Fin 8, (t.1.getD j 0)! : ℕ) : ℤ), ∑ j : Fin 8, t.1.getD j 0,
        (List.range 8).map fun j => 1 + (t.1.getD j 0 : ℤ)) := by
  decide +kernel

private theorem ninthL_deg : ∀ t ∈ ninthL, ∑ j : Fin 8, t.1.getD j 0 + 1 ≤ 4 := by
  decide +kernel

/-- **The value with ninth power `-1`**, by the monomials of `∂₉G`. -/
private theorem val_ninth {d : ℂ} (hd : Irr d) :
    f3cSplit9.jet.jetVal (toVec 9 [1, 1, 1, 1, 1, 1, 1, 1, -1]) d =
      Gamma (d / 2 + 1) * (Gamma (2 * d - 7))⁻¹ *
        (ninthL.map fun t => (t.2 : ℂ) * shiftJ f3cFacet (d + 2) t.1).sum := by
  rw [JetFamily.jetVal_eq_list _ rfl _ 8 1 (Or.inr (by decide +kernel)) (by decide),
    show List.ofFn (fun i => (f3cSplit9.jet.g i : ℕ)) = [0, 1, 2, 3, 4, 5, 6, 7] by rfl]
  change ((jetTermList 9 _ (f3cU9 ++ f3cΦ9) _ 8 1).map _).sum = _
  rw [ninthL_eq, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have h := poch_mul_val f3cFacet hd t.1 (2 * d - 7)
    (by rw [show f3cFacet.Lp = 4 from rfl]; push_cast; ring) (ninthL_deg t ht)
  have hv : toVec 8 ((List.range 8).map fun j => 1 + (t.1.getD j 0 : ℤ)) =
      fun j : Fin 8 => 1 + (t.1.getD j 0 : ℤ) := by
    funext j; simp [toVec]
  have hs : ∑ b, ((toVec 9 [1, 1, 1, 1, 1, 1, 1, 1, -1] b : ℤ) : ℂ) = 7 := by
    rw [← Int.cast_sum, show ∑ b, toVec 9 [1, 1, 1, 1, 1, 1, 1, 1, -1] b = 7 by decide]
    norm_num
  simp only [Function.comp_apply, JetFamily.termVal, hv, hs]
  change _ * (poch (((4 : ℕ) : ℂ) * d / 2 - 7) (4 * 1 - _) * f3cFacet.toLineFamily.val _ _) = _
  rw [show ((4 : ℕ) : ℂ) * d / 2 - 7 = 2 * d - 7 by push_cast; ring, mul_one, Nat.cast_one, mul_one]
  change poch _ (4 - _) * _ * _ = _ at h
  push_cast at h ⊢
  linear_combination (t.2 : ℂ) * h

/-- The monomials of `∂ᵢG`. -/
private def lowL (i : ℕ) : ZPoly :=
  (jetRaise i (ZPoly.ofN f3cFacetG)).map fun t => (lowerL 8 i t.1, t.2)

/-- `½ (∂₁ - ∂₄ + ∂₅ - ∂₉) G = i1Q` at `x₉ = 0`, on lists of exponents. -/
private theorem lowered_combination (h : List ℕ → ℂ) :
    ((lowL 0).map fun t => (t.2 : ℂ) * h t.1).sum - ((lowL 3).map fun t => (t.2 : ℂ) * h t.1).sum
      + ((lowL 4).map fun t => (t.2 : ℂ) * h t.1).sum - (ninthL.map fun t => (t.2 : ℂ) * h t.1).sum
      = 2 * (i1QList.map fun t => (t.2 : ℂ) * h (permExp i1Perm t.1)).sum := by
  have h1 := sum_eq_zero_of_isZeroB (P := lowL 0 ++ ZPoly.smul (-1) (lowL 3) ++ lowL 4 ++
    ZPoly.smul (-1) ninthL ++ i1QList.map fun t => (permExp i1Perm t.1, -2 * t.2))
    (by decide +kernel) h
  have h2 (c : ℤ) (P : ZPoly) : ((ZPoly.smul c P).map fun t => (t.2 : ℂ) * h t.1).sum =
      c * (P.map fun t => (t.2 : ℂ) * h t.1).sum := by
    rw [ZPoly.smul, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp [mul_assoc]
  have h3 : ((i1QList.map fun t => (permExp i1Perm t.1, -2 * t.2)).map fun t : List ℕ × ℤ =>
      (t.2 : ℂ) * h t.1).sum =
      -2 * (i1QList.map fun t => (t.2 : ℂ) * h (permExp i1Perm t.1)).sum := by
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply]
    push_cast
    ring
  simp only [List.map_append, List.sum_append, h2, h3] at h1
  push_cast at h1
  linear_combination h1

private theorem f3cJ_lowered (i : Fin 8) {k : ℕ} (hk : i = k) (l : List ℤ)
    (h0 : ∀ b, 0 ≤ toVec 9 l b)
    (h7 : ∑ b, toVec 9 l b = 7) (h9 : vecGet (toVec f3c.nProp l) 8 = 0)
    (hl : toVec 9 l ∘ f3cSplit9.jet.g = fun j => if j = i then 0 else 1) {d : ℂ} (hd : Irr d) :
    f3cJ (toVec f3c.nProp l) d = -(Gamma (d / 2 + 1) * (Gamma (2 * d - 7))⁻¹ *
      ((lowL k).map fun t => (t.2 : ℂ) * shiftJ f3cFacet (d + 2) t.1).sum) := by
  subst hk
  have h := f3cSplit9.jet.certVal_of_nonneg h0 d
  rw [h7, hl] at h
  have h1 := (h.trans (val_lowered f3cFacet i hd))
  rw [show (f3cFacet.Lp : ℂ) * d / 2 - ((8 : ℕ) - 1) = 2 * d - 7 by
    rw [show f3cFacet.Lp = 4 from rfl]; push_cast; ring] at h1
  rw [f3cJ_of_ninth h9.le, lowL, List.map_map]
  change f3cSplit9.jet.certVal (toVec 9 l) d = -(_ * _ * (List.map _ (jetRaise i _)).sum)
  rw [show (-1 : ℂ) ^ (7 : ℤ) = -1 by norm_num] at h1
  exact neg_eq_iff_eq_neg.1 ((neg_one_mul _).symm.trans h1)

/-- **The master `I₁`**: the combination `f3cLRI1` of the values of `f3c`, near `ε = 0` at
irrational dimensions. -/
theorem f3cJ_I1 {ε : ℂ} (hε : |ε.re| < 1 / 10) (hd : Irr (4 - 2 * ε)) :
    f3cLRI1 f3cJ (4 - 2 * ε) = -(Gamma (1 + ε) ^ 3 * setEMasterI1 ε) := by
  have h9 : f3cJ (toVec f3c.nProp [1, 1, 1, 1, 1, 1, 1, 1, -1]) (4 - 2 * ε) = _ :=
    (f3cJ_of_ninth (by decide) _).trans (congrArg₂ (· * ·)
      (show (-1 : ℂ) ^ (∑ b, toVec 9 [1, 1, 1, 1, 1, 1, 1, 1, -1] b) = -1 by
        rw [show ∑ b, toVec 9 [1, 1, 1, 1, 1, 1, 1, 1, -1] b = 7 by decide]; norm_num)
      (val_ninth hd))
  have hJ : ∀ t ∈ i1QList, shiftJ f3cFacet (4 - 2 * ε + 2) (permExp i1Perm t.1) =
      lpIntegral i1LP (onePlus 8 t.1) (6 - 2 * ε) := fun t ht => by
    have he : onePlus 8 t.1 ∘ i1Perm = fun j : Fin 8 =>
        ((1 + ((permExp i1Perm t.1).getD j 0 : ℤ) : ℤ) : ℂ) := by
      funext j
      simp only [onePlus, natShift, expFn, Function.comp_apply, getD_permExp]
      push_cast
      rfl
    have hc := i1_lpConvergent hε t ht
    rw [i1LP_eq_f3c, lpConvergent_perm i1Perm f3cFacet.g, he] at hc
    have hd2 := hd.add_two
    rw [show 4 - 2 * ε + 2 = 6 - 2 * ε by ring] at hd2 ⊢
    rw [shiftJ, f3cFacet.Jline_zero_eq_lpIntegral (fun j => by omega) hd2 hc, i1LP_eq_f3c,
      lpIntegral_perm i1Perm f3cFacet.g, he]
  have hQ := lowered_combination (shiftJ f3cFacet (4 - 2 * ε + 2))
  have hA := i1_lp_eq_i1PInt hε
  rw [List.map_congr_left (l := i1QList) (g := fun t => (t.2 : ℂ) *
    lpIntegral i1LP (onePlus 8 t.1) (6 - 2 * ε)) fun t ht => by rw [hJ t ht]] at hQ
  rw [i1QTerms, ZPoly.toML, List.map_map] at hA
  change (i1QList.map fun t => (t.2 : ℂ) * lpIntegral i1LP (onePlus 8 t.1) (6 - 2 * ε)).sum = _
    at hA
  rw [hA] at hQ
  have hr := abs_lt.1 hε
  have g1 : Gamma (3 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have g2 : Gamma (1 - 4 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have g3 : Gamma (1 + ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [f3cLRI1, f3cJ_lowered 0 (k := 0) rfl _ (by decide) (by decide) (by decide) (by decide) hd,
    f3cJ_lowered 3 (k := 3) rfl _ (by decide) (by decide) (by decide) (by decide) hd,
    f3cJ_lowered 4 (k := 4) rfl _ (by decide) (by decide) (by decide) (by decide) hd, h9,
    show (4 - 2 * ε) / 2 + 1 = 3 - ε by ring, show 2 * (4 - 2 * ε) - 7 = 1 - 4 * ε by ring]
  have hI : Gamma (1 + ε) ^ 3 * setEMasterI1 ε = Gamma (2 + 3 * ε) * i1PInt ε := by
    have hπ : (Real.pi : ℂ) ^ ε ≠ 0 :=
      cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero))
    simp only [setEMasterI1, lr96I1, QED.ThreeLoopD.lr96C, QED.DimReg.lr96LoopFactor_four_sub]
    field_simp
  rw [hI]
  have hK (A B C : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) : A * B⁻¹ * (C * B / A) = C := by field_simp
  linear_combination Gamma (3 - ε) * (Gamma (1 - 4 * ε))⁻¹ / 2 * hQ -
    i1PInt ε * hK _ _ (Gamma (2 + 3 * ε)) g1 g2

/-- **`I₁` in the physical masters**: the field `I1` of `SetEMasterValues` for `f3cJ`. -/
theorem f3cJ_I1_physical : ∀ᶠ ε in nhdsWithin (0 : ℂ) {0}ᶜ, Irr (4 - 2 * ε) →
    f3cLRI1 f3cJ (4 - 2 * ε) = -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I1 ε) := by
  filter_upwards [near_zero] with ε hε hd
  exact f3cJ_I1 (hε.trans (by norm_num)) hd

end QED.ThreeLoopE
