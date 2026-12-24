/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDIdentRaise
public import QED.DimReg.ThreeLoopFace8Val
import QED.DimReg.LPLiftSetDFace
import QED.DimReg.LPLiftSchwingerJet
import QED.DimReg.ThreeLoopPoly
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The merged Schwinger kernel and the certified face integrals

The sparse `U` and `F` of `sdModelSchwingerKernel` are the homogeneous pieces of the certified
Lee–Pomeransky polynomial. Each monomial of the completed numerator therefore gives, at large
real part of the line parameter, the regulated face integral `Iline8` of its label.
-/

public section

open Complex MvPolynomial Filter MeasureTheory Set
open QED.Algebra.IBPCert QED.DimReg.Symanzik
open scoped Topology
open QED.DimReg QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.DimReg.LPLift QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe)
open QED.ThreeLoopD.SetDCert (lbl)
open QED.ChainProof.SetDModel (sdModelNegativePartial sdModelSchwingerKernel sdModelSchwingerDiff)

namespace QED.ChainProof.SetDIdent

private noncomputable def sparse (z : Fin 9 → ℝ) (l : LinComb) : ℂ :=
  LinComb.eval (fun e : List ℤ => ∏ i : Fin 9, (z i : ℂ) ^ (e.getD i.val 0).toNat) (0 : ℂ) l

private theorem sparse_eq_toNPoly (z : Fin 9 → ℝ) {l : LinComb} (h : isNat l = true) :
    sparse z l = ((toNPoly l).eval z : ℝ) := by
  induction l with
  | nil => simp [sparse, toNPoly, NPoly.eval]
  | cons t l ih =>
    obtain ⟨e, c⟩ := t
    simp only [isNat, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨_, hc⟩, hl⟩ := h
    have ih' := ih hl
    simp only [sparse] at ih' ⊢
    rw [LinComb.eval_cons, ih']
    match c, hc with
    | [k], hk =>
      have hk' : 0 < k := of_decide_eq_true hk
      have hkn : ((k.toNat : ℕ) : ℂ) = (k : ℂ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hk'.le]
      have hm : ((mono (e.map Int.toNat) z : ℝ) : ℂ) =
          ∏ i : Fin 9, (z i : ℂ) ^ (e.getD i.val 0).toNat := by
        rw [mono, ofReal_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [ofReal_pow]
        congr 1
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases e[i.val]? <;> simp
      simp only [toNPoly, NPoly.eval, List.map_cons, List.sum_cons, ofReal_add, ofReal_mul,
        ofReal_natCast, List.headD_cons, hkn, hm]
      simp [Poly.eval]

private theorem eval_smul_of_degree {l : NPoly} {k : ℕ}
    (h : ∀ t ∈ l, (∑ i : Fin 9, t.1.getD i 0) = k) (c : ℝ) (z : Fin 9 → ℝ) :
    l.eval (c • z) = c ^ k * l.eval z := by
  induction l with
  | nil => simp [NPoly.eval]
  | cons t l ih =>
    have ih' := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    have hm : mono t.1 (c • z) = c ^ k * mono t.1 z := by
      simp only [mono, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, h t List.mem_cons_self]
    simp only [NPoly.eval, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih', hm]
    ring

private theorem degree_U : ∀ t ∈ toNPoly (symU3 lbl), (∑ i : Fin 9, t.1.getD i 0) = 3 := by
  decide +kernel

private theorem degree_F : ∀ t ∈ toNPoly (symFE3 lbl), (∑ i : Fin 9, t.1.getD i 0) = 4 := by
  decide +kernel

private theorem sparse_add (z : Fin 9 → ℝ) :
    (toNPoly (symU3 lbl)).eval z + (toNPoly (symFE3 lbl)).eval z =
      eval z setDProjectiveFamily.U + eval z setDProjectiveFamily.F := by
  rw [← map_add, ← FeynmanFamily.lpPoly, setDProjectiveFamily_lpPoly]
  have h : sparse z (LinComb.add (symU3 lbl) (symFE3 lbl)) =
      sparse z (symU3 lbl) + sparse z (symFE3 lbl) := LinComb.eval_add _ _ _ _
  rw [sparse_eq_toNPoly z isNat_lpPoly, sparse_eq_toNPoly z isNat_symU3_lbl,
    sparse_eq_toNPoly z isNat_symFE3_lbl] at h
  exact_mod_cast h.symm

private theorem eval_smul_of_homogeneous {P : MvPolynomial (Fin 9) ℝ} {k : ℕ}
    (h : P.IsHomogeneous k) (c : ℝ) (z : Fin 9 → ℝ) : eval (c • z) P = c ^ k * eval z P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hd : ∑ i, α i = k := by
    rw [← h (mem_support_iff.mp hα), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hd]
  ring

private theorem sparse_U_F (z : Fin 9 → ℝ) :
    (toNPoly (symU3 lbl)).eval z = eval z setDProjectiveFamily.U ∧
      (toNPoly (symFE3 lbl)).eval z = eval z setDProjectiveFamily.F := by
  have h1 := sparse_add z
  have h2 := sparse_add ((2 : ℝ) • z)
  have hP := setDProjectiveFamily_homogeneous
  rw [FeynmanFamily.IsHomogeneous, setDProjectiveFamily_loops] at hP
  rw [eval_smul_of_degree degree_U, eval_smul_of_degree degree_F,
    eval_smul_of_homogeneous hP.1, eval_smul_of_homogeneous hP.2] at h2
  norm_num at h2
  constructor <;> linarith

/-- The merged kernel is the Schwinger kernel of the certified projective family. -/
theorem schwingerKernel_eq (d : ℂ) (z : Fin 9 → ℝ) :
    sdModelSchwingerKernel d z = (eval z setDProjectiveFamily.U : ℂ) ^ (-(d / 2)) *
      exp (-((eval z setDProjectiveFamily.F / eval z setDProjectiveFamily.U : ℝ) : ℂ)) := by
  change sparse z (symU3 lbl) ^ (-(d / 2)) *
    exp (-sparse z (symFE3 lbl) / sparse z (symU3 lbl)) = _
  rw [sparse_eq_toNPoly z isNat_symU3_lbl, sparse_eq_toNPoly z isNat_symFE3_lbl,
    (sparse_U_F z).1, (sparse_U_F z).2, ofReal_div, neg_div]

/-- The merged kernel is a jet family. -/
theorem isSetDJet_schwingerKernel : IsSetDJet sdModelSchwingerKernel :=
  ⟨1, 0, fun d z _ => by rw [schwingerKernel_eq, jetTerm]; simp⟩

private theorem iterate_eq_schwingerJet (d : ℂ) (k : ℕ) :
    ∀ z : Fin 9 → ℝ, 0 < eval z setDProjectiveFamily.U →
      (sdModelNegativePartial (Fin.last 8))^[k] (sdModelSchwingerKernel d) z =
        schwingerJet setDProjectiveFamily d (Fin.last 8) k z := by
  induction k with
  | zero =>
    intro z _
    rw [Function.iterate_zero, id_eq, schwingerJet_zero, schwingerKernel_eq]
  | succ k ih =>
    intro z hz
    have hc : Continuous fun t : ℝ =>
        eval (Function.update z (Fin.last 8) t) setDProjectiveFamily.U :=
      (MvPolynomial.continuous_eval _).comp (continuous_const.update _ continuous_id)
    have hpos : ∀ᶠ t in 𝓝 (z (Fin.last 8)),
        0 < eval (Function.update z (Fin.last 8) t) setDProjectiveFamily.U :=
      hc.continuousAt.eventually (lt_mem_nhds (by simpa only [Function.update_eq_self] using hz))
    rw [Function.iterate_succ_apply', sdModelNegativePartial,
      ((hasDerivAt_schwingerJet setDProjectiveFamily d (Fin.last 8) k hz).congr_of_eventuallyEq
        (hpos.mono fun t ht => ih _ ht)).deriv, neg_neg]

private theorem schwingerDiff_eq_faceDiff (a : Fin 9 → ℕ) (f : (Fin 9 → ℝ) → ℂ) :
    sdModelSchwingerDiff a f = faceDiff a (List.finRange 8)
      ((sdModelNegativePartial (Fin.last 8))^[a (Fin.last 8)] f) := by
  rw [sdModelSchwingerDiff, List.finRange_succ_last, List.foldr_append, List.foldr_map]
  rfl

/-- Every mixed derivative of the merged kernel is a jet family. -/
theorem isSetDJet_schwingerDiff (a : Fin 9 → ℕ) :
    IsSetDJet fun d => sdModelSchwingerDiff a (sdModelSchwingerKernel d) := by
  simp only [schwingerDiff_eq_faceDiff]
  exact (isSetDJet_schwingerKernel.iterate _ _).faceDiff a _

/-- The regulated face integral at a label below the parent is the parent-weighted integral of
the mixed derivative of the merged kernel. -/
theorem eventually_Iline8_eq_faceIntegral (n ν : Fin 9 → ℤ) (hn : ∀ i, n i ≤ ν i)
    (h8 : ν 8 = 0) (d₀ : ℂ) :
    ∀ᶠ l in atRe, Iline8 n d₀ l = faceIntegral
      (fun d => sdModelSchwingerDiff (fun i => (ν i - n i).toNat) (sdModelSchwingerKernel d))
      (fun i => ν i.castSucc) d₀ l := by
  let a : Fin 9 → ℕ := fun i => (ν i - n i).toNat
  have ha8 : a (Fin.last 8) = ord8 n := by
    change (ν 8 - n 8).toNat = (-n 8).toNat
    rw [h8, zero_sub]
  filter_upwards [eventually_Iline8_eq_schwinger_face n d₀,
    eventually_faceIntegral_raise (isSetDJet_schwingerKernel.iterate (Fin.last 8) (ord8 n)) a
      (lbl8 n []) d₀] with l h1 h2
  have hlbl : (fun j : Fin 8 => lbl8 n [] j + ((a j.castSucc : ℕ) : ℤ)) =
      fun i => ν i.castSucc := by
    funext j
    have := hn j.castSucc
    simp only [lbl8, List.getD_nil, a]
    push_cast
    omega
  rw [hlbl] at h2
  simp only [schwingerDiff_eq_faceDiff]
  change _ = faceIntegral (fun d => faceDiff a (List.finRange 8)
    ((sdModelNegativePartial (Fin.last 8))^[a (Fin.last 8)] (sdModelSchwingerKernel d))) _ _ _
  rw [ha8, ← h2, h1, faceIntegral, Finset.prod_inv_distrib]
  congr 1
  refine setIntegral_congr_fun (measurableSet_posOrthant 8) fun x hx => ?_
  simp only [weightedSchwingerJet, Fin.snoc_castSucc]
  rw [iterate_eq_schwingerJet _ _ _ (setDProjectiveFamily_U_pos_snoc hx le_rfl)]

end QED.ChainProof.SetDIdent
