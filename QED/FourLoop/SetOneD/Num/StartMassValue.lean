/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtDensVal
import all QED.ThreeLoopE.SetECtDensVal
import Mathlib.Tactic.FieldSimp

/-!
# The mass constants of one and two loops below four dimensions

The densities `ctS₁`, `ctS₁'` and `ctS₂` of the mass constants have the values given by the
reduced integrals at every irrational `d > 10 / 3`, in particular below `d = 4`. The theorems of
`QED.ThreeLoopE.SetECtDensVal` cover more labels, but only `d > 4`. The restriction there comes
from the labels with the largest sum of powers, and these do not occur in the mass constants.

* `hasVal_padRho_of_pos`: the value of a density of lifted labels, if their degrees are positive.
* `hasVal_ctOne_below`, `hasVal_ctTwoA_below`, `hasVal_ctTwoB_below`: the values of the factors.
* `hasVal_massTwoDens`: **the value of the density of the two-loop mass constant**.
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE
open QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetECert QED.ThreeLoopE.SetEF3c QED.ThreeLoopE.CtVal
open QED.ChainProof.SetEThree QED.ChainProof.SetECrossDom
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.QuenchedLoop.Num

/-- **The value of a density of lifted labels** of a lower family in any
dimension `d > 0` in which the degrees `T.s` of the labels are positive. -/
theorem hasVal_padRho_of_pos {p q K : ℕ} {F : FacetFamily (p + q)} {S : F.Split} (T : S.Jet K)
    {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {j : Fin K → Fin 9} {pad : (Fin K → ℝ) → Fin 9 → ℝ}
    (hp : ∀ β i, pad β (j i) = β i)
    (hu : ∀ β i t, pad (Function.update β i t) = Function.update (pad β) (j i) t)
    (hj : (List.finRange 9).filter (fun b => decide (∃ i, j i = b)) = (List.finRange K).map j)
    (hU : ∀ β, gU L (pad β) = ZPoly.eval T.U β) (hF : ∀ β, gF L e (pad β) = ZPoly.eval T.Φ β)
    {c : ℕ} (hc : 0 < c) (hfix : fixOk (p + q) p c S.U S.Φ = true)
    {ν : Fin (p + q) → ℕ} (hν : ∀ i, 1 ≤ ν i) {νK νL : List ℤ}
    (hνK : ∀ b : Fin K, T.pow (fun i => ν i) b = νK.getD b 0) {pl : List ℤ → List ℤ}
    {labels : LinComb} (hl : padOk j F.Lp νK νL pl labels = true) {d : ℝ}
    {f : (Fin (p + q) → ℝ) → ℂ}
    (hf : ∀ α, (∀ i, 0 < α i) → f α = (∏ i, (α i : ℂ) ^ (ν i - 1)) *
      gGauss L e d (pad (mellinZeroExtend T.g α)) *
        MvPolynomial.aeval (gPt L e d (pad (mellinZeroExtend T.g α)))
          (ctNum L e νL (labels.map fun t => (pl t.1, t.2)))) (hd : Irr d) (h0 : 0 < d)
    (hs : ∀ t ∈ labels, 0 < T.s (toVec K t.1) d) :
    HasVal (fun a : Fin p → ℝ => ∫ y in orth (Fin q), f (Fin.append a y))
      ((∏ i, Complex.Gamma (ν i)) * (labels.map fun t => Poly.eval (d : ℂ) t.2 *
        T.jet.certVal (toVec K t.1) d).sum) := by
  have hG : T.gauss d = fun β => gGauss L e d (pad β) := funext fun β => by
    rw [FacetFamily.Split.Jet.gauss, gGauss, hU, hF]
  have hlab {t : List ℤ × Poly} (ht : t ∈ labels) :
      T.Lift (toVec K t.1) (fun i => ν i) ∧ 0 < T.s (toVec K t.1) d ∧
        T.jet.certVal (toVec K t.1) d =
          (sgT (pl t.1) : ℂ) * T.jet.jetVal (toVec K t.1) d ∧ ∀ x,
        insPow (T.ord (toVec K t.1) fun i => ν i) (T.gauss d) x =
          gInsPow (gPow νL (pl t.1)) (gGauss L e d) (pad x) := by
    obtain ⟨h1, h2, h3, h5, h6⟩ := of_decide_eq_true (List.all_eq_true.1 hl t ht)
    refine ⟨⟨fun i => by exact_mod_cast hν i, fun b => (h1 b).trans (hνK b).ge⟩, hs t ht, ?_, ?_⟩
    · rw [JetFamily.certVal, sgT_eq, ← h3]
      rfl
    · intro x
      rw [hG]
      refine insPow_padK hp hu hj (fun i => ?_) h6 _ x
      rw [h5, FacetFamily.Split.Jet.ord, hνK]
      rfl
  have hsum : ∀ α : Fin (p + q) → ℝ, (∀ i, 0 < α i) → f α = (labels.map fun t =>
      (∏ i, Complex.Gamma (ν i)) * (Poly.eval (d : ℂ) t.2 * (sgT (pl t.1) : ℂ)) *
        T.dens (toVec K t.1) (fun i => ν i) d α).sum := fun α h => by
    have h1' : 0 < gU L (pad (mellinZeroExtend T.g α)) := by
      rw [hU]; exact (T.face_mem_dom (mem_orth.2 h)).1
    have h1 : gGauss L e d (pad (mellinZeroExtend T.g α)) ≠ 0 := gGauss_ne_zero d h1'
    have h2 : ∏ i, Complex.Gamma (ν i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
      Complex.Gamma_ne_zero_of_re_pos (by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one (hν i))
    have h3 (i : Fin (p + q)) : (α i : ℂ) ^ ((ν i : ℤ) - 1) = (α i : ℂ) ^ (ν i - 1) := by
      rw [← zpow_natCast, Nat.cast_sub (hν i), Nat.cast_one]
    rw [hf α h, ctNum, ← gLift_eq _ h1' sgT (gPow νL), List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply, FacetFamily.Split.Jet.dens, (hlab ht).2.2.2,
      Finset.prod_mul_distrib, Finset.prod_inv_distrib, h3, Int.cast_natCast]
    field_simp
  obtain ⟨hU', c', hc', hΦ'⟩ := S.fixed_of_fixOk hc hfix
  have h1 := HasVal.list_sum labels fun t ht =>
    (FacetFamily.Split.Jet.hasVal_dens (hlab ht).1 hd h0 (hlab ht).2.1).const_mul
      ((∏ i, Complex.Gamma (ν i)) * (Poly.eval (d : ℂ) t.2 * (sgT (pl t.1) : ℂ)))
  have h2 (M : LinComb) (hM : ∀ t ∈ M, t ∈ labels) {a : Fin p → ℝ} (ha : a ∈ orth (Fin p)) :
      IntegrableOn (fun y : Fin q → ℝ => (M.map fun t => (∏ i, Complex.Gamma (ν i)) *
        (Poly.eval (d : ℂ) t.2 * (sgT (pl t.1) : ℂ)) * T.dens (toVec K t.1) (fun i => ν i) d
          (Sum.elim a y ∘ finSumFinEquiv.symm)).sum) (orth (Fin q)) := by
    induction M with
    | nil => exact integrableOn_zero
    | cons t M ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((FacetFamily.Split.Jet.integrableOn_fixed_dens finSumFinEquiv.symm
        (hlab (hM t List.mem_cons_self)).1 h0 ha (hU' a ha) ⟨c', hc', hΦ' a ha⟩).const_mul
          _).add (ih fun u hu => hM u (List.mem_cons_of_mem _ hu))
  have h3 := (h1.comp_equiv finSumFinEquiv.symm).proj fun a ha => h2 labels (fun _ h => h) ha
  have happ (a : Fin p → ℝ) (y : Fin q → ℝ) :
      Fin.append a y = Sum.elim a y ∘ finSumFinEquiv.symm := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have h5 : (∏ i, Complex.Gamma (ν i)) * (labels.map fun t => Poly.eval (d : ℂ) t.2 *
      T.jet.certVal (toVec K t.1) d).sum = (labels.map fun t => (∏ i, Complex.Gamma (ν i)) *
        (Poly.eval (d : ℂ) t.2 * (sgT (pl t.1) : ℂ)) * T.jet.jetVal (toVec K t.1) d).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [(hlab ht).2.2.1]
    ring
  rw [h5]
  refine h3.congr fun a ha => setIntegral_congr_fun measurableSet_orth fun y hy => ?_
  simp only [happ, hsum _ (mem_orth.1 (FacetFamily.Split.elim_mem finSumFinEquiv.symm ha hy))]

variable {d : ℝ}

/-- **The value of a one-loop factor** for `d > 10 / 3`, for labels with powers of
sum at most `3`. -/
theorem hasVal_ctOne_below (hd : Irr d) (h : 10 / 3 < d) {m : ℕ} {T : LinComb}
    (hlow : ∀ t ∈ T, ∑ b, toVec 2 t.1 b ≤ 3)
    (hl : padOk ![0, 3] 2 [1, (m + 1 : ℕ)] [1, 0, 0, (m + 1 : ℕ)] pl1 T = true) :
    HasVal (fun a : Fin 1 → ℝ => ctOne (m + 1 : ℕ) T d (a 0))
      (setETargetValue f1a T f1aVal d) := by
  have h2 := (hasVal_padRho_of_pos (p := 1) (q := 1) f1aJet pad1_at pad1_update j1 gU1 gF1 (c := 4)
    (by decide) (by decide +kernel) (ν := ![1, m + 1]) (by simp [Fin.forall_fin_two])
    (νK := [1, (m + 1 : ℕ)]) (fun b => ?_) hl
    (f := fun α => ctInt ctLine1 ctExt1 [1, 0, 0, (m + 1 : ℕ)] (ctPad1 T) d
      (Fin.append ![α 0, 1, 1] ![α 1])) (fun α _ => ?_) hd (by linarith)
        fun t ht => ?_).const_mul (ctFac [(m + 1 : ℕ)])
  · convert h2.congr fun a _ => ?_ using 1
    · rw [← mul_assoc]
      have h1 : ctFac [((m + 1 : ℕ) : ℤ)] *
          ∏ i, Complex.Gamma ((![1, m + 1] : Fin 2 → ℕ) i) = 1 := by
        have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero m)
        simp [ctFac, Complex.Gamma_nat_eq_factorial, this]
      rw [h1, one_mul]
      rfl
    · rw [ctOne, eInt]
      congr 2
  · refine (f1aJet.pow_face _ b).trans ?_
    fin_cases b <;> rfl
  · have h1 : extT (Fin.append ![α 0, 1, 1] ![α 1]) = pad1 (mellinZeroExtend f1aJet.g α) := by
      rw [show f1aJet.g = Function.Embedding.refl _ from rfl, extend_refl]
      funext b
      fin_cases b <;> rfl
    rw [ctInt, h1]
    congr 2
    simp [Fin.prod_univ_succ, Fin.append, Fin.addCases]
  · rw [FacetFamily.Split.Jet.s]
    have h3 : ((∑ b, toVec 2 t.1 b : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hlow t ht
    push_cast at h3
    refine sub_pos.2 (h3.trans_lt ?_)
    rw [show f1Facet.Lp = 2 from rfl]
    push_cast
    linarith

/-- **The value of the part of `f2a`** of a two-loop factor for `d > 10 / 3`,
for labels with powers of sum at most `5`. -/
theorem hasVal_ctTwoA_below (hd : Irr d) (h : 10 / 3 < d) {m : ℕ} {T : LinComb}
    (hlow : ∀ t ∈ T, ∑ b, toVec 5 t.1 b ≤ 5)
    (hl : padOk ![0, 1, 3, 4, 5] 3 [1, 1, (m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)]
      [1, 1, 0, (m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)] pl2 T = true) :
    HasVal (fun a : Fin 2 → ℝ => ctTwoA (m + 1 : ℕ) T d (a 0) (a 1))
      (setETargetValue f2a T f2aVal d) := by
  have h2 := (hasVal_padRho_of_pos (p := 2) (q := 3) f2aJet pad2_at pad2_update j2 gU2a gF2a
    (c := 4)
    (by decide) (by decide +kernel) (ν := ![1, 1, m + 1, m + 1, m + 1])
    (by simp [Fin.forall_fin_succ]) (νK := [1, 1, (m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)])
    (fun b => ?_) hl
    (f := fun α => ctInt ctLine2a ctExt2a [1, 1, 0, (m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)]
      (ctPad2 T) d (Fin.append ![α 0, α 1, 1] ![α 2, α 3, α 4])) (fun α _ => ?_) hd (by linarith)
        fun t ht => ?_).const_mul (ctFac [(m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)])
  · convert h2.congr fun a _ => ?_ using 1
    · rw [← mul_assoc]
      have h1 : ctFac [((m + 1 : ℕ) : ℤ), (m + 1 : ℕ), (m + 1 : ℕ)] *
          ∏ i, Complex.Gamma ((![1, 1, m + 1, m + 1, m + 1] : Fin 5 → ℕ) i) = 1 := by
        have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero m)
        simp [ctFac, Complex.Gamma_nat_eq_factorial, Fin.prod_univ_succ]
        field_simp
      rw [h1, one_mul]
      rfl
    · rw [ctTwoA, eInt]
      congr 2
  · refine (f2aJet.pow_face _ b).trans ?_
    fin_cases b <;> rfl
  · have h1 : extT (Fin.append ![α 0, α 1, 1] ![α 2, α 3, α 4]) =
        pad2 (mellinZeroExtend f2aJet.g α) := by
      rw [show f2aJet.g = Function.Embedding.refl _ from rfl, extend_refl]
      funext b
      fin_cases b <;> rfl
    rw [ctInt, h1]
    congr 2
    simp [Fin.prod_univ_succ, Fin.append, Fin.addCases]
  · rw [FacetFamily.Split.Jet.s]
    have h3 : ((∑ b, toVec 5 t.1 b : ℤ) : ℝ) ≤ 5 := by exact_mod_cast hlow t ht
    push_cast at h3
    refine sub_pos.2 (h3.trans_lt ?_)
    rw [show f2aFacet.Lp = 3 from rfl]
    push_cast
    linarith

/-- **The value of the part of `f2b`** of a two-loop factor for `d > 10 / 3`,
for labels with powers of sum at most `5`. -/
theorem hasVal_ctTwoB_below (hd : Irr d) (h : 10 / 3 < d) {m m' : ℕ} {T : LinComb}
    (hlow : ∀ t ∈ T, ∑ b, toVec 5 t.1 b ≤ 5)
    (hl : padOk ![0, 1, 3, 4, 5] 3 [1, 1, (m + 1 : ℕ), (m' + 1 : ℕ), 0]
      [1, 1, 0, (m + 1 : ℕ), (m' + 1 : ℕ)] pl2 T = true) :
    HasVal (fun a : Fin 2 → ℝ => ctTwoB (m + 1 : ℕ) (m' + 1 : ℕ) T d (a 0) (a 1))
      (setETargetValue f2b T f2bVal d) := by
  have h2 := (hasVal_padRho_of_pos (p := 2) (q := 2) f2bJet pad2_at pad2_update j2 gU2b gF2b
    (c := 4)
    (by decide) (by decide +kernel) (ν := ![1, 1, m + 1, m' + 1])
    (by simp [Fin.forall_fin_succ]) (νK := [1, 1, (m + 1 : ℕ), (m' + 1 : ℕ), 0])
    (fun b => ?_) hl
    (f := fun α => ctInt ctLine2b ctExt2b [1, 1, 0, (m + 1 : ℕ), (m' + 1 : ℕ)]
      (ctPad2 T) d (Fin.append ![α 0, α 1, 1] ![α 2, α 3])) (fun α _ => ?_) hd (by linarith)
        fun t ht => ?_).const_mul (ctFac [(m + 1 : ℕ), (m' + 1 : ℕ)])
  · convert h2.congr fun a _ => ?_ using 1
    · rw [← mul_assoc]
      have h1 : ctFac [((m + 1 : ℕ) : ℤ), (m' + 1 : ℕ)] *
          ∏ i, Complex.Gamma ((![1, 1, m + 1, m' + 1] : Fin 4 → ℕ) i) = 1 := by
        have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero m)
        have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero m')
        simp [ctFac, Complex.Gamma_nat_eq_factorial, Fin.prod_univ_succ]
        field_simp
      rw [h1, one_mul]
      rfl
    · rw [ctTwoB, eInt]
      congr 2
  · rw [FacetFamily.Split.Jet.pow, extend_f2b]
    fin_cases b <;> rfl
  · have h1 : extT (Fin.append ![α 0, α 1, 1] ![α 2, α 3]) =
        pad2 (mellinZeroExtend f2bJet.g α) := by
      rw [show mellinZeroExtend f2bJet.g α = _ from extend_f2b α]
      funext b
      fin_cases b <;> rfl
    rw [ctInt, h1]
    congr 2
    simp [Fin.prod_univ_succ, Fin.append, Fin.addCases]
  · rw [FacetFamily.Split.Jet.s]
    have h3 : ((∑ b, toVec 5 t.1 b : ℤ) : ℝ) ≤ 5 := by exact_mod_cast hlow t ht
    push_cast at h3
    refine sub_pos.2 (h3.trans_lt ?_)
    rw [show ctF2bFacet.Lp = 3 from rfl]
    push_cast
    linarith

/-! ### The mass constants -/

/-- The mass constant of one loop in the dimension `d`, from the reduced integrals. -/
@[expose] noncomputable def massOneValue (d : ℂ) : ℂ :=
  setETargetValue f1a f1aS0Target f1aVal d / 2

/-- The mass constant of one loop with one mass insertion, from the reduced integrals. -/
@[expose] noncomputable def massOneValue' (d : ℂ) : ℂ :=
  setETargetValue f1a f1aS1Target f1aVal d / 2

/-- The mass constant of two loops without subtraction, from the reduced integrals. -/
@[expose] noncomputable def massTwoBare (d : ℂ) : ℂ :=
  (setETargetValue f2a f2aS0Target f2aVal d + setETargetValue f2b f2bS0Target f2bVal d) / 2

/-- **The mass constant of two loops** in the dimension `d`, in the normalization of
`massTwo`. -/
@[expose] noncomputable def massTwoValue (d : ℂ) : ℂ :=
  (-massTwoBare d + massOneValue d * massOneValue' d) / 16

/-- The density of the two-loop mass constant in the dimension `d`. At `d = 4` its real part is
`massTwo`. -/
@[expose] noncomputable def massTwoDens (d : ℂ) (x y : ℝ) : ℂ :=
  (-ctS₂ d x y + ctS₁ d x * ctS₁' d y) / 16

theorem hasVal_ctS₁ (hd : Irr d) (h : 10 / 3 < d) :
    HasVal (fun a : Fin 1 → ℝ => ctS₁ d (a 0)) (massOneValue d) := by
  have s := (hasVal_ctOne_below hd h (m := 0) (T := f1aS0Target ++ ctF1aS0Rem)
    (by decide +kernel) (by decide +kernel)).const_mul 2⁻¹
  rw [target_append (f1aVal_zeroSectors hd) _ (by decide +kernel)] at s
  rw [massOneValue, div_eq_inv_mul]
  exact s.congr fun a _ => by rw [ctS₁, div_eq_inv_mul]; rfl

theorem hasVal_ctS₁' (hd : Irr d) (h : 10 / 3 < d) :
    HasVal (fun a : Fin 1 → ℝ => ctS₁' d (a 0)) (massOneValue' d) := by
  have s := (hasVal_ctOne_below hd h (m := 1) (T := f1aS1Target)
    (by decide +kernel) (by decide +kernel)).const_mul 2⁻¹
  rw [massOneValue', div_eq_inv_mul]
  exact s.congr fun a _ => by rw [ctS₁', div_eq_inv_mul]; rfl

theorem hasVal_ctS₂ (hd : Irr d) (h : 10 / 3 < d) :
    HasVal (fun a : Fin 2 → ℝ => ctS₂ d (a 0) (a 1)) (massTwoBare d) := by
  have s := ((hasVal_ctTwoA_below hd h (m := 0) (T := f2aS0Target ++ ctF2aS0Rem)
    (by decide +kernel) (by decide +kernel)).add (hasVal_ctTwoB_below hd h (m := 1) (m' := 0)
      (T := f2bS0Target ++ F2bBare.s0Completion) (by decide +kernel)
        (by decide +kernel))).const_mul 2⁻¹
  rw [target_append (f2aVal_zeroSectors hd) _ (by decide +kernel),
    target_append (CtVal.f2bVal_zeroSectors hd) _ (by decide +kernel)] at s
  rw [massTwoBare, div_eq_inv_mul]
  exact s.congr fun a _ => by rw [ctS₂, div_eq_inv_mul]; rfl

/-- **The value of the density of the two-loop mass constant**, for irrational `d > 10 / 3`. The
integral itself does not converge in any dimension near four. -/
theorem hasVal_massTwoDens (hd : Irr d) (h : 10 / 3 < d) :
    HasVal (fun a : Fin 2 → ℝ => massTwoDens d (a 0) (a 1)) (massTwoValue d) := by
  have p := (hasVal_ctS₁ hd h).mul_split (finSumFinEquiv (m := 1) (n := 1)) (hasVal_ctS₁' hd h)
  have s := (((hasVal_ctS₂ hd h).const_mul (-1)).add p).const_mul 16⁻¹
  rw [massTwoValue, div_eq_inv_mul, ← neg_one_mul (massTwoBare _)]
  refine s.congr fun a _ => ?_
  rw [massTwoDens, div_eq_inv_mul, ← neg_one_mul (ctS₂ _ _ _)]
  rfl

end QED.FourLoop.QuenchedLoop.Num

end
