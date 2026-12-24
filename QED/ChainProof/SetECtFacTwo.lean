/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtFacValue
public import QED.ChainProof.SetECtProjTwoPv
import QED.ChainProof.SetECtProjSelfSum

/-!
# Two-loop factors of the counterterm density from the contour values of the graphs

* `linkPhot_eq_ctPhot`: the photon factor of the graphs is `m⁻²` times `ctPhot`.
* `twoA_of_linkPhot`, `twoB_of_linkPhot`: a contour value whose integrand is a multiple of the
  labels, with the photon factors of the graphs, gives the integrability and the value of the
  factor.
* `ctTwoInt_ctV0Two`, `ctTwoInt_ctV1Two`, `ctTwoInt_ctS₂`: three of the two-loop factors of
  `ctDens` are integrable against the regulator. The contour values are those of `seTwoG`,
  `seTwoF` and of the two-loop self-energy, for counterterms chosen as `0` or `1`.
-/

public section

open Complex MeasureTheory
open QED.WickModel (Params)
open QED.Algebra.IBPCert QED.Algebra.DiracTrace QED.ThreeLoopE
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetECert
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj
open QED.ChainProof.SetCLink (ctParamsLevel)

namespace QED.ChainProof.SetEThree

/-- **The photon factor of the graphs.** -/
theorem linkPhot_eq_ctPhot {Q : Params} (hm : Q.m ≠ 0) (k : Fin 4 → ℝ) :
    linkPhot Q k = ((Q.m : ℂ) ^ 2)⁻¹ * ctPhot (Q.mγ / Q.m) (Q.Λ / Q.m) (cx k) := by
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm
  have e : ((Minkowski.dot (Q.m • k) (Q.m • k) : ℝ) : ℂ) = (Q.m : ℂ) ^ 2 * dotV (cx k) (cx k) := by
    simp only [Minkowski.dot, dotV, cx, Pi.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∀ M : ℝ, (((Minkowski.dot (Q.m • k) (Q.m • k) + M ^ 2 : ℝ) : ℂ) -
      ((0 : ℝ) : ℂ) * I) = (Q.m : ℂ) ^ 2 *
        (dotV (cx k) (cx k) + ((M / Q.m : ℝ) : ℂ) ^ 2) := fun M => by
    rw [ofReal_add, e]
    push_cast
    field_simp
    ring
  rw [linkPhot, QED.TwoLoop.Insertion.photonScalar, e2, e2, mul_inv, mul_inv, ctPhot]
  ring

section Link

variable {Q : Params} {σ : ℝ} {T : LinComb} {R : (Fin 2 → Fin 4 → ℝ) → ℂ} {v z : ℂ}

private theorem shift_lt (hσ : Shift Q σ) : σ < Q.mγ / Q.m := (lt_div_iff₀' hσ.hm).2 hσ.lt_mγ

private theorem mγ_pos (hσ : Shift Q σ) : 0 < Q.mγ := (mul_pos hσ.hm hσ.pos).trans hσ.lt_mγ

private theorem scale {s : Fin 2} (hσ : Shift Q σ) (hz : z ≠ 0)
    (h : ContourValue (fun _ => σ) R v)
    (hR : ∀ k, (∀ i, seCtDen2 s (cx (k 0)) (cx (k 1)) i ≠ 0) → R k =
      z * (linkPhot Q (k 0) * linkPhot Q (k 1)) *
        LinComb.eval (seCtEvalKira (seCtDen2 s (cx (k 0)) (cx (k 1)))) 4 T) :
    ∃ R', ContourValue (L := 2) (fun _ => σ) R' (z⁻¹ * (Q.m : ℂ) ^ 4 * v) ∧
      ∀ k, (∀ i, seCtDen2 s (cx (k 0)) (cx (k 1)) i ≠ 0) → R' k =
        LinComb.eval (seCtEvalKira (seCtDen2 s (cx (k 0)) (cx (k 1)))) 4 T *
          (ctPhot (Q.mγ / Q.m) (Q.Λ / Q.m) (cx (k 0)) *
            ctPhot (Q.mγ / Q.m) (Q.Λ / Q.m) (cx (k 1))) := by
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hσ.hm.ne'
  refine ⟨_, (h.lin h (z⁻¹ * (Q.m : ℂ) ^ 4) 0).congr (fun k => rfl) (by ring), fun k hk => ?_⟩
  rw [hR k hk, linkPhot_eq_ctPhot hσ.hm.ne', linkPhot_eq_ctPhot hσ.hm.ne']
  field_simp
  ring

/-- **The `f2a` part from the contour value of a graph.** -/
theorem twoA_of_linkPhot (hσ : Shift Q σ) (hΛ : Q.mγ < Q.Λ) {m : ℤ} (hm : m ∈ [1, 2, 3])
    (hT : (ctPad2 T).all (ctOk {0, 1, 2, 3, 4, 5} [1, 1, 0, m, m, m]) = true) (hz : z ≠ 0)
    (h : ContourValue (fun _ => σ) R v)
    (hR : ∀ k, (∀ i, seCtDen2 0 (cx (k 0)) (cx (k 1)) i ≠ 0) → R k =
      z * (linkPhot Q (k 0) * linkPhot Q (k 1)) *
        LinComb.eval (seCtEvalKira (seCtDen2 0 (cx (k 0)) (cx (k 1)))) 4 T) :
    CtTwoInt (Q.mγ / Q.m) (Q.Λ / Q.m) (ctTwoA m T 4) ∧ (Q.m : ℂ) ^ 4 * v = -z * (Real.pi : ℂ) ^ 4 *
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), ((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 : ℂ) *
        ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2) * ctTwoA m T 4 p.1 p.2 := by
  obtain ⟨R', h1, h2⟩ := scale hσ hz h hR
  obtain ⟨h3, h4⟩ := contourValue_ctTwoA hσ.hm (mγ_pos hσ) hΛ hσ.pos hσ.lt_one (shift_lt hσ) hm hT
    h1 h2
  refine ⟨h3, ?_⟩
  rw [I_sq, mul_assoc, inv_mul_eq_iff_eq_mul₀ hz] at h4
  rw [h4]
  ring

/-- **The `f2b` part from the contour value of a graph.** -/
theorem twoB_of_linkPhot (hσ : Shift Q σ) (hΛ : Q.mγ < Q.Λ) {m : ℤ} (hm : m ∈ [1, 2, 3])
    (hT : (ctPad2 T).all (ctOk {0, 1, 2, 3, 4, 5} [1, 1, 0, m + 1, m]) = true) (hz : z ≠ 0)
    (h : ContourValue (fun _ => σ) R v)
    (hR : ∀ k, (∀ i, seCtDen2 1 (cx (k 0)) (cx (k 1)) i ≠ 0) → R k =
      z * (linkPhot Q (k 0) * linkPhot Q (k 1)) *
        LinComb.eval (seCtEvalKira (seCtDen2 1 (cx (k 0)) (cx (k 1)))) 4 T) :
    CtTwoInt (Q.mγ / Q.m) (Q.Λ / Q.m) (ctTwoB (m + 1) m T 4) ∧
      (Q.m : ℂ) ^ 4 * v = -z * (Real.pi : ℂ) ^ 4 *
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), ((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 : ℂ) *
          ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2) * ctTwoB (m + 1) m T 4 p.1 p.2 := by
  obtain ⟨R', h1, h2⟩ := scale hσ hz h hR
  obtain ⟨h3, h4⟩ := contourValue_ctTwoB hσ.hm (mγ_pos hσ) hΛ hσ.pos hσ.lt_one (shift_lt hσ) hm hT
    h1 h2
  refine ⟨h3, ?_⟩
  rw [I_sq, mul_assoc, inv_mul_eq_iff_eq_mul₀ hz] at h4
  rw [h4]
  ring

end Link

/-! ### Integrability -/

/-- The labels of the two-loop form factors, as lists for general dimension. -/
noncomputable def ctVTwo (s n : Fin 2) : LinComb :=
  ![![f2aV0pTarget ++ ctF2aV0pRem, f2aV1pTarget ++ ctF2aV1pRem],
    ![f2bV0pTarget ++ ctF2bV0pRem, f2bV1pTarget ++ ctF2bV1pRem]] s n

/-- At `d = 4` they are the targets of the skeletons. -/
theorem target2_eq_ctVTwo (s n : Fin 2) (k₁ k₂ : Fin 4 → ℂ) :
    seCtTarget2 s n k₁ k₂ = LinComb.eval (seCtEvalKira (seCtDen2 s k₁ k₂)) 4 (ctVTwo s n) := by
  generalize hJ : seCtEvalKira (seCtDen2 s k₁ k₂) = J
  fin_cases s <;> fin_cases n <;>
  · refine Eq.trans ?_ (linComb_eval_append _ _ _ _).symm
    simp only [seCtTarget2] at hJ ⊢
    rw [hJ]
    refine congrArg _ ?_
    simp only [ctF2aV0Rem, ctF2aV1Rem, ctF2bV0Rem, ctF2bV1Rem, ctF2aV0pRem, ctF2aV1pRem,
      ctF2bV0pRem, ctF2bV1pRem, LinComb.eval_cons, LinComb.eval_nil, Poly.eval_cons, Poly.eval_nil,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
    push_cast
    ring

/-- Parameters with unit charge. -/
private def prm (m mγ Λ : ℝ) : Params := ⟨1, 0, 0, 0, 0, m, mγ, Λ, 0, 1, 1, 0, 0⟩

private def flv (m : ℝ) : Lepton.Flavors Unit := ⟨fun _ => m, fun _ => 1, ()⟩

private def cts : Graded.Counterterms Unit := ⟨fun _ _ => 1, fun _ _ => 0, fun _ _ => 1, fun _ => 0⟩

private theorem scaleK_ne {m : ℝ} (hm : 0 < m) (c : ℂ) (hc : c ≠ 0) :
    -I * (((1 : ℝ) : ℂ)) ^ 5 * ((2 * Real.pi) ^ 8 * (m : ℂ) ^ 4)⁻¹ * c ≠ 0 := by
  have h1 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp [h1, h2, hc]

private theorem two_integrable {m mγ Λ : ℝ} (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ < Λ) (n : Fin 2) :
    CtTwoInt (mγ / m) (Λ / m) (ctTwoA (![2, 3] n) (ctVTwo 0 n) 4) ∧
      CtTwoInt (mγ / m) (Λ / m) (ctTwoB (![2, 3] n + 1) (![2, 3] n) (ctVTwo 1 n) 4) := by
  set Q := ctParamsLevel (prm m mγ Λ) (flv m) cts 0 with hQ
  have q1 : Q.δ₁ = 1 := by simp [hQ, ctParamsLevel, prm, cts]
  have q2 : Q.δ₂ = 0 := by simp [hQ, ctParamsLevel, prm, cts]
  have q3 : Q.δm = 1 := by simp [hQ, ctParamsLevel, prm, cts]
  obtain ⟨σ, hσ⟩ := SetECtProj.exists_shift (Q := Q) hm hmγ (hmγ.trans hΛ)
  have key : ∀ s, ∃ R v, ∃ z : ℂ, z ≠ 0 ∧ ContourValue (L := 2) (fun _ => σ) R v ∧
      ∀ k, (∀ i, seCtDen2 s (cx (k 0)) (cx (k 1)) i ≠ 0) → R k =
        z * (linkPhot Q (k 0) * linkPhot Q (k 1)) *
          LinComb.eval (seCtEvalKira (seCtDen2 s (cx (k 0)) (cx (k 1)))) 4 (ctVTwo s n) := by
    intro s
    revert n
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · obtain ⟨v, hv⟩ := pauliValue_twoG (prm m mγ Λ) (flv m) cts hmγ (hmγ.trans hΛ) hσ s
      refine ⟨_, v, _, scaleK_ne hm (5 / 48) (by norm_num), hv.contour, fun k hk => ?_⟩
      have h := seCtTwoG_sum s hk (Q.δ₁ : ℂ)
      rw [q1, target2_eq_ctVTwo] at h
      change linkTwoK Q (k 0) (k 1) * ∑ j, ∑ v, seCtTwoG s j v (Q.δ₁ : ℂ) (cx (k 0)) (cx (k 1)) = _
      rw [q1, linkTwoK]
      change -I * (((1 : ℝ) : ℂ)) ^ 5 * ((2 * Real.pi) ^ 8 * (m : ℂ) ^ 4)⁻¹ * _ * _ = _
      push_cast at h ⊢
      linear_combination -I * ((2 * Real.pi) ^ 8 * (m : ℂ) ^ 4)⁻¹ *
        (linkPhot Q (k 0) * linkPhot Q (k 1)) / 48 * h
    · obtain ⟨v, hv⟩ := pauliValue_twoF (prm m mγ Λ) (flv m) cts hmγ (hmγ.trans hΛ) hσ s
      refine ⟨_, v, _, scaleK_ne hm (1 / 48) (by norm_num), hv.contour, fun k hk => ?_⟩
      have h := seCtTwoF_sum s hk (Q.δ₂ : ℂ) (Q.δm : ℂ)
      rw [q2, q3, target2_eq_ctVTwo s 1] at h
      change linkTwoK Q (k 0) (k 1) *
        ∑ j, ∑ l, seCtTwoF s j l (Q.δ₂ : ℂ) (Q.δm : ℂ) (cx (k 0)) (cx (k 1)) = _
      rw [q2, q3, linkTwoK]
      change -I * (((1 : ℝ) : ℂ)) ^ 5 * ((2 * Real.pi) ^ 8 * (m : ℂ) ^ 4)⁻¹ * _ * _ = _
      push_cast at h ⊢
      linear_combination -I * ((2 * Real.pi) ^ 8 * (m : ℂ) ^ 4)⁻¹ *
        (linkPhot Q (k 0) * linkPhot Q (k 1)) / 48 * h
  obtain ⟨R, v, z, hz, h, hR⟩ := key 0
  obtain ⟨R', v', z', hz', h', hR'⟩ := key 1
  have hn : (![2, 3] n : ℤ) ∈ [(1 : ℤ), 2, 3] :=
    (show ∀ n : Fin 2, (![2, 3] n : ℤ) ∈ [(1 : ℤ), 2, 3] by decide) n
  refine ⟨(twoA_of_linkPhot hσ hΛ hn ?_ hz h hR).1, (twoB_of_linkPhot hσ hΛ hn ?_ hz' h' hR').1⟩
  · clear * -; revert n
    exact Fin.forall_fin_two.2 ⟨ctOk_twoA (2, f2aV0pTarget ++ ctF2aV0pRem)
      (.tail _ (.tail _ (.head _))),
      ctOk_twoA (3, f2aV1pTarget ++ ctF2aV1pRem)
        (.tail _ (.tail _ (.tail _ (.head _))))⟩
  · clear * -; revert n
    exact Fin.forall_fin_two.2 ⟨ctOk_twoB (2, f2bV0pTarget ++ ctF2bV0pRem)
      (.tail _ (.tail _ (.head _))),
      ctOk_twoB (3, f2bV1pTarget ++ ctF2bV1pRem)
        (.tail _ (.tail _ (.tail _ (.head _))))⟩

private theorem ctTwoInt_add {μ M : ℝ} {g h : ℝ → ℝ → ℂ} (hg : CtTwoInt μ M g)
    (hh : CtTwoInt μ M h) : CtTwoInt μ M fun x y => g x y + h x y :=
  (Integrable.add hg hh).congr (.of_forall fun p => by simp only [Pi.add_apply]; ring)

/-- **The two-loop form factor is integrable against the regulator.** -/
theorem ctTwoInt_ctV0Two {m mγ Λ : ℝ} (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ < Λ) :
    CtTwoInt (mγ / m) (Λ / m) (ctV0Two 4) :=
  ctTwoInt_add (two_integrable hm hmγ hΛ 0).1 (two_integrable hm hmγ hΛ 0).2

/-- **The two-loop form factor with a mass insertion is integrable against the regulator.** -/
theorem ctTwoInt_ctV1Two {m mγ Λ : ℝ} (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ < Λ) :
    CtTwoInt (mγ / m) (Λ / m) (ctV1Two 4) :=
  ctTwoInt_add (two_integrable hm hmγ hΛ 1).1 (two_integrable hm hmγ hΛ 1).2

/-- **The two-loop self-energy constant is integrable against the regulator.** -/
theorem ctTwoInt_ctS₂ {m mγ Λ : ℝ} (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ < Λ) :
    CtTwoInt (mγ / m) (Λ / m) (ctS₂ 4) := by
  set Q := prm m mγ Λ with hQ
  obtain ⟨σ, hσ⟩ := SetECtProj.exists_shift (Q := Q) hm hmγ (hmγ.trans hΛ)
  have hz : -I * (((1 : ℝ) : ℂ)) ^ 4 * ((2 * Real.pi) ^ 8 * (m : ℂ) ^ 3)⁻¹ * -2 ≠ 0 := by
    have h1 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp [h1, h2]
  have key : ∀ s, ∃ R v, ContourValue (L := 2) (fun _ => σ) R v ∧
      ∀ k, (∀ i, seCtDen2 s (cx (k 0)) (cx (k 1)) i ≠ 0) → R k =
        -I * (((1 : ℝ) : ℂ)) ^ 4 * ((2 * Real.pi) ^ 8 * (m : ℂ) ^ 3)⁻¹ * -2 *
          (linkPhot Q (k 0) * linkPhot Q (k 1)) *
            LinComb.eval (seCtEvalKira (seCtDen2 s (cx (k 0)) (cx (k 1)))) 4
              (seCtS0Target s ++ seCtS0Rem s) := by
    intro s
    obtain ⟨A, hA⟩ := exists_tendsto_self hσ s
    refine ⟨_, _, contourValue_self hσ s hA, fun k hk => ?_⟩
    simp only [linComb_eval_append]
    rw [seCtSelf_eq s hk, linkSelfK]
    change -I * (((1 : ℝ) : ℂ)) ^ 4 * ((2 * Real.pi) ^ 8 * (m : ℂ) ^ 3)⁻¹ * _ * _ = _
    ring
  obtain ⟨R, v, h, hR⟩ := key 0
  obtain ⟨R', v', h', hR'⟩ := key 1
  have h3 := ctTwoInt_add
    (twoA_of_linkPhot (m := 1) hσ hΛ (by simp)
      (ctOk_twoA (1, f2aS0Target ++ ctF2aS0Rem) (.head _)) hz h hR).1
    (twoB_of_linkPhot (m := 1) hσ hΛ (by simp)
      (ctOk_twoB (1, f2bS0Target ++ F2bBare.s0Completion) (.head _)) hz h' hR').1
  exact (Integrable.div_const h3 2).congr (.of_forall fun p => mul_div_assoc _ _ _)

end QED.ChainProof.SetEThree

end
