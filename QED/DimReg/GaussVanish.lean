/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussContract
import QED.DimReg.GaussChange
import QED.DimReg.DilAvg
import QED.DimReg.DilValOne
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Labels with the value zero

If one line alone carries a loop momentum, then the value is `0` if this line has the mass `0`, and
also if the power of this line is at most `0`.

* `hasVal_rpow_exp`: the value of `t ^ p exp (-m t)`;
* `eq_zero_of_slices`: if a function is a sum of such terms in one of its variables, and the
  values of the terms in this variable have the sum `0`, then the value is `0`;
* `IsVal.eq_zero`: **the zero labels**, with numerators.
-/

@[expose] public section

open Matrix Set MvPolynomial MeasureTheory QED.DimReg.F3cJet QED.DimReg.ThreeLoop QED.DimReg.Sector
open QED.DimReg.DilVal
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg

/-! ### One variable -/

/-- The value of `t ^ p exp (-m t)`. -/
noncomputable def expVal (m p : ℝ) : ℝ :=
  if m = 0 then 0 else (1 / m) ^ (p + 1) * Real.Gamma (p + 1)

theorem expVal_succ {m p : ℝ} (hm : 0 ≤ m) (hp : p + 1 ≠ 0) :
    (p + 1) * expVal m p = m * expVal m (p + 1) := by
  rcases hm.eq_or_lt with rfl | hm
  · simp [expVal]
  · rw [expVal, expVal, ite_eq_right hm.ne', ite_eq_right hm.ne', Real.Gamma_add_one hp,
      Real.rpow_add_one (one_div_pos.2 hm).ne' (p + 1)]
    field_simp

theorem integral_orth_one (f : ℝ → ℂ) (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun z : Fin 1 → ℝ => f (z 0)) (orth (Fin 1)) ∧
      ∫ z in orth (Fin 1), f (z 0) = ∫ t in Ioi 0, f t := by
  have hm := (volume_preserving_funUnique (Fin 1) ℝ).restrict_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (Ioi 0)
  have h1 : MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Ioi 0 = orth (Fin 1) := by
    ext z
    rw [mem_orth]
    exact ⟨fun h i => by rw [Subsingleton.elim i 0]; exact h, fun h => h 0⟩
  rw [h1] at hm
  exact ⟨(hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf,
    hm.integral_comp (MeasurableEquiv.measurableEmbedding _) f⟩

/-- **The value of `t ^ p exp (-m t)`**, where `p` is not an integer. -/
theorem hasVal_rpow_exp {m : ℝ} (hm : 0 ≤ m) {p : ℝ} (hp : ∀ z : ℤ, p ≠ z) :
    HasVal (fun z : Fin 1 → ℝ => ((z 0 ^ p * Real.exp (-(m * z 0)) : ℝ) : ℂ)) (expVal m p) := by
  rcases hm.eq_or_lt with rfl | hm
  · simpa [expVal] using hasVal_rpow (p := p) (by simpa using hp (-1))
  · have key : ∀ (j : ℕ) (p : ℝ), (∀ z : ℤ, p ≠ z) → -1 < p + j →
        HasVal (fun z : Fin 1 → ℝ => ((z 0 ^ p * Real.exp (-(m * z 0)) : ℝ) : ℂ))
          (expVal m p) := by
      intro j
      induction j with
      | zero =>
        intro p hp h0
        have h1 : 0 < p + 1 := by simp at h0; linarith
        have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi h1 hm
        rw [add_sub_cancel_right] at h2
        have h3 : IntegrableOn (fun t : ℝ => t ^ p * Real.exp (-(m * t))) (Ioi 0) :=
          .of_integral_ne_zero (by
            rw [h2]
            exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.2 hm) _)
              (Real.Gamma_pos_of_pos h1)).ne')
        have h4 := integral_orth_one _ h3.ofReal
        have h5 := HasVal.of_integrableOn h4.1
        rw [h4.2, integral_ofReal, h2] at h5
        rwa [expVal, ite_eq_right hm.ne']
      | succ j ih =>
        intro p hp h0
        have hp1 : p + 1 ≠ 0 := fun h => hp (-1) (by push_cast; linarith)
        have h1 := ih (p + 1) (fun z h => hp (z - 1) (by push_cast; linarith))
          (by push_cast at h0; linarith)
        have h2 := hasVal_of_hasDerivAt (g := fun z : Fin 1 → ℝ =>
          ((z 0 ^ p * Real.exp (-(m * z 0)) : ℝ) : ℂ)) (fun _ => 1) hp1 (g' := fun z =>
            (-m : ℂ) * ((z 0 ^ (p + 1) * Real.exp (-(m * z 0)) : ℝ) : ℂ))
          (continuousOn_const.mul ?_) (fun x hx u hu => ?_) (h1.const_mul (-m : ℂ))
        · have h3 : -(-m * (expVal m (p + 1) : ℂ)) / ((p + 1 : ℝ) : ℂ) = expVal m p := by
            have h4 := expVal_succ hm.le hp1
            have h5 : ((p + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp1
            rw [div_eq_iff h5, neg_mul, neg_neg, mul_comm (expVal m p : ℂ)]
            exact_mod_cast h4.symm
          rwa [h3] at h2
        · refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.mul ?_ ?_)
          · exact (continuous_apply 0).continuousOn.rpow_const
              fun x hx => Or.inl (mem_orth.1 hx 0).ne'
          · exact (by fun_prop : Continuous fun z : Fin 1 → ℝ =>
              Real.exp (-(m * z 0))).continuousOn
        · have hu0 : 0 < u := one_pos.trans_le hu.1
          have hx0 := mem_orth.1 hx 0
          have h3 (r : ℝ) (hr : 0 < r) (q c : ℝ) : ((r ^ (-q) : ℝ) : ℂ) *
              dil (fun _ => 1) r (fun z : Fin 1 → ℝ =>
                ((z 0 ^ c * Real.exp (-(m * z 0)) : ℝ) : ℂ)) x =
              ((r ^ (c + 1 - q) * x 0 ^ c * Real.exp (-(m * (r * x 0))) : ℝ) : ℂ) := by
            simp only [dil, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
              one_smul, zpow_one]
            rw [Real.mul_rpow hr.le hx0.le, Real.rpow_sub hr, Real.rpow_add_one hr.ne',
              Real.rpow_neg hr.le]
            push_cast
            ring
          have h4 : HasDerivAt (fun r : ℝ =>
              ((x 0 ^ p * Real.exp (-(m * (r * x 0))) : ℝ) : ℂ))
              ((x 0 ^ p * (Real.exp (-(m * (u * x 0))) * -(m * x 0)) : ℝ) : ℂ) u := by
            have h5 := ((((hasDerivAt_id' u).mul_const (x 0)).const_mul m).neg.exp).const_mul
              (x 0 ^ p)
            simpa using h5.ofReal_comp
          refine (h4.congr_of_eventuallyEq ?_).congr_deriv ?_
          · filter_upwards [lt_mem_nhds hu0] with r hr
            rw [h3 r hr, sub_self, Real.rpow_zero, one_mul]
          · have h6 : dil (fun _ => 1) u (fun z : Fin 1 → ℝ => (-m : ℂ) *
                ((z 0 ^ (p + 1) * Real.exp (-(m * z 0)) : ℝ) : ℂ)) x = -m *
                dil (fun _ => 1) u (fun z : Fin 1 → ℝ =>
                  ((z 0 ^ (p + 1) * Real.exp (-(m * z 0)) : ℝ) : ℂ)) x := by
              simp only [dil]; ring
            rw [h6, ← mul_left_comm (-m : ℂ), show -(p + 1) - 1 = -(p + 1 + 1) by ring, h3 u hu0,
              sub_self, Real.rpow_zero, Real.rpow_add_one hx0.ne']
            push_cast
            ring
    obtain ⟨j, hj⟩ := exists_nat_gt (-1 - p)
    exact key j p hp (by linarith)

/-! ### A sum of such terms in one variable -/

section Slices

variable {P : Type*} [Fintype P]

/-- **Partial integration** over one variable, for a sum of terms with values. -/
theorem eq_zero_of_slices {g : (P ⊕ Fin 1 → ℝ) → ℂ} {v : ℂ} (h : HasVal g v) {m δ : ℝ}
    (hm : 0 ≤ m) (hδ : ∀ z : ℤ, δ ≠ z) (l : List (ℤ × ((P → ℝ) → ℂ)))
    (hg : ∀ a ∈ orth P, ∀ y ∈ orth (Fin 1), g (Sum.elim a y) =
      (l.map fun e => e.2 a * ((y 0 ^ (e.1 + δ) * Real.exp (-(m * y 0)) : ℝ) : ℂ)).sum)
    (h0 : ∀ a ∈ orth P, (l.map fun e => e.2 a * (expVal m (e.1 + δ) : ℂ)).sum = 0) : v = 0 := by
  let ρ (z : ℤ) (y : Fin 1 → ℝ) : ℂ := ((y 0 ^ (z + δ) * Real.exp (-(m * y 0)) : ℝ) : ℂ)
  have hρ (z : ℤ) : HasVal (ρ z) (expVal m (z + δ)) :=
    hasVal_rpow_exp hm fun z' h => hδ (z' - z) (by push_cast; linarith)
  -- one list of operators for all terms
  obtain ⟨B, hB⟩ : ∃ B : List (Dil (Fin 1)), ∀ e ∈ l, IntegrableOn (app B (ρ e.1)) (orth (Fin 1)) ∧
      ∫ y in orth (Fin 1), app B (ρ e.1) y = fac B * expVal m (e.1 + δ) := by
    clear hg h0
    induction l with
    | nil => exact ⟨[], by simp⟩
    | cons e l ih =>
      obtain ⟨B, hB⟩ := ih
      obtain ⟨A, hA, hA'⟩ := hρ e.1
      refine ⟨B ++ A, fun e' he' => ?_⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact HasVal.append_left B hA hA'
      · have h1 := HasVal.append_left A (hB e' he').1 (hB e' he').2
        rwa [app_append, app_comm, ← app_append, fac_append, mul_comm (fac A),
          ← fac_append] at h1
  let r : Dil (Fin 1) → Dil (P ⊕ Fin 1) := fun p =>
    ⟨Sum.elim 0 p.μ, p.t, p.c, p.pos, p.ne_one⟩
  have hr (B : List (Dil (Fin 1))) (f : (P ⊕ Fin 1 → ℝ) → ℂ) (a : P → ℝ) (y : Fin 1 → ℝ) :
      app (B.map r) f (Sum.elim a y) = app B (fun y => f (Sum.elim a y)) y := by
    induction B generalizing y with
    | nil => rfl
    | cons p B ih =>
      have h1 : (fun i => p.t ^ (Sum.elim 0 p.μ : P ⊕ Fin 1 → ℤ) i * (Sum.elim a y) i) =
          Sum.elim a fun i => p.t ^ p.μ i * y i := by
        funext i
        rcases i with i | i <;> simp
      simp only [List.map_cons, app, dil, ih]
      simp only [r, h1, ih, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        Finset.sum_const_zero, zero_add]
  have hfac : fac (B.map r) = fac B := by simp [fac, r, Function.comp_def]
  have hsum (B : List (Dil (Fin 1))) (a : P → ℝ) (l : List (ℤ × ((P → ℝ) → ℂ))) :
      app B (fun y => (l.map fun e => e.2 a * ρ e.1 y).sum) =
        fun y => (l.map fun e => e.2 a * app B (ρ e.1) y).sum := by
    induction l with
    | nil =>
      have h1 := app_const_mul B 0 fun _ : Fin 1 → ℝ => (0 : ℂ)
      simpa using h1
    | cons e l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [app_add, app_const_mul, ih]
  have hv : HasVal (app (B.map r) g) (fac B * v) := by
    obtain ⟨A, hA, hA'⟩ := h
    have h1 := HasVal.append_left (B.map r) hA hA'
    rw [app_append, app_comm, fac_append, hfac] at h1
    exact ⟨A, h1.1, by rw [h1.2]; ring⟩
  have hslice (a : P → ℝ) (ha : a ∈ orth P) :
      IntegrableOn (fun y => app (B.map r) g (Sum.elim a y)) (orth (Fin 1)) ∧
        ∫ y in orth (Fin 1), app (B.map r) g (Sum.elim a y) = 0 := by
    have h1 (y) (hy : y ∈ orth (Fin 1)) : (l.map fun e => e.2 a * app B (ρ e.1) y).sum =
        app (B.map r) g (Sum.elim a y) := by
      rw [hr, app_congr B (hg a ha) y hy]
      exact (congrFun (hsum B a l) y).symm
    have h2 : ∀ l' : List (ℤ × ((P → ℝ) → ℂ)), (∀ e ∈ l', e ∈ l) →
        IntegrableOn (fun y => (l'.map fun e => e.2 a * app B (ρ e.1) y).sum) (orth (Fin 1)) ∧
        ∫ y in orth (Fin 1), (l'.map fun e => e.2 a * app B (ρ e.1) y).sum =
          fac B * (l'.map fun e => e.2 a * (expVal m (e.1 + δ) : ℂ)).sum := by
      intro l' hl'
      induction l' with
      | nil => simp
      | cons e l' ih =>
        have h3 := ih fun e he => hl' e (List.mem_cons_of_mem _ he)
        have h4 := hB e (hl' e List.mem_cons_self)
        have h5 : IntegrableOn (fun y => e.2 a * app B (ρ e.1) y) (orth (Fin 1)) :=
          Integrable.const_mul h4.1 _
        simp only [List.map_cons, List.sum_cons]
        refine ⟨h5.add h3.1, ?_⟩
        rw [integral_add h5 h3.1, integral_const_mul, h4.2, h3.2]
        ring
    have h3 := h2 l fun e he => he
    rw [h0 a ha, mul_zero] at h3
    exact ⟨h3.1.congr_fun h1 measurableSet_orth,
      (setIntegral_congr_fun measurableSet_orth h1).symm.trans h3.2⟩
  have h1 := (hv.proj fun a ha => (hslice a ha).1).unique
    ((HasVal.zero (ι := P)).congr fun a ha => (hslice a ha).2.symm)
  exact (mul_eq_zero.1 h1).resolve_left (fac_ne_zero B)

end Slices

/-! ### The line that carries a loop momentum alone -/

namespace GaussForm

variable {L K N : ℕ} {E : GaussForm L K} {d s : ℝ} {g : Fin (N + 1) ↪ Fin K} {i : Fin (N + 1)}

/-- The point with the coordinate `t` on the line `i` and the coordinates `a` on the others. -/
noncomputable def slicePt (g : Fin (N + 1) ↪ Fin K) (i : Fin (N + 1)) (a : Fin N → ℝ) (t : ℝ) :
    Fin K → ℝ := Function.update (mellinZeroExtend (i.succAboveEmb.trans g) a) (g i) t

theorem slicePt_eq (a : Fin N → ℝ) (t : ℝ) :
    slicePt g i a t = mellinZeroExtend g (i.insertNth t a) :=
  (mellinZeroExtend_insertNth g i t a).symm

theorem insertNth_pos {a : Fin N → ℝ} (ha : a ∈ orth (Fin N)) {t : ℝ} (ht : 0 < t) (j) :
    0 < (i.insertNth t a : Fin (N + 1) → ℝ) j := by
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
  · simpa using ht
  · simpa using mem_orth.1 ha j

/-- **The scaling in the variable of the line `i`.** -/
theorem Lines.scale (hl : E.Lines g s) {w : Fin (L + 1) → ℝ} (hw : w (Fin.last L) = 0)
    (hw0 : w ≠ 0) (hj : ∀ j ≠ i, (E.B (g j)).mulVec w = 0) {a : Fin N → ℝ}
    (ha : a ∈ orth (Fin N)) {t : ℝ} (ht : 0 < t) :
    (loopBlock (E.Q (slicePt g i a t))).det = t * (loopBlock (E.Q (slicePt g i a 1))).det ∧
      schur (E.Q (slicePt g i a t)) = schur (E.Q (slicePt g i a 1)) := by
  obtain ⟨u, hu, -⟩ := hl.line i
  let R : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := ∑ j, a j • E.B (g (i.succAbove j))
  have hQ (t : ℝ) : E.Q (slicePt g i a t) = t • E.B (g i) + R := by
    rw [slicePt_eq, Q_extend, Fin.sum_univ_succAbove _ i]
    simp [R]
  have hRw : R.mulVec w = 0 := by
    simp only [R, Matrix.sum_mulVec, Matrix.smul_mulVec]
    exact Finset.sum_eq_zero fun j _ => by rw [hj _ (Fin.succAbove_ne i j), smul_zero]
  have hU (t : ℝ) (ht : 0 < t) : 0 < (loopBlock (E.Q (slicePt g i a t))).det := by
    rw [slicePt_eq]
    exact hl.mem_dom (insertNth_pos ha ht)
  -- the line `i` carries the momentum `w`
  have huw : u ⬝ᵥ w ≠ 0 := by
    intro h0
    have h1 : (E.Q (slicePt g i a 1)).mulVec w = 0 := by
      rw [hQ, Matrix.add_mulVec, hRw, add_zero, one_smul, hu, vecMulVec_mulVec, h0]
      simp
    have h2 : (loopBlock (E.Q (slicePt g i a 1))).mulVec (fun j => w j.castSucc) = 0 := by
      funext k
      have h3 := congrFun h1 k.castSucc
      simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, hw, mul_zero, add_zero] at h3
      exact h3
    have h3 : (fun j : Fin L => w j.castSucc) = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero (hU 1 one_pos).ne' h2
    refine hw0 (funext fun j => ?_)
    induction j using Fin.lastCases with
    | last => exact hw
    | cast j => exact congrFun h3 j
  let r : ℝ := Real.sqrt t
  have hr : r ^ 2 = t := Real.sq_sqrt ht.le
  let P : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := vecMulVec w ((u ⬝ᵥ w)⁻¹ • u)
  let M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := 1 + (r - 1) • P
  have hBP : E.B (g i) * P = E.B (g i) := by
    simp only [P, hu]
    rw [mul_vecMulVec, vecMulVec_mulVec]
    refine Matrix.ext fun a b => ?_
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    field_simp
  have hRP : R * P = 0 := by
    simp only [P]
    rw [mul_vecMulVec, hRw, zero_vecMulVec]
  have hBs : (E.B (g i))ᵀ = E.B (g i) := hl.symm _
  have hRs : Rᵀ = R := by
    simp only [R, transpose_sum, transpose_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [(hl.symm _).eq]
  have hPB : Pᵀ * E.B (g i) = E.B (g i) := by
    have h1 := congrArg transpose hBP
    rwa [transpose_mul, hBs] at h1
  have hPR : Pᵀ * R = 0 := by
    have h1 := congrArg transpose hRP
    rwa [transpose_mul, hRs, transpose_zero] at h1
  have hcong : E.Q (slicePt g i a t) = Mᵀ * E.Q (slicePt g i a 1) * M := by
    rw [hQ, hQ, one_smul]
    simp only [M, transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hBP, hRP, hPB, hPR,
      smul_zero, add_zero]
    rw [← hr]
    module
  have hM (j : Fin L) : M (Fin.last L) j.castSucc = 0 := by
    simp [M, P, vecMulVec_apply, hw, (Fin.castSucc_lt_last j).ne']
  have hM1 : M (Fin.last L) (Fin.last L) = 1 := by simp [M, P, vecMulVec_apply, hw]
  have hMd : (loopBlock M).det = r := by
    have h1 : loopBlock M = 1 + replicateCol Unit ((r - 1) • fun j : Fin L => w j.castSucc) *
        replicateRow Unit fun j : Fin L => (u ⬝ᵥ w)⁻¹ * u j.castSucc := by
      refine Matrix.ext fun a c => ?_
      simp only [M, P, loopBlock, submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        vecMulVec_apply, Matrix.mul_apply, one_apply, Finset.univ_unique, Finset.sum_singleton,
        replicateRow_apply, replicateCol_apply, Pi.smul_apply, smul_eq_mul,
        (Fin.castSucc_injective L).eq_iff]
      ring
    rw [h1, det_add_replicateCol_mul_replicateRow (by simp)]
    have h2 : ∑ j : Fin L, u j.castSucc * w j.castSucc = u ⬝ᵥ w := by
      simp [dotProduct, Fin.sum_univ_castSucc, hw]
    rw [det_one, one_mul, det_unique, Matrix.add_apply, one_apply_eq, inv_one, Matrix.mul_one,
      Matrix.mul_apply]
    have h3 : ∑ j : Fin L, (u ⬝ᵥ w)⁻¹ * u j.castSucc * ((r - 1) * w j.castSucc) = r - 1 := by
      have h4 (j : Fin L) : (u ⬝ᵥ w)⁻¹ * u j.castSucc * ((r - 1) * w j.castSucc) =
          (u ⬝ᵥ w)⁻¹ * (r - 1) * (u j.castSucc * w j.castSucc) := by ring
      simp only [h4, ← Finset.mul_sum, h2]
      field_simp
    simp only [replicateRow_apply, replicateCol_apply, Pi.smul_apply, smul_eq_mul]
    rw [h3]
    ring
  have hMd0 : (loopBlock M).det ≠ 0 := by rw [hMd]; exact (Real.sqrt_pos.2 ht).ne'
  have hQs : (E.Q (slicePt g i a 1)).IsSymm := by
    rw [hQ, one_smul, IsSymm, transpose_add, hBs, hRs]
  refine ⟨?_, ?_⟩
  · rw [hcong, loopBlock_congr hM, det_mul, det_mul, det_transpose, hMd, ← hr]
    ring
  · rw [hcong, schur_congr hM (by rw [hM1, one_pow]) hMd0 hQs (hU 1 one_pos).ne']

/-- The slices of the sum of the terms are sums of terms in one variable. -/
theorem Lines.exists_slice (hl : E.Lines g s) {w : Fin (L + 1) → ℝ} (hw : w (Fin.last L) = 0)
    (hw0 : w ≠ 0) (hj : ∀ j ≠ i, (E.B (g j)).mulVec w = 0)
    (l : List (MvPolynomial (Fin K) ℝ × ℕ)) : ∃ T : List (ℤ × ((Fin N → ℝ) → ℂ)),
      ∀ a ∈ orth (Fin N), ∀ t : ℝ, 0 < t → (E.rep d s l (slicePt g i a t) : ℂ) =
        (T.map fun e => e.2 a *
          ((t ^ (e.1 + -(d / 2)) * Real.exp (-(E.m (g i) * t)) : ℝ) : ℂ)).sum := by
  let e₀ (a : Fin N → ℝ) : ℝ := Real.exp (-(∑ h, slicePt g i a 0 h * E.m h) -
    s * schur (E.Q (slicePt g i a 1)))
  have hexpo (a) (ha : a ∈ orth (Fin N)) (t : ℝ) (ht : 0 < t) :
      E.expo s (slicePt g i a t) = Real.exp (-(E.m (g i) * t)) * e₀ a := by
    have h1 := hl.scale hw hw0 hj ha ht
    have h2 : 0 < (loopBlock (E.Q (slicePt g i a t))).det := by
      rw [slicePt_eq]
      exact hl.mem_dom (insertNth_pos ha ht)
    have hQs : (E.Q (slicePt g i a t)).IsSymm := by
      simp only [Q, IsSymm, transpose_sum, transpose_smul]
      exact Finset.sum_congr rfl fun h _ => by rw [(hl.symm h).eq]
    have h3 : ∑ h, slicePt g i a t h * E.m h =
        t * E.m (g i) + ∑ h, slicePt g i a 0 h * E.m h := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (g i)),
        ← Finset.add_sum_erase _ (fun h => slicePt g i a 0 h * E.m h) (Finset.mem_univ (g i))]
      simp only [slicePt, Function.update_self, zero_mul, zero_add]
      refine congrArg _ (Finset.sum_congr rfl fun h hh => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hh),
        Function.update_of_ne (Finset.ne_of_mem_erase hh)]
    rw [expo, eval_polyU, eval_polyV, ← det_loopBlock_mul_schur hQs h2.ne',
      mul_div_cancel_left₀ _ h2.ne', h1.2, h3, ← Real.exp_add]
    congr 1
    ring
  -- one term
  have hterm (q : MvPolynomial (Fin K) ℝ) (A : ℕ) : ∃ T : List (ℤ × ((Fin N → ℝ) → ℂ)),
      ∀ a ∈ orth (Fin N), ∀ t : ℝ, 0 < t → ((eval (slicePt g i a t) q *
        eval (slicePt g i a t) E.polyU ^ (-(d / 2) - A) * E.expo s (slicePt g i a t) : ℝ) : ℂ) =
        (T.map fun e => e.2 a *
          ((t ^ (e.1 + -(d / 2)) * Real.exp (-(E.m (g i) * t)) : ℝ) : ℂ)).sum := by
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr =>
      obtain ⟨T, hT⟩ := hq
      obtain ⟨T', hT'⟩ := hr
      refine ⟨T ++ T', fun a ha t ht => ?_⟩
      rw [List.map_append, List.sum_append, ← hT a ha t ht, ← hT' a ha t ht, map_add]
      push_cast
      ring
    | monomial α c =>
      refine ⟨[((α (g i) : ℤ) - A, fun a => ((eval (slicePt g i a 1) (monomial α c) *
        eval (slicePt g i a 1) E.polyU ^ (-(d / 2) - A) * e₀ a : ℝ) : ℂ))], fun a ha t ht => ?_⟩
      have h1 : eval (slicePt g i a t) (monomial α c) =
          t ^ α (g i) * eval (slicePt g i a 1) (monomial α c) := by
        rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
          Finsupp.prod_fintype _ _ fun _ => pow_zero _,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ (g i)),
          ← Finset.mul_prod_erase _ (fun h => slicePt g i a 1 h ^ α h) (Finset.mem_univ (g i))]
        have h2 : ∏ h ∈ Finset.univ.erase (g i), slicePt g i a t h ^ α h =
            ∏ h ∈ Finset.univ.erase (g i), slicePt g i a 1 h ^ α h :=
          Finset.prod_congr rfl fun h hh => by
            simp only [slicePt, Function.update_of_ne (Finset.ne_of_mem_erase hh)]
        rw [h2]
        simp only [slicePt, Function.update_self, one_pow, one_mul]
        ring
      have h3 : 0 < (loopBlock (E.Q (slicePt g i a 1))).det := by
        rw [slicePt_eq]
        exact hl.mem_dom (insertNth_pos ha one_pos)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [h1, hexpo a ha t ht, eval_polyU, eval_polyU, (hl.scale hw hw0 hj ha ht).1,
        Real.mul_rpow ht.le h3.le, show (((α (g i) : ℤ) - A : ℤ) : ℝ) + -(d / 2) =
          (α (g i) : ℕ) + (-(d / 2) - A) by push_cast; ring, Real.rpow_add ht, Real.rpow_natCast]
      push_cast
      ring
  induction l with
  | nil => exact ⟨[], fun a _ t _ => by simp [rep]⟩
  | cons e l ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨T', hT'⟩ := hterm e.1 e.2
    refine ⟨T' ++ T, fun a ha t ht => ?_⟩
    rw [List.map_append, List.sum_append, ← hT a ha t ht, ← hT' a ha t ht]
    simp only [rep, List.map_cons, List.sum_cons]
    push_cast
    ring

/-- **The zero labels.** The line `i` alone carries the loop momentum `w`, and it has the mass `0`
or a power at most `0`. Then the value is `0`. -/
theorem IsVal.eq_zero (hd : Irr d) (hl : E.Lines g s) {w : Fin (L + 1) → ℝ}
    (hw : w (Fin.last L) = 0) (hw0 : w ≠ 0) (hj : ∀ j ≠ i, (E.B (g j)).mulVec w = 0)
    {n : Fin K → ℤ} (hn : Off g n) (hi : E.m (g i) = 0 ∨ n (g i) ≤ 0) {v : ℂ}
    (hv : E.IsVal g d s n v) : v = 0 := by
  have hδ (z : ℤ) : -(d / 2) ≠ z := fun h => hd (-2 * z) (by
    have h1 : d = -2 * z := by linarith
    rw [h1]
    push_cast
    rfl)
  let e : Fin (N + 1) ≃ Fin N ⊕ Fin 1 := ((finSuccEquiv' i).trans
    (Equiv.optionEquivSumPUnit _)).trans ((Equiv.refl _).sumCongr finOneEquiv.symm)
  have he (a : Fin N → ℝ) (z : Fin 1 → ℝ) : Sum.elim a z ∘ e = i.insertNth (z 0) a := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
    · simp [e, Subsingleton.elim (finOneEquiv.symm PUnit.unit) 0]
    · simp [e]
  -- the factor of the other lines
  let W (k : Fin K → ℕ) (a : Fin N → ℝ) : ℂ :=
    ∏ j, (a j : ℂ) ^ (n (g (i.succAbove j)) + k (g (i.succAbove j)) - 1) *
      (Complex.Gamma (n (g (i.succAbove j)) + k (g (i.succAbove j))))⁻¹
  have hdens (k : Fin K → ℕ) (a : Fin N → ℝ) (t : ℝ) : E.dens g d s n k (i.insertNth t a) =
      (t : ℂ) ^ (n (g i) + k (g i) - 1) * (Complex.Gamma (n (g i) + k (g i)))⁻¹ * W k a *
        insPow k (fun y => (E.gauss d s y : ℂ)) (slicePt g i a t) := by
    rw [dens, slicePt_eq, Fin.prod_univ_succAbove _ i]
    simp [W]
  have hdom (a) (ha : a ∈ orth (Fin N)) (t : ℝ) (ht : 0 < t) :
      0 < eval (slicePt g i a t) E.polyU := by
    rw [eval_polyU, slicePt_eq]
    exact hl.mem_dom (insertNth_pos ha ht)
  obtain ⟨k, hk⟩ := exists_lift hn
  rcases hi with hm | hi
  · -- a line with the mass `0`
    obtain ⟨l, h1, -⟩ := E.exists_rep d s hl.symm k
    obtain ⟨T, hT⟩ := hl.exists_slice (d := d) hw hw0 hj l
    set p : ℤ := n (g i) + k (g i) - 1
    refine eq_zero_of_slices ((hv k hk).comp_equiv e) le_rfl hδ (T.map fun e => (e.1 + p,
      fun a => (Complex.Gamma (n (g i) + k (g i)))⁻¹ * W k a * e.2 a)) (fun a ha y hy => ?_)
      fun a _ => ?_
    · have hy0 := mem_orth.1 hy 0
      simp only [he, hdens]
      rw [h1 _ (hdom a ha _ hy0), hT a ha _ hy0, List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp_apply, hm]
      rw [show ((e.1 + p : ℤ) : ℝ) + -(d / 2) = (e.1 + -(d / 2)) + p by push_cast; ring,
        Real.rpow_add hy0 (e.1 + -(d / 2)) p, Real.rpow_intCast,
        show n (g i) + (k (g i) : ℤ) - 1 = p from rfl]
      push_cast
      ring
    · refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      simp [expVal]
  · -- a line with a power at most `0`
    set m := E.m (g i)
    set k' : Fin K → ℕ := Function.update k (g i) (-n (g i)).toNat
    set k₁ := k' + Pi.single (g i) 1
    have hki : (n (g i) : ℤ) + (k₁ (g i) : ℤ) = 1 := by
      simp only [k₁, k', Pi.add_apply, Function.update_self, Pi.single_eq_same]
      push_cast
      omega
    have hkb (b : Fin K) (hb : b ≠ g i) : k₁ b = k b := by simp [k₁, k', hb]
    have hk₁ : Lift g n k₁ := by
      refine ⟨fun j => ?_, fun b hb => ?_⟩
      · by_cases hj : j = i
        · rw [hj, hki]
        · rw [hkb _ (g.injective.ne hj)]
          exact hk.one_le j
      · rw [hkb b fun h => hb ⟨i, h.symm⟩]
        exact hk.off b hb
    obtain ⟨l, h1, -⟩ := E.exists_rep d s hl.symm k'
    obtain ⟨T, hT⟩ := hl.exists_slice (d := d) hw hw0 hj l
    -- the derivative in the variable of the line
    have hins (a) (ha : a ∈ orth (Fin N)) (t : ℝ) (ht : 0 < t) :
        insPow k₁ (fun y => (E.gauss d s y : ℂ)) (slicePt g i a t) =
          -(T.map fun e => e.2 a * (((e.1 + -(d / 2)) * t ^ (e.1 + -(d / 2) - 1) *
            Real.exp (-(m * t)) - m * (t ^ (e.1 + -(d / 2)) * Real.exp (-(m * t))) : ℝ) :
              ℂ)).sum := by
      have h2 : slicePt g i a t ∈ E.dom := by
        have := hdom a ha t ht
        rwa [eval_polyU] at this
      have h3 (r : ℝ) : Function.update (slicePt g i a t) (g i) r = slicePt g i a r := by
        simp [slicePt]
      have h4 : slicePt g i a t (g i) = t := by simp [slicePt]
      rw [← (E.smooth_gauss d s).ins_insPow k' (g i) h2, F3cJet.ins, h4]
      simp only [h3]
      congr 1
      have h5 (T : List (ℤ × ((Fin N → ℝ) → ℂ))) : HasDerivAt (fun r : ℝ => (T.map fun e =>
          e.2 a * ((r ^ (e.1 + -(d / 2)) * Real.exp (-(m * r)) : ℝ) : ℂ)).sum)
          (T.map fun e => e.2 a * (((e.1 + -(d / 2)) * t ^ (e.1 + -(d / 2) - 1) *
            Real.exp (-(m * t)) - m * (t ^ (e.1 + -(d / 2)) * Real.exp (-(m * t))) : ℝ) :
              ℂ)).sum t := by
        induction T with
        | nil => simpa using hasDerivAt_const t (0 : ℂ)
        | cons e T ih =>
          simp only [List.map_cons, List.sum_cons]
          refine HasDerivAt.fun_add (HasDerivAt.const_mul _ (HasDerivAt.ofReal_comp ?_)) ih
          refine ((Real.hasDerivAt_rpow_const (p := e.1 + -(d / 2)) (Or.inl ht.ne')).mul
            ((hasDerivAt_id' t).const_mul m).neg.exp).congr_deriv ?_
          simp only [Pi.neg_apply]
          ring
      refine ((h5 T).congr_of_eventuallyEq ?_).deriv
      filter_upwards [lt_mem_nhds ht] with r hr
      rw [h1 _ (hdom a ha r hr), hT a ha r hr]
    have hflat (A B : ℤ × ((Fin N → ℝ) → ℂ) → ℤ × ((Fin N → ℝ) → ℂ))
        (F : ℤ × ((Fin N → ℝ) → ℂ) → ℂ) (T : List (ℤ × ((Fin N → ℝ) → ℂ))) :
        ((T.flatMap fun e => [A e, B e]).map F).sum = (T.map fun e => F (A e) + F (B e)).sum := by
      induction T with
      | nil => rfl
      | cons e T ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
          List.sum_cons, List.map_nil, List.sum_nil, add_zero]
    refine eq_zero_of_slices ((hv k₁ hk₁).comp_equiv e) (hl.mass i) hδ (T.flatMap fun e =>
      [(e.1 - 1, fun a => -W k₁ a * e.2 a * (e.1 + -(d / 2) : ℝ)),
        (e.1, fun a => W k₁ a * e.2 a * m)]) (fun a ha y hy => ?_) fun a _ => ?_
    · have hy0 := mem_orth.1 hy 0
      have h2 : (n (g i) : ℂ) + (k₁ (g i) : ℂ) = 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hki
      simp only [he, hdens]
      rw [hflat, hins a ha _ hy0, hki, h2, sub_self, zpow_zero, Complex.Gamma_one, inv_one,
        one_mul, one_mul, mul_neg, ← neg_mul, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      rw [show ((e.1 - 1 : ℤ) : ℝ) + -(d / 2) = e.1 + -(d / 2) - 1 by push_cast; ring]
      push_cast
      ring
    · rw [hflat]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      have h2 := expVal_succ (hl.mass i) (p := e.1 + -(d / 2) - 1)
        (by rw [sub_add_cancel]; exact fun h => hδ (-e.1) (by push_cast; linarith))
      rw [sub_add_cancel] at h2
      have h3 : ((e.1 - 1 : ℤ) : ℝ) + -(d / 2) = e.1 + -(d / 2) - 1 := by push_cast; ring
      simp only [h3]
      have h4 := congrArg (Complex.ofReal) h2
      rw [Complex.ofReal_mul, Complex.ofReal_mul] at h4
      linear_combination -W k₁ a * e.2 a * h4

end GaussForm

end QED.DimReg
