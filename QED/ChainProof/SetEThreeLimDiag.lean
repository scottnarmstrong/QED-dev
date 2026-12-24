/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeLim
import QED.ChainProof.SetDWardParamGrowth
import QED.ChainProof.SetDWardParamPositiveProducts
import QED.ChainProof.SetDWardParamTransfer

/-!
# The limit `ε → 0` of a three-loop diagram at spacelike pairs

`linkIntegrand_seDiag`: for all fifty diagrams and `ε ≠ 0`, the integrand of `seDiag f j` is the
constant `limK` times `limPoly` over the twelve denominators. `tendsto_seDiag`: the graded value of
`seDiag f j` has the limit `limK` times `pvL` at every pair of momenta, on or off the mass shell,
where `V` has a positive lower bound, given an allocation of the exponents.
`tendsto_seDiag_f3h` proves the allocation for f3h (`f = 7`), `j = 0`, and
`tendsto_seDiag_f3h_onShell` also the lower bound, at every on-shell pair with `q² ≥ 0`.
-/

@[expose] public section

open Complex Matrix MeasureTheory MvPolynomial Filter Topology
open QED.WickModel (Params regulatedAmplitude₂)
open QED.TwoLoop.Enumeration QED.Dirac
open QED.ChainProof.SetALinkV QED.ChainProof.SetDWard QED.ThreeLoopE.SetETrace
open QED.Integration.LoopParam QED.ThreeLoopD.SetDTrace QED.ChainProof.SetECtLine
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.TwoLoop.JointIntegralInvariance QED.ChainProof.SetECtNumLink QED.ChainProof.SetEEnum
open QED.TwoLoop.Bridge (electronNumerator propDenom propDenom_ne_zero)
open QED.TwoLoop.Insertion (photonScalar)
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)

namespace QED.ChainProof.SetEThree

/-- **The limit `ε → 0`** for a numerator with a bound by lines, from power counting and the gap. -/
theorem limit_of_grows {n m : ℕ} (a : Fin (n + 1) → Fin 3 → ℤ)
    (b : Fin m → Fin 3 → ℤ) (cls : Fin (n + 1) → Fin m)
    (hr : ∀ i, a i = b (cls i) ∨ a i = -b (cls i)) {p : Fin (n + 1) → Fin 4 → ℝ}
    {M : Fin (n + 1) → ℝ} {P : MvPolynomial (Fin 3 × Fin 4) ℂ} {d : Fin (n + 1) → ℕ}
    (hP : Grows (fun i s => (a i s : ℝ)) p d P) (hd : ∀ i, d i ≤ 2)
    (hdeg : ∑ i, d i + 4 * 3 < 2 * (n + 1))
    (hCrit : BasisCrit b (fun x => mergeE cls (fun i => 2 - d i) x * 3) 13)
    (hspan : ∀ y : Fin 3 → ℝ, (∀ i, ∑ s, (a i s : ℝ) * y s = 0) → y = 0) {c : ℝ} (hc : 0 < c)
    (hV : ∀ x ∈ simplexSet n, symanzikU (fun i s => (a i s : ℝ)) (simplexPoint x) ≠ 0 →
      c ≤ symanzikV (fun i s => (a i s : ℝ)) p M (simplexPoint x)) :
    (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3 fun ℓ => loopParamEval P ℓ *
      ∏ i, (lineDenom (fun i s => (a i s : ℝ)) p M ε i ℓ)⁻¹) ∧
    Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3 fun ℓ => loopParamEval P ℓ *
      ∏ i, (lineDenom (fun i s => (a i s : ℝ)) p M ε i ℓ)⁻¹) (𝓝[>] 0)
      (𝓝 (pvL (fun i s => (a i s : ℝ)) p M P)) := by
  refine sd_paramWord_limit_and_integrable _ p M P (by have := hP.1; omega) hspan hc hV
    (integrable_majorant_of_grows a b cls hr hP hd hCrit hspan hc) fun v => ?_
  have hI : Integrable (majF (E := ℝ) a fun i => 2 * 1 - d i) := by
    rw [funext (majF_merge a _ b cls hr)]
    refine sd_integrable_majF_of_triple_allocation b _ 13 hCrit (fun T hT => ?_) (by norm_num)
    rw [det_matrixAct_real]
    exact_mod_cast hT
  obtain ⟨-, K, hK, hB⟩ := hP
  obtain ⟨C, hC, hG⟩ := sd_exists_energy_line_growth a p v
  refine ⟨fun t => K * ∏ i, (C * nu (linF (a i) t)) ^ d i, by unfold nu linF; fun_prop,
    fun t => hB _ _ (fun i => one_le_mul_of_one_le_of_one_le hC (one_le_nu _)) (hG t), ?_⟩
  have h := sd_integrable_positive_lines a d (fun _ => 1)
    (fun i t => 1 + (linF (a i) t + p i 0) ^ 2) (fun i => by unfold linF; fun_prop)
    (fun i t => by positivity) (fun i => 2 * (1 + |p i 0|) ^ 2)
    (fun i t => sd_radial_square_le_shifted _ _) hd hI
  refine (h.const_mul (K * ∏ i, C ^ d i)).congr (.of_forall fun t => ?_)
  simp only [pow_one, linF, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, mul_assoc]

/-! ### The integrand of the diagram -/

/-- The constant of a three-loop diagram: three photon lines with their Pauli–Villars
numerators, seven vertices and six electron propagators. -/
noncomputable def limK (Q : Params) : ℂ :=
  (((2 * Real.pi) ^ (4 * 3) : ℝ) : ℂ)⁻¹ * ((1 / I) * ((Q.Λ ^ 2 - Q.mγ ^ 2 : ℝ) : ℂ)) ^ 3 *
    ((I * Q.e) ^ 7 * (1 / I) ^ 6)

/-- The Pauli–Villars difference as one fraction. -/
theorem limPhot_eq {ε : ℝ} (hε : ε ≠ 0) (mγ Λ : ℝ) (k : Fin 4 → ℝ) : photonScalar mγ Λ ε k =
    ((Λ ^ 2 - mγ ^ 2 : ℝ) : ℂ) * ((propDenom mγ ε k)⁻¹ * (propDenom Λ ε k)⁻¹) := by
  change (propDenom mγ ε k)⁻¹ - (propDenom Λ ε k)⁻¹ = _
  rw [inv_sub_inv (propDenom_ne_zero hε _) (propDenom_ne_zero hε _), div_eq_mul_inv, mul_inv]
  congr 1
  simp only [propDenom]
  push_cast
  ring

/-- The momentum of the electron slot `i` in the diagram. -/
theorem rowMom_line (f : Fin 10) (j : Fin 5) (p' p : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (i : Fin 6) : rowMom (rowThree f j) (extThree f j) p p' ℓ (.inl ((openThree f j).line i)) =
      lineMomentum (limA f j) (limP j p' p) (i.castLE (by decide)) ℓ := by
  have hi := i.isLt
  funext μ
  simp only [rowMom, ext_openThree, row_openThree, lineMomentum, limA, limP, limRow, limCls,
    Fin.val_castLE, hi, show i.val < 9 by omega, dite_true, ite_true, Pi.add_apply,
    Finset.sum_apply, zsmul_eq_mul]
  by_cases h : j.val < i.val
  · simp [h, not_le.2 h]
  · simp [h, not_lt.1 h]

/-- The momentum of the photon `c` in the diagram. -/
theorem rowMom_phot (f : Fin 10) (j : Fin 5) (p' p : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (c : Fin 3) : rowMom (rowThree f j) (extThree f j) p p' ℓ (.inr ((openThree f j).phot c)) =
      ℓ c := by
  simp [rowMom, row_openThree', extThree]

/-- The photon lines of the twelve denominators. -/
theorem lineMomentum_phot (f : Fin 10) (j : Fin 5) (p' p : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (c : Fin 3) (i : Fin 12) (hi : i.val = 6 + c.val ∨ i.val = 9 + c.val) :
    lineMomentum (limA f j) (limP j p' p) i ℓ = ℓ c := by
  have h6 : ¬ i.val < 6 := by omega
  have hj : ¬ i.val ≤ j.val := by omega
  have hc : (limCls i).val = 6 + c.val := by unfold limCls; split_ifs <;> dsimp only <;> omega
  funext μ
  simp [lineMomentum, limA, limP, limRow, h6, hj, hc, Fin.val_inj]

/-- **The integrand of `seDiag f j`** is `limK` times `limPoly` over the twelve denominators. -/
theorem linkIntegrand_seDiag (Q : Params) (hε : Q.ε ≠ 0) (f : Fin 10) (j : Fin 5)
    (ℓ : Fin 3 → Fin 4 → ℝ) (p' p : Fin 4 → ℝ) (μ s t : Fin 4) :
    linkIntegrand Q (seDiag f j) (rowThree f j) (extThree f j) ℓ p' p μ s t =
      limK Q * (loopParamEval (limPoly f j Q.m p' p μ s t) ℓ *
        ∏ i, (lineDenom (limA f j) (limP j p' p) (limM Q.m Q.mγ Q.Λ) Q.ε i ℓ)⁻¹) := by
  let D : Fin 12 → ℂ := fun i => lineDenom (limA f j) (limP j p' p) (limM Q.m Q.mγ Q.Λ) Q.ε i ℓ
  have hlab : ∀ (r : Fin 3 → Fin 4) (i : Fin 7),
      gamma ((openThree f j).lab μ r i) = seCtVertex (seTracePhotonOrder f) j r μ i := by
    intro r i
    have hx : i = (openThree f j).x0.1 ↔ i.val = j.val + 1 := by
      change i = seExt j ↔ _
      simp [seExt, Fin.ext_iff]
    unfold OpenData.lab seCtVertex
    by_cases h : i.val = j.val + 1
    · rw [ite_eq_left (hx.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt hx.1 h), ite_eq_right h]; rfl
  have hph : ∀ c : Fin 3, photonScalar Q.mγ Q.Λ Q.ε (ℓ c) = ((Q.Λ ^ 2 - Q.mγ ^ 2 : ℝ) : ℂ) *
      ((D ⟨6 + c, by omega⟩)⁻¹ * (D ⟨9 + c, by omega⟩)⁻¹) := fun c => by
    have h1 : D ⟨6 + c, by omega⟩ = propDenom Q.mγ Q.ε (ℓ c) := by
      rw [← lineMomentum_phot f j p' p ℓ c ⟨6 + c, by omega⟩ (.inl rfl)]
      simp only [D, lineDenom, limM, propDenom, show ¬ 6 + c.val < 6 by omega,
        show 6 + c.val < 9 by omega, ite_true, ite_false]
    have h2 : D ⟨9 + c, by omega⟩ = propDenom Q.Λ Q.ε (ℓ c) := by
      rw [← lineMomentum_phot f j p' p ℓ c ⟨9 + c, by omega⟩ (.inr rfl)]
      simp only [D, lineDenom, limM, propDenom, show ¬ 9 + c.val < 6 by omega,
        show ¬ 9 + c.val < 9 by omega, ite_false]
    rw [h1, h2, limPhot_eq hε]
  have hel : ∀ i : Fin 6, (1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε
      (lineMomentum (limA f j) (limP j p' p) (i.castLE (by decide)) ℓ) =
      ((1 / I) * (D (i.castLE (by decide)))⁻¹) • electronNumerator Q.m
        (lineMomentum (limA f j) (limP j p' p) (i.castLE (by decide)) ℓ) := fun i => by
    rw [mul_smul]
    simp only [D, lineDenom, limM, Fin.val_castLE, i.isLt, ite_true]
    rfl
  have hline : ∀ (G : Fin 7 → SeSpinMatrix) (N : Fin 6 → SeSpinMatrix)
      (x : Fin 6 → ℂ), lineProd 6 (fun i => (I * (Q.e : ℂ)) • G i) (fun i => x i • N i) =
        ((I * (Q.e : ℂ)) ^ 7 * ∏ i, x i) • line13 G N := fun G N x => by
    change line13 (fun i => (I * (Q.e : ℂ)) • G i) (fun i => x i • N i) = _
    rw [line13_smul]
    simp only [line13, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring
  have hD : ∏ i, (D i)⁻¹ = (∏ i : Fin 6, (D (i.castLE (by decide)))⁻¹) *
      ∏ c : Fin 3, ((D ⟨6 + c, by omega⟩)⁻¹ * (D ⟨9 + c, by omega⟩)⁻¹) := by
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    exact (Fin.prod_univ_add (a := 9) (b := 3) _).trans
      (congrArg (· * _) (Fin.prod_univ_add (a := 6) (b := 3) _))
  rw [limPoly_eval]
  change _ * regulatedAmplitude₂ _ _ _ _ _ _ _ _ = _ * (_ * ∏ i, (D i)⁻¹)
  rw [(openThree f j).regulatedAmplitude_eq]
  change _ * ((∏ c : Fin 3, (1 / I) * photonScalar Q.mγ Q.Λ Q.ε
      (rowMom (rowThree f j) (extThree f j) p p' ℓ (.inr ((openThree f j).phot c)))) *
    ∑ r : Fin 3 → Fin 4, _ * lineProd 6 (fun i : Fin 7 => (I * (Q.e : ℂ)) •
      gamma ((openThree f j).lab μ r i)) (fun i : Fin 6 => (1 / I) •
        QED.OneLoop.electronPropagator Q.m Q.ε (rowMom (rowThree f j) (extThree f j) p p' ℓ
          (.inl ((openThree f j).line i)))) s t) = _
  simp only [rowMom_line, rowMom_phot, hel, hlab, hline, Matrix.smul_apply, smul_eq_mul, hph, hD,
    limK, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

/-! ### The limits of the diagrams -/

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F) (n : ℕ) {p' p : Fin 4 → ℝ}

/-- **The limit `ε → 0` of `seDiag f j`** at every pair `p', p`, on or off the mass shell, where
`V` has a positive lower bound, from an allocation of the exponents. -/
theorem tendsto_seDiag (f : Fin 10) (j : Fin 5) {k : ℕ} (b : Fin k → Fin 3 → ℤ)
    (cls : Fin 12 → Fin k) (hr : ∀ i, limRow f j (limCls i) = b (cls i) ∨
      limRow f j (limCls i) = -b (cls i))
    (hCrit : BasisCrit b (fun x => mergeE cls (fun i => 2 - limDeg i) x * 3) 13)
    {c : ℝ} (hc : 0 < c) (hV : ∀ x ∈ simplexSet 11, symanzikU (limA f j) (simplexPoint x) ≠ 0 →
      c ≤ symanzikV (limA f j) (limP j p' p) (limM (Φ.mass Φ.openLine) P.mγ P.Λ) (simplexPoint x))
    (μ s t : Fin 4) :
    Tendsto (fun ε => SetCPauli.clsVal { P with ε := ε } Φ D (seDiag f j) (fun _ => n) p' p μ s t)
      (𝓝[>] 0) (𝓝 (limK (SetCLink.ctParamsLevel P Φ D n) * pvL (limA f j) (limP j p' p)
        (limM (Φ.mass Φ.openLine) P.mγ P.Λ) (limPoly f j (Φ.mass Φ.openLine) p' p μ s t))) := by
  have hspan : ∀ y : Fin 3 → ℝ, (∀ i, ∑ s, limA f j i s * y s = 0) → y = 0 := fun y hy => by
    funext r
    have h := hy ⟨6 + r, by omega⟩
    fin_cases r <;> simpa [limA, limRow, limCls, Fin.sum_univ_three] using h
  have h := (limit_of_grows (fun i => limRow f j (limCls i)) b cls hr
    (grows_limPoly f j (Φ.mass Φ.openLine) p' p μ s t) (by decide) (by decide) hCrit hspan hc hV).2
  refine (h.const_mul (limK (SetCLink.ctParamsLevel P Φ D n))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [value_seDiag]
  simp only [jointEnergyFirstIntegral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => integral_congr_ae (.of_forall fun τ => ?_))
  exact (linkIntegrand_seDiag (SetCLink.ctParamsLevel { P with ε := ε } Φ D n) hε.ne' f j _ p' p
    μ s t).symm

/-- **The limit of f3h, `j = 0`**, at every pair, on or off shell, with a lower bound for `V`. -/
theorem tendsto_seDiag_f3h {c : ℝ} (hc : 0 < c)
    (hV : ∀ x ∈ simplexSet 11, symanzikU (limA 7 0) (simplexPoint x) ≠ 0 →
      c ≤ symanzikV (limA 7 0) (limP 0 p' p) (limM (Φ.mass Φ.openLine) P.mγ P.Λ) (simplexPoint x))
    (μ s t : Fin 4) :
    Tendsto (fun ε => SetCPauli.clsVal { P with ε := ε } Φ D (seDiag 7 0) (fun _ => n) p' p μ s t)
      (𝓝[>] 0) (𝓝 (limK (SetCLink.ctParamsLevel P Φ D n) * pvL (limA 7 0) (limP 0 p' p)
        (limM (Φ.mass Φ.openLine) P.mγ P.Λ) (limPoly 7 0 (Φ.mass Φ.openLine) p' p μ s t))) :=
  tendsto_seDiag P Φ D n 7 0 ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1]]
    ![0, 0, 3, 0, 4, 0, 0, 1, 2, 0, 1, 2] (by rw [limRow_f3h]; decide +kernel)
    (basisCrit_of_critB (by decide +kernel)) hc hV μ s t

/-- The limit of f3h, `j = 0`, at every on-shell pair with `q² ≥ 0`, the rest pair included. -/
theorem tendsto_seDiag_f3h_onShell (hm : 0 < Φ.mass Φ.openLine) (hmγ : 0 < P.mγ) (hΛ : P.mγ ≤ P.Λ)
    (hp' : Minkowski.dot p' p' = -Φ.mass Φ.openLine ^ 2)
    (hp : Minkowski.dot p p = -Φ.mass Φ.openLine ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) (μ s t : Fin 4) :
    Tendsto (fun ε => SetCPauli.clsVal { P with ε := ε } Φ D (seDiag 7 0) (fun _ => n) p' p μ s t)
      (𝓝[>] 0) (𝓝 (limK (SetCLink.ctParamsLevel P Φ D n) * pvL (limA 7 0) (limP 0 p' p)
        (limM (Φ.mass Φ.openLine) P.mγ P.Λ) (limPoly 7 0 (Φ.mass Φ.openLine) p' p μ s t))) :=
  tendsto_seDiag_f3h P Φ D n (by positivity) (limV_f3h hm hmγ hΛ hp' hp hq) μ s t

end QED.ChainProof.SetEThree

end
