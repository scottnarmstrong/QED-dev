/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeLinks
public import QED.ThreeLoopE.SetECtBridge
public import QED.ThreeLoopE.SetEF3aBareVal
import QED.ThreeLoopE.SetEF3aDom
public import QED.ThreeLoopE.SetEF3bBareVal
public import QED.ThreeLoopE.SetEF3dBareVal
import QED.ThreeLoopE.SetEF3dTerm
public import QED.ThreeLoopE.SetEF3gBareVal
public import QED.ThreeLoopE.SetEF3hBareTarget
public import QED.ThreeLoopE.SetEF3iBareVal
public import QED.ThreeLoopE.SetEF3jBareVal

/-!
# The comparison of the two schemes from one dominated density (conditional)

`crossB ct d` is the sum of the ten bare densities and of a counterterm density `ct d`, each
integrated over the electron parameters, averaged over the names of the three photons.

* `tendsto_cross`: the hypothesis `hcross` of the final theorem for `fin = 0`, `rm = aSetE P₀`,
  `rd = dr = crossDr vc` along `irrNearNeg` (real `d > 4`, irrational).
* `isFormFactorPair_vertexSetE_pauli_limit_of_dominated`: the final theorem with this data.

**Both are conditional** on `CrossDominated ct` (one integrable majorant of `crossB ct d` for
`d > 4`, and pointwise convergence at `d = 4`), `BareRegInt P₀`, `IsCtDensity P₀ ct` and
`HasValC vc`. A single bare density is not integrable for `d > 4`; only its value (`HasVal`) is
used, and the values add up to the integral of `crossB ct d` because this sum is integrable.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open QED.WickModel (Params IsOnePI)
open QED.DimReg QED.DimReg.DilVal QED.Algebra.IBPCert QED.ThreeLoopE QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetEShp (setERegulator setEConst setEConst_four)
open QED.ThreeLoopE.SetEF3a QED.ThreeLoopE.SetEF3b QED.ThreeLoopE.SetEF3c QED.ThreeLoopE.SetEF3d
open QED.ThreeLoopE.SetEF3g QED.ThreeLoopE.SetEF3h QED.ThreeLoopE.SetEF3i QED.ThreeLoopE.SetEF3j
open QED.ThreeLoop QED.ChainProof.SetEThree QED.ChainProof.SetEFixed QED.ChainProof.SetECtProj
open QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ChainProof.SetECrossDom

/-! ### The density -/

/-- A density integrated over the electron parameters. -/
noncomputable def eInt {q : ℕ} (f : (Fin (3 + q) → ℝ) → ℂ) (a : Fin 3 → ℝ) : ℂ :=
  ∫ y in orth (Fin q), f (Fin.append a y)

/-- **The bare densities of the ten families** in the photon parameters, with `1 / ∏ Γ(νᵢ)`. As in
`aSetE`, f3e is f3b and f3f is f3d. -/
noncomputable def bareRho (d : ℂ) : Fin 10 → (Fin 3 → ℝ) → ℂ :=
  let b := fun a => 1 / 2 * eInt (q := 4) (bTerm .one false d) a
  let e := eInt (q := 5) (dTerm .one d)
  ![eInt (q := 5) (aTerm .one d), b, eInt (q := 5) (cBare d), e, b, e,
    fun a => 1 / 2 * eInt (q := 4) (fgTerm .one d) a,
    fun a => 1 / 6 * eInt (q := 3) (fhBare d) a,
    fun a => 1 / 2 * eInt (q := 4) (iTerm .one false d) a,
    fun a => 1 / 4 * eInt (q := 3) (jBare d) a]

/-- The mean over the names of the three photons. -/
noncomputable def photonSym (g : (Fin 3 → ℝ) → ℂ) (a : Fin 3 → ℝ) : ℂ :=
  1 / 6 * ∑ s : Equiv.Perm (Fin 3), g (a ∘ s)

/-- **The density `B_d`**: the mean over the photon names of the ten bare densities plus the
counterterm density `ct d`, which contains the factor `8 (d - 1) (d - 2)` of the projector. -/
noncomputable def crossB (ct : ℂ → (Fin 3 → ℝ) → ℂ) (d : ℂ) : (Fin 3 → ℝ) → ℂ :=
  photonSym fun a => ∑ f, bareRho d f a + ct d a

/-- **The values of the ten bare densities** in dimension `d`, in the normalization of the
certificates. `vc` stands for the value of f3c. -/
noncomputable def bareVal (vc : ℂ → ℂ) (d : ℂ) : Fin 10 → ℂ :=
  let b := setETargetValue f3b f3bTarget f3bVal d
  let e := setETargetValue f3d f3dTarget f3dVal d
  ![setETargetValue f3a f3aTarget f3aVal d, b, vc d, e, b, e,
    setETargetValue f3g f3gTarget f3gVal d, setETargetValue f3h f3hTarget f3hVal d,
    setETargetValue f3i f3iTarget f3iVal d, setETargetValue f3j f3jTarget f3jVal d]

/-- **The data `dr`**: `setEConst d` times the value of the family, and for f3c (`2`) also the
counterterm `setECtDR d`. -/
noncomputable def crossDr (vc : ℂ → ℂ) (f : Fin 10) (d : ℂ) : ℂ :=
  setEConst d * (bareVal vc d f + if f = 2 then setECtDR d else 0)

/-! ### The hypotheses

Nothing in this section is proved in this file. The proofs are in later files: `bareRegInt`
(`SetERegIntBare.lean`) for `BareRegInt`, `isCtDensity_ctDens` (`SetECtDensModel.lean`) for
`IsCtDensity` with the density `ctDens`, `hasValC_f3cJ` (`SetEFinal.lean`) for `HasValC`. For
`CrossDominated` with `ctDens`, the bound is `crossB_dom_of_sum` (`SetECrossSum.lean`) applied to
`crossSum_bg_dom` and `letterIds_closed`, and the convergence is `tendsto_crossB`
(`SetERegContBare.lean`) with `tendsto_ctDens_irrNearNeg`; they are put together in
`SetEHeadline.lean`. -/

/-- **Hypothesis.** The regulator times the density `B` is integrable in all `n` parameters. -/
def RegInt (P₀ : Params) {n : ℕ} (B : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ mγ Λ : ℝ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m →
    IntegrableOn (fun α => (setERegulator (phT n) P₀.m (mγ, Λ) α : ℂ) * B α) (posT n)

/-- **Hypothesis 1.** The bare densities at `d = 4` are integrable against the regulator, jointly in
the photon and electron parameters. -/
structure BareRegInt (P₀ : Params) : Prop where
  a : RegInt P₀ (aTerm .one 4)
  b : RegInt P₀ (bTerm .one false 4)
  c : RegInt P₀ (cBare 4)
  d : RegInt P₀ (dTerm .one 4)
  g : RegInt P₀ (fgTerm .one 4)
  h : RegInt P₀ (fhBare 4)
  i : RegInt P₀ (iTerm .one false 4)
  j : RegInt P₀ (jBare 4)

/-- **Hypotheses 2 and 3: `ct` is a counterterm density.** It contains the factor
`8 (d - 1) (d - 2)`, as `setECtDR` does, and it need not be symmetric in the photons. -/
structure IsCtDensity (P₀ : Params) (ct : ℂ → (Fin 3 → ℝ) → ℂ) : Prop where
  meas : ∀ d : ℝ, Measurable (ct d)
  /-- At `d = 4` it is integrable against the regulator. -/
  integrable : ∀ mγ Λ : ℝ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → IntegrableOn
    (fun a => (setERegulator Finset.univ P₀.m (mγ, Λ) a : ℂ) * ct 4 a) (orth (Fin 3))
  /-- The regulated integral at `d = 4` is the counterterm total of the model. -/
  model : ∀ mγ Λ : ℝ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → (ctCoeff P₀ mγ Λ : ℂ) = setEConst 4 *
    ∫ a in orth (Fin 3), (setERegulator Finset.univ P₀.m (mγ, Λ) a : ℂ) * ct 4 a
  /-- For irrational `d > 4` its value is the counterterm in dimension `d`. -/
  value : ∀ d : ℝ, Irr (d : ℂ) → 4 < d → HasVal (ct d) (setECtDR d)

/-- **Hypothesis 4.** The bare density of f3c has the value `vc d` for irrational `d > 4`. -/
def HasValC (vc : ℂ → ℂ) : Prop :=
  ∀ d : ℝ, Irr (d : ℂ) → 4 < d → HasVal (eInt (q := 5) (cBare d)) (vc d)

/-- **The hypothesis on `B_d`**: at almost every `a`, one integrable majorant for all irrational
`d ∈ (4, 4 + r)`, and `B_d → B_4` for `d = 4 - 2 ε → 4` along `irrNearNeg`. The exceptional null
set of the majorant does not depend on `d`. -/
structure CrossDominated (ct : ℂ → (Fin 3 → ℝ) → ℂ) : Prop where
  dom : ∃ r > 0, ∃ Q : (Fin 3 → ℝ) → ℝ, IntegrableOn Q (orth (Fin 3)) ∧
    ∀ᵐ a ∂volume.restrict (orth (Fin 3)), ∀ d : ℝ, Irr (d : ℂ) → 4 < d → d < 4 + r →
      ‖crossB ct d a‖ ≤ Q a
  cont : ∀ᵐ a ∂volume.restrict (orth (Fin 3)),
    Tendsto (fun ε : ℂ => crossB ct (4 - 2 * ε) a) irrNearNeg (𝓝 (crossB ct 4 a))

/-! ### Measurability -/

/-- A Gaussian density with a polynomial numerator is measurable in the parameters. -/
theorem measurable_gauss {n : ℕ} (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (d : ℂ) (k : Fin n → ℕ)
    {pad : (Fin n → ℝ) → Fin 9 → ℝ} (hp : ∀ i, Measurable fun α => pad α i)
    (N : MvPolynomial (Fin 10) ℤ) : Measurable fun α => (∏ i, (α i : ℂ) ^ k i) *
      gGauss L e d (pad α) * MvPolynomial.aeval (gPt L e d (pad α)) N := by
  have hM : ∀ a b, Measurable fun α => gMat L (pad α) a b := fun a b => by
    simp only [gMat, Matrix.of_apply]; fun_prop
  have hV : ∀ a, Measurable fun α => gVec L e (pad α) a := fun a => by
    simp only [gVec]; fun_prop
  have hA : ∀ a b, Measurable fun α => (gMat L (pad α)).adjugate a b := fun a b => by
    fin_cases a <;> fin_cases b <;> simp only [Matrix.adjugate_fin_three] <;> simp <;> fun_prop
  have hU : Measurable fun α => gU L (pad α) := by
    simp only [gU, Matrix.det_fin_three]; fun_prop
  have hP : ∀ i, Measurable fun α => gPt L e d (pad α) i := fun i => by
    fin_cases i <;> simp [gPt, gS, gC, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> fun_prop
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', gGauss, gF, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]
  fun_prop

theorem measurable_eInt {q : ℕ} {f : (Fin (3 + q) → ℝ) → ℂ} (hf : Measurable f) :
    Measurable (eInt f) := by
  have h : Measurable fun p : (Fin 3 → ℝ) × (Fin q → ℝ) => Fin.append p.1 p.2 :=
    measurable_pi_iff.2 fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp <;> fun_prop
  exact ((hf.comp h).stronglyMeasurable.integral_prod_right').measurable

theorem measurable_bareRho (d : ℂ) (f : Fin 10) : Measurable (bareRho d f) := by
  have hb : Measurable (bTerm .one false d) := by
    change Measurable fun α => bTerm .one false d α
    simp only [bTerm, bFac, bPre, bEA, bU, bEO, bPt, bZ, bT, bW, bV, bQ, bY, bX, bTau, bRho, bScale,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_eight, Matrix.cons_val]
    fun_prop
  have hg : Measurable (fgTerm .one d) := by
    have h := measurable_gauss fgLine fgExt d (fun i => fgNu i - 1) (pad := fgPad)
      (fun i => by fin_cases i <;> simp [fgPad] <;> fun_prop) fgNum
    convert h using 2 with α
    have h : fgEX .one α = gF fgLine fgExt (fgPad α) / gU fgLine (fgPad α) := by
      simp [fgEX, fgDamp, fgUX, fgLineX, fgExtX]
    rw [fgTerm, fgNumX, h, gGauss]
    simp only [mul_assoc]
    rfl
  have hh : Measurable (fhBare d) :=
    measurable_gauss fhLine fhExt d _ (fun i => by fin_cases i <;> simp [fhPad] <;> fun_prop) _
  have hi : Measurable (iTerm .one false d) := by
    have h := measurable_gauss iLine iExt d (fun i => iNu i - 1) (pad := iPad)
      (fun i => by fin_cases i <;> simp [iPad] <;> fun_prop) iNum
    convert h using 2 with α
    have h : iEX .one false α = gF iLine iExt (iPad α) / gU iLine (iPad α) := by
      simp [iEX, iDamp, iUX, iLineX, iExtE]
    rw [iTerm, h, gGauss]
    simp only [mul_assoc]
    rfl
  have b := (measurable_eInt (q := 4) hb).const_mul (1 / 2)
  have e := measurable_eInt (q := 5) (QED.ThreeLoopE.SetEF3d.measurable_dTerm .one d)
  fin_cases f
  exacts [measurable_eInt (q := 5) (measurable_aTerm .one d), b,
    measurable_eInt (q := 5) (measurable_cBare d), e, b, e,
    (measurable_eInt (q := 4) hg).const_mul (1 / 2),
    (measurable_eInt (q := 3) hh).const_mul (1 / 6),
    (measurable_eInt (q := 4) hi).const_mul (1 / 2),
    (measurable_eInt (q := 3) (measurable_jBare d)).const_mul (1 / 4)]

theorem measurable_crossB {ct : ℂ → (Fin 3 → ℝ) → ℂ} {d : ℂ} (h : Measurable (ct d)) :
    Measurable (crossB ct d) := by
  have h1 := measurable_bareRho d
  have h2 : Measurable fun a => ∑ f, bareRho d f a + ct d a := by fun_prop
  refine (Finset.measurable_fun_sum _ fun s _ => h2.comp ?_).const_mul _
  exact measurable_pi_iff.2 fun i => measurable_pi_apply (s i)

/-! ### Values -/

theorem hasVal_sym {g : (Fin 3 → ℝ) → ℂ} {v : ℂ} (h : HasVal g v) : HasVal (photonSym g) v := by
  have h1 := (HasVal.finset_sum Finset.univ fun s (_ : s ∈ (Finset.univ : Finset
    (Equiv.Perm (Fin 3)))) => h.comp_equiv s).const_mul (1 / 6)
  have h2 : 1 / 6 * ∑ _s : Equiv.Perm (Fin 3), v = v := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Nat.factorial]
    ring
  exact h2 ▸ h1

/-- A value of a symmetric multiple `K B_d` from values of the ten bare densities and of `ct`. -/
theorem hasVal_crossB {ct : ℂ → (Fin 3 → ℝ) → ℂ} {d : ℂ} {K : (Fin 3 → ℝ) → ℂ}
    (hK : ∀ (s : Equiv.Perm (Fin 3)) a, K (a ∘ s) = K a) {v : Fin 10 → ℂ} {w : ℂ}
    (h : ∀ f, HasVal (fun a => K a * bareRho d f a) (v f))
    (hc : HasVal (fun a => K a * ct d a) w) :
    HasVal (fun a => K a * crossB ct d a) (∑ f, v f + w) := by
  refine (hasVal_sym ((HasVal.finset_sum Finset.univ fun f _ => h f).add hc)).congr fun a _ => ?_
  simp only [photonSym, crossB, hK, ← Finset.mul_sum, ← mul_add]
  ring

/-- The integral over all parameters, as a value in the photon parameters. -/
theorem hasVal_eInt {q : ℕ} {f : (Fin (3 + q) → ℝ) → ℂ} (h : IntegrableOn f (orth (Fin (3 + q)))) :
    HasVal (eInt f) (∫ α in orth (Fin (3 + q)), f α) := by
  have hm := volume_measurePreserving_piCongrLeft (fun _ : Fin (3 + q) => ℝ) finSumFinEquiv
  have ha (x : Fin 3 ⊕ Fin q → ℝ) :
      MeasurableEquiv.piCongrLeft (fun _ : Fin (3 + q) => ℝ) finSumFinEquiv x =
        Fin.append (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    funext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    cases j <;> simp
  have hs : MeasurableEquiv.piCongrLeft (fun _ : Fin (3 + q) => ℝ) finSumFinEquiv ⁻¹'
      orth (Fin (3 + q)) = orth (Fin 3 ⊕ Fin q) := by
    ext x
    rw [Set.mem_preimage, ha, mem_orth, mem_orth, Fin.forall_fin_add, Sum.forall]
    simp
  have hm' := hm.restrict_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (orth (Fin (3 + q)))
  rw [hs] at hm'
  have h1 := (hm'.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h
  have h2 := hm'.integral_comp (MeasurableEquiv.measurableEmbedding _) f
  have h3 := integrableOn_sum.1 h1
  simp only [Function.comp_def, ha, Sum.elim_inl, Sum.elim_inr] at h2 h3
  rw [← h2, integral_sum]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [integral_prod _ h3]
  exact HasVal.of_integrableOn h3.integral_prod_left

theorem reg_append (m : ℝ) (r : ℝ × ℝ) {q : ℕ} (a : Fin 3 → ℝ) (y : Fin q → ℝ) :
    setERegulator (phT (3 + q)) m r (Fin.append a y) = setERegulator Finset.univ m r a := by
  simp [setERegulator, phT, Finset.prod_filter, Fin.prod_univ_add]

theorem reg_perm (m : ℝ) (r : ℝ × ℝ) (s : Equiv.Perm (Fin 3)) (a : Fin 3 → ℝ) :
    setERegulator Finset.univ m r (a ∘ s) = setERegulator Finset.univ m r a :=
  Equiv.prod_comp s fun i => Real.exp (-((r.1 / m) ^ 2 * a i)) - Real.exp (-((r.2 / m) ^ 2 * a i))

theorem orth_eq_posT (n : ℕ) : orth (Fin n) = posT n := Set.ext fun _ => mem_orth

/-- The value of the diagrams of one family, as a value in the photon parameters. -/
theorem hasVal_reg {P₀ : Params} {mγ Λ : ℝ} (h0 : 0 < mγ) (h1 : mγ < Λ) (h2 : mγ < 2 * P₀.m)
    {q : ℕ} {B : (Fin (3 + q) → ℝ) → ℂ} (w : ℝ) (hB : ∀ α ∈ posT (3 + q), (B α).im = 0)
    (h : RegInt P₀ B) : HasVal
      (fun a => (setERegulator Finset.univ P₀.m (mγ, Λ) a : ℂ) * (w * eInt B a))
      (3072 * (setEVal (w / 3072) (phT (3 + q)) (posT (3 + q)) B P₀.m mγ Λ : ℂ)) := by
  have h3 := h mγ Λ h0 h1 h2
  rw [← orth_eq_posT] at h3
  have h4 := (hasVal_eInt h3).const_mul w
  rw [setEVal_eq rfl (measurableSet_posT _) hB, ← orth_eq_posT]
  convert h4 using 1
  · funext a
    simp only [eInt, reg_append, integral_const_mul]
    ring
  · push_cast
    ring

/-- The values of the ten families of the model, as values in the photon parameters. -/
theorem hasVal_model {P₀ : Params} (H : BareRegInt P₀) {mγ Λ : ℝ} (h0 : 0 < mγ) (h1 : mγ < Λ)
    (h2 : mγ < 2 * P₀.m) (f : Fin 10) : HasVal
      (fun a => (setERegulator Finset.univ P₀.m (mγ, Λ) a : ℂ) * bareRho 4 f a)
      (3072 * (aSetE P₀ f mγ Λ : ℂ)) := by
  have hc : ∀ α ∈ posT 8, (cBare 4 α).im = 0 := fun α hα => by
    have hw : cW α ∈ reC := prod_mem fun i _ => pow_mem (ofReal_mem_reC _) _
    obtain ⟨x, hx⟩ := densThree_f3c hα ▸ densThree_mem 2 hw fun t => intCast_mem _ (cLiftSign t)
    exact hx ▸ ofReal_im x
  have a := hasVal_reg h0 h1 h2 (q := 5) 1 (IsBare.im (f := 0) (ν := aNu) (r := 1)
    (fun α hα => by simpa using densThree_f3a hα) (by norm_num)) H.a
  have b := hasVal_reg h0 h1 h2 (q := 4) (1 / 2) (IsBare.im (f := 1) (ν := bNu) (r := 1 / 2)
    (fun α hα => by push_cast; exact densThree_f3b hα) (by norm_num)) H.b
  have c := hasVal_reg h0 h1 h2 (q := 5) 1 hc H.c
  have d := hasVal_reg h0 h1 h2 (q := 5) 1 (IsBare.im (f := 3) (ν := dNu) (r := 1)
    (fun α hα => by simpa using densThree_f3d hα) (by norm_num)) H.d
  have g := hasVal_reg h0 h1 h2 (q := 4) (1 / 2) (IsBare.im (f := 6) (ν := fgNu) (r := 1 / 2)
    (fun α hα => by push_cast; exact densThree_f3g hα) (by norm_num)) H.g
  have h := hasVal_reg h0 h1 h2 (q := 3) (1 / 6) (IsBare.im (f := 7) (ν := fhNu) (r := 1 / 6)
    (fun α hα => by push_cast; exact densThree_f3h hα) (by norm_num)) H.h
  have i := hasVal_reg h0 h1 h2 (q := 4) (1 / 2) (IsBare.im (f := 8) (ν := iNu) (r := 1 / 2)
    (fun α hα => by push_cast; exact densThree_f3i hα) (by norm_num)) H.i
  have j := hasVal_reg h0 h1 h2 (q := 3) (1 / 4) (IsBare.im (f := 9) (ν := jNu) (r := 1 / 4)
    (fun α hα => by push_cast; exact densThree_f3j hα) (by norm_num)) H.j
  norm_num only [ofReal_one, one_mul, ofReal_div, ofReal_ofNat] at a b c d g h i j
  have e1 : cPhotons = phT 8 := by decide
  have e2 : jPhotons = phT 6 := by decide
  have e3 : jdOrth = posT 6 := Set.ext fun _ => mem_jdOrth
  fin_cases f
  · exact a
  · exact b
  · change HasVal _ (3072 * (setEVal _ cPhotons cOrth _ _ _ _ : ℂ))
    rw [e1]
    exact c
  · exact d
  · exact b
  · exact d
  · exact g
  · exact h
  · exact i
  · change HasVal _ (3072 * (setEVal _ jPhotons jdOrth _ _ _ _ : ℂ))
    rw [e2, e3]
    exact j

/-- The values of the ten bare densities in dimension `d > 4`; that of f3c is a hypothesis. -/
theorem hasVal_dim {vc : ℂ → ℂ} (hc : HasValC vc) {d : ℝ} (hd : Irr (d : ℂ)) (h4 : 4 < d)
    (f : Fin 10) : HasVal (bareRho d f) (bareVal vc d f) := by
  have two {g : (Fin 3 → ℝ) → ℂ} {x : ℂ} (h : HasVal g (2 * x)) :
      HasVal (fun a => 1 / 2 * g a) x := by
    have h1 := h.const_mul (1 / 2)
    rwa [← mul_assoc, show (1 / 2 * 2 : ℂ) = 1 by norm_num, one_mul] at h1
  have b : HasVal (fun a => 1 / 2 * eInt (q := 4) (bTerm .one false d) a)
      (setETargetValue f3b f3bTarget f3bVal d) := by
    refine two ((hasVal_bRho hd h4).congr fun a ha => ?_)
    refine setIntegral_congr_fun measurableSet_orth fun y hy => (bTerm_one _ ?_).symm
    refine (Fin.forall_fin_add fun i => 0 < Fin.append a y i).2 ⟨fun i => ?_, fun i => ?_⟩
    exacts [by simpa using mem_orth.1 ha i, by simpa using mem_orth.1 hy i]
  have e := hasVal_dRho hd h4
  have h := (hasVal_fhRho hd h4).const_mul (1 / 6)
  rw [f3hVal_labels hd, ← mul_assoc, show (1 / 6 * 6 : ℂ) = 1 by norm_num, one_mul] at h
  have j := (hasVal_jRho hd h4).const_mul (1 / 4)
  rw [← mul_assoc, show (1 / 4 * 4 : ℂ) = 1 by norm_num, one_mul] at j
  fin_cases f
  exacts [hasVal_aRho hd h4, b, hc d hd h4, e, b, e, two (hasVal_fgRho hd h4),
    h, two (hasVal_iRho hd h4), j]

/-! ### The two limits -/

theorem eventually_dim {r : ℝ} (hr : 0 < r) : ∀ᶠ ε : ℂ in irrNearNeg,
    ∃ d : ℝ, 4 - 2 * ε = d ∧ Irr (d : ℂ) ∧ 4 < d ∧ d < 4 + r := by
  refine eventually_map.2 ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show -(r / 2) < 0 by linarith))] with ε hε h1
  exact ⟨4 - 2 * ε, by push_cast; ring, fun q hq => hε.2 ⟨q, by exact_mod_cast hq.symm⟩,
    by linarith [hε.1], by linarith [Set.mem_Ioi.1 h1]⟩

theorem eventually_reg {m : ℝ} (hm : 0 < m) : ∀ᶠ r : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop,
    0 < r.1 ∧ r.1 < r.2 ∧ r.1 < 2 * m := by
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 ∧ x < 2 * m := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < 2 * m by linarith))] with x a b c
    exact ⟨a, b, c⟩
  filter_upwards [h1.prod_mk (eventually_gt_atTop 1)] with r h
  exact ⟨h.1.1, h.1.2.1.trans h.2, h.1.2.2⟩

/-- **The cross statement from one dominated density (conditional).** -/
theorem tendsto_cross {P₀ : Params} (hm : 0 < P₀.m) {ct : ℂ → (Fin 3 → ℝ) → ℂ} {vc : ℂ → ℂ}
    (hB : CrossDominated ct) (hreg : BareRegInt P₀) (hct : IsCtDensity P₀ ct) (hc : HasValC vc) :
    Tendsto (fun z : (ℝ × ℝ) × ℂ =>
        (∑ f, (aSetE P₀ f z.1.1 z.1.2 : ℂ) + ctCoeff P₀ z.1.1 z.1.2) -
          ∑ f, crossDr vc f (4 - 2 * z.2))
      ((𝓝[>] 0 ×ˢ atTop) ×ˢ irrNearNeg) (𝓝 0) := by
  obtain ⟨r, hr, Q, hQ, hdom⟩ := hB.dom
  have hmeas (d : ℝ) : AEStronglyMeasurable (crossB ct d) (volume.restrict (orth (Fin 3))) :=
    (measurable_crossB (hct.meas d)).aestronglyMeasurable
  have hdom4 : ∀ᵐ a ∂volume.restrict (orth (Fin 3)), ‖crossB ct 4 a‖ ≤ Q a := by
    filter_upwards [hdom, hB.cont] with a h hc
    refine le_of_tendsto hc.norm <| (eventually_dim hr).mono fun ε ⟨d, e, hd, h4, h5⟩ => ?_
    rw [e]; exact h d hd h4 h5
  have ae {p : (Fin 3 → ℝ) → Prop} (h : ∀ a ∈ orth (Fin 3), p a) :
      ∀ᵐ a ∂volume.restrict (orth (Fin 3)), p a :=
    (ae_restrict_iff' measurableSet_orth).2 (.of_forall h)
  have hmeas4 : AEStronglyMeasurable (crossB ct 4) (volume.restrict (orth (Fin 3))) := by
    simpa using hmeas 4
  have hR (x : ℝ × ℝ) : AEStronglyMeasurable (fun a : Fin 3 → ℝ =>
      (setERegulator Finset.univ P₀.m x a : ℂ) * crossB ct 4 a)
        (volume.restrict (orth (Fin 3))) :=
    (measurable_ofReal.comp (QED.ThreeLoopE.SetEShp.measurable_setERegulator _ _ x)
      ).aestronglyMeasurable.mul hmeas4
  have hRb (x : ℝ × ℝ) : ∀ᵐ a ∂volume.restrict (orth (Fin 3)),
      ‖(setERegulator Finset.univ P₀.m x a : ℂ) * crossB ct 4 a‖ ≤ Q a := by
    filter_upwards [hdom4, ae_restrict_mem measurableSet_orth] with a h ha
    rw [norm_mul, norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (QED.ThreeLoopE.SetEShp.norm_setERegulator_le _ _
      _ fun i _ => mem_orth.1 ha i)).trans h
  -- the model side
  have hM : Tendsto (fun x : ℝ × ℝ => ∑ f, (aSetE P₀ f x.1 x.2 : ℂ) + ctCoeff P₀ x.1 x.2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (setEConst 4 * ∫ a in orth (Fin 3), crossB ct 4 a)) := by
    have h := (tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ) ×ˢ atTop) Q
      (.of_forall hR) (.of_forall fun x => hRb x) hQ (ae fun a ha => by
        simpa using ((continuous_ofReal.tendsto 1).comp
          (QED.ThreeLoopE.SetEShp.tendsto_setERegulator Finset.univ hm fun i _ =>
            mem_orth.1 ha i)).mul_const (crossB ct 4 a))).const_mul (setEConst 4)
    refine h.congr' ((eventually_reg hm).mono fun x ⟨h0, h1, h2⟩ => ?_)
    have h3 := hasVal_crossB (fun s a => by rw [reg_perm]) (hasVal_model hreg h0 h1 h2)
      (.of_integrableOn (hct.integrable _ _ h0 h1 h2))
    rw [(HasVal.of_integrableOn (Integrable.mono' hQ (hR x) (hRb x))).unique h3, mul_add,
      ← hct.model _ _ h0 h1 h2, ← Finset.mul_sum, setEConst_four, ← mul_assoc]
    norm_num
  -- the dimensional side
  have hD : Tendsto (fun ε : ℂ => ∑ f, crossDr vc f (4 - 2 * ε)) irrNearNeg
      (𝓝 (setEConst 4 * ∫ a in orth (Fin 3), crossB ct 4 a)) := by
    have e : Tendsto (fun ε : ℂ => 4 - 2 * ε) irrNearNeg (𝓝 4) := by
      have : Continuous fun ε : ℂ => 4 - 2 * ε := by fun_prop
      simpa using (this.tendsto 0).mono_left (irrNearNeg_le.trans nhdsWithin_le_nhds)
    have : irrNearNeg.IsCountablyGenerated := by unfold irrNearNeg; infer_instance
    have h := (QED.ThreeLoopE.SetEShp.continuousAt_setEConst.tendsto.comp e).mul
      (tendsto_integral_filter_of_dominated_convergence (l := irrNearNeg) Q
        ((eventually_dim hr).mono fun ε ⟨d, e, _⟩ => by rw [e]; exact hmeas d)
        ((eventually_dim hr).mono fun ε ⟨d, e, hd, h4, h5⟩ => by
          rw [e]; exact hdom.mono fun a h => h d hd h4 h5) hQ hB.cont)
    refine h.congr' ((eventually_dim hr).mono fun ε ⟨d, e, hd, h4, h5⟩ => ?_)
    have h3 := hasVal_crossB (K := 1) (fun _ _ => rfl)
      (fun f => by simpa using hasVal_dim hc hd h4 f) (by simpa using hct.value d hd h4)
    simp only [Pi.one_apply, one_mul] at h3
    simp only [Function.comp_apply, e, crossDr, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [(HasVal.of_integrableOn (Integrable.mono' hQ (hmeas d)
      (hdom.mono fun a h => h d hd h4 h5))).unique h3]
  simpa using (hM.comp tendsto_fst).sub (hD.comp tendsto_snd)

/-! ### The conditional final theorem -/

/-- **(HE₆), conditional, with one dominated density in place of `hmodel`, `hDR` and `hcross`.**
This is `SetEThree.isFormFactorPair_vertexSetE_pauli_limit_of_remainders` along `irrNearNeg` with
`fin = 0`, `rm = aSetE P₀` and `rd = dr = crossDr vc`.

**Hypotheses of this theorem:** `hB` (the majorant of `B_d` and `B_d → B_4`), `hreg` (joint
integrability of the regulated bare densities), `hct` (`ct` is a counterterm density), `hc` (the
value of f3c), and `hasm`, `h1`, `hN`, `hN0` as in that theorem. All of them are proved in other
files for the data of `QED.ChainProof.SetEHeadline.isFormFactorPair_vertexSetE_pauli_limit`: `hB`,
`hreg`, `hct`, `hc` as described above at the hypotheses, `hasm` in `crossDr_assembly`, `h1` in
`QED.ThreeLoopE.i1PInt_zero`, `hN` and `hN0` in `continuousAt_setENorm` and `setENorm_zero`. -/
theorem isFormFactorPair_vertexSetE_pauli_limit_of_dominated {ct : ℂ → (Fin 3 → ℝ) → ℂ}
    {vc N : ℂ → ℂ} (P₀ : Params) (hB : CrossDominated ct) (hreg : BareRegInt P₀)
    (hct : IsCtDensity P₀ ct) (hc : HasValC vc)
    (hasm : ∀ᶠ ε in irrNearNeg, ∑ f, crossDr vc f (4 - 2 * ε) =
      N ε * setECombination setEPhysicalMasters ε)
    (h1 : QED.ThreeLoopE.i1PInt 0 = QED.ThreeLoopE.setELaurentI1 0)
    (hN : ContinuousAt N 0) (hN0 : N 0 = 1)
    (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (η : ℝ) (hη : 0 < η) :
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        (∃ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D Graded.leptonRep 2) ∧
        ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D Graded.leptonRep 2 →
          (∃ s : ℝ × ℝ × ℝ, IsVPShareOnShell
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D s) ∧
          ∀ s : ℝ × ℝ × ℝ, IsVPShareOnShell
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D s →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) (noLoopRemainder D s)
              (fun C _ => IsOnePI C ∧ IsOpenLineOnly C) 7 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) (noLoopRemainder D s)
              (fun C _ => IsOnePI C ∧ IsOpenLineOnly C) 7 p' p V →
              (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 -
                  (QED.ThreeLoop.a1SixSetE : ℂ)‖ < η := by
  exact isFormFactorPair_vertexSetE_pauli_limit_of_remainders (fin := 0)
    (rm := fun f x y => (aSetE P₀ f x y : ℂ)) (rd := crossDr vc) (dr := crossDr vc) irrNearNeg_le
    P₀ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun f _ _ => by simp) (fun f _ _ => by simp)
    (tendsto_cross hm hB hreg hct hc) hasm h1 hN hN0 he hm η hη

end QED.ChainProof.SetECrossDom

end
