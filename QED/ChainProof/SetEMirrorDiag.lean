/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.HCCovConj
public import QED.ChainProof.SetECtTotalLink
import QED.ChainProof.SetEEnumLine
import QED.ChainProof.SetEMirror
import QED.ChainProof.SetCLimCtS

/-!
# The diagrams of f3e and f3f from those of f3b and f3d

Charge conjugation maps the diagram `(f, j)` to `(mirrorFam f, 4 - j)`, for `f` in f3b, f3d, f3e,
f3f. At fixed `ε` and for all momenta, `V_f(p', p) = θ (V_{mirrorFam f}(p, p'))` with
`θ X = Γ C Xᵀ C Γ` (`famDiag_mirror`). Hence `familyDiagLink_f3f`, `familyDiagLink_f3e` and, for all
ten families from the other eight, `familyDiagLink_of_eight`. These are conditional on the links of
f3b and f3d.
-/

public section

open Complex Matrix Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance QED.ChainProof.SetEFixed QED.ChainProof.Conj
open QED.WickModel QED.TwoLoop.Enumeration QED.TwoLoop.Relabel QED.ChainProof.SetEEnum

namespace QED.ChainProof.SetEMirror

local notation "M₄" => Matrix (Fin 4) (Fin 4) ℂ

/-- The mirror map `θ X = Γ C Xᵀ C Γ` of vertex matrices, an antihomomorphism. -/
noncomputable def mirrorOp (X : M₄) : M₄ :=
  chir * (chargeConj * Xᵀ * chargeConj) * chir

local notation "θ" => mirrorOp

theorem mirrorOp_mul (X Y : M₄) : θ (X * Y) = θ Y * θ X := by
  have e : θ Y * θ X = chir * (chargeConj * Yᵀ * (chargeConj * ((chir * chir) *
      chargeConj)) * Xᵀ * chargeConj) * chir := by simp only [mirrorOp, Matrix.mul_assoc]
  rw [e, chir_mul_chir, Matrix.one_mul, chargeConj_mul_self, Matrix.mul_one]
  simp only [mirrorOp, transpose_mul, Matrix.mul_assoc]

theorem mirrorOp_smul (c : ℂ) (X : M₄) : θ (c • X) = c • θ X := by
  simp only [mirrorOp, transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- `θ` as a linear map. -/
noncomputable def mirrorOpLin : M₄ →ₗ[ℂ] M₄ :=
  ⟨⟨θ, fun X Y => by simp only [mirrorOp, transpose_add, Matrix.mul_add, Matrix.add_mul]⟩,
    mirrorOp_smul⟩

theorem mirrorOp_sum {ι : Type*} (s : Finset ι) (X : ι → M₄) :
    θ (∑ i ∈ s, X i) = ∑ i ∈ s, θ (X i) := map_sum mirrorOpLin X s

theorem mirrorOp_gamma (μ : Fin 4) : θ (gamma μ) = gamma μ := by
  rw [mirrorOp, QED.OneLoop.chargeConj_mul_transpose_gamma_mul_chargeConj, Matrix.mul_neg,
    Matrix.neg_mul, chir_mul_gamma_mul_chir, neg_neg]

theorem mirrorOp_one : θ 1 = 1 := by
  rw [mirrorOp, transpose_one, Matrix.mul_one, chargeConj_mul_self, Matrix.mul_one, chir_mul_chir]

theorem mirrorOp_mirrorOp (X : M₄) : θ (θ X) = X := by
  ext a b
  simp only [mirrorOp, chir_mul_mul_chir_apply, QED.TwoLoop.LimitMirror.chargeConj_transpose_apply]
  fin_cases a <;> fin_cases b <;> simp [ccIdx, ccSign, Inv.sg]

theorem trace_mirrorOp (X : M₄) : trace (θ X) = trace X := by
  rw [mirrorOp, trace_mul_comm, ← Matrix.mul_assoc, chir_mul_chir, Matrix.one_mul, trace_mul_comm,
    ← Matrix.mul_assoc, chargeConj_mul_self, Matrix.one_mul, trace_transpose]

theorem mirrorOp_vecAct (L : Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → M₄)
    (μ : Fin 4) : θ (vecAct L V μ) = vecAct L (fun ν => θ (V ν)) μ := by
  simp only [vecAct, mirrorOp_sum, mirrorOp_smul]

theorem isSpinLift_mirrorOp {L : Matrix (Fin 4) (Fin 4) ℝ} {S T : M₄}
    (h : IsSpinLift L S T) : IsSpinLift L (θ T) (θ S) where
  mul_eq_one := by rw [← mirrorOp_mul, h.mul_eq_one, mirrorOp_one]
  cov := fun μ => by simpa only [mirrorOp_mul, mirrorOp_vecAct, mirrorOp_gamma,
    Matrix.mul_assoc] using congrArg θ (h.cov μ)

theorem mirrorOp_mass (m : ℝ) (p : Fin 4 → ℝ) :
    θ ((m : ℂ) • 1 - slash p) = (m : ℂ) • 1 - slash p := by
  have : θ ((m : ℂ) • 1 - slash p) = θ ((m : ℂ) • 1) - θ (slash p) := map_sub mirrorOpLin _ _
  rw [this]
  simp only [slash, mirrorOp_sum, mirrorOp_smul, mirrorOp_one, mirrorOp_gamma]

theorem trace_mirrorOp_mass (m : ℝ) (p' p : Fin 4 → ℝ) (V G : M₄) (hG : θ G = G) :
    trace (((m : ℂ) • 1 - slash p') * θ V * ((m : ℂ) • 1 - slash p) * G) =
      trace (((m : ℂ) • 1 - slash p) * V * ((m : ℂ) • 1 - slash p') * G) := by
  rw [← trace_mirrorOp]
  simp only [mirrorOp_mul, mirrorOp_mass, mirrorOp_mirrorOp, hG]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem dot_sub_swap (p' p : Fin 4 → ℝ) :
    Minkowski.dot (p' - p) (p' - p) = Minkowski.dot (p - p') (p - p') := by
  simp only [Minkowski.dot_eq, Pi.sub_apply]; ring

theorem formFactorProj₂_mirrorOp (e m : ℝ) (p' p : Fin 4 → ℝ) (V : Fin 4 → M₄) :
    formFactorProj₂ e m p' p (fun μ => θ (V μ)) = formFactorProj₂ e m p p' V := by
  have h1 : traceGammaProj m p' p (fun μ => θ (V μ)) = traceGammaProj m p p' V :=
    Finset.sum_congr rfl fun μ _ => trace_mirrorOp_mass m p' p _ _ (by
      simp only [gammaLower, mirrorOp_sum, mirrorOp_smul, mirrorOp_gamma])
  have h2 : traceVecProj m p' p (p' + p) (fun μ => θ (V μ)) = traceVecProj m p p' (p + p') V :=
    Finset.sum_congr rfl fun μ _ => by
      have := trace_mirrorOp_mass m p' p (V μ) 1 mirrorOp_one
      simp only [Matrix.mul_one] at this
      rw [this, add_comm]
  unfold formFactorProj₂
  rw [h1, h2, dot_sub_swap]

section Family
variable {m : ℝ} {X Y : ℝ → VertexFun} (h : ∀ ε p' p μ, X ε p' p μ = θ (Y ε p p' μ))
include h

theorem entryLim_mirror (p' p : Fin 4 → ℝ) (V : Fin 4 → M₄)
    (hV : EntryLim Y p p' V) : EntryLim X p' p (fun μ => θ (V μ)) := fun μ => by
  have hc : Continuous θ := LinearMap.continuous_of_finiteDimensional mirrorOpLin
  simp only [h]
  exact tendsto_matrix_iff.1 ((hc.tendsto _).comp (tendsto_matrix_iff.2 (hV μ)))

theorem covFamily_mirror (H : CovFamily m (EntryLim Y)) : CovFamily m (EntryLim X) := by
  refine covFamily_entryLim H.pos (fun p' p hpq => ?_)
    fun L S T hL p' p hpq h0 h1 V W hV hW μ => ?_
  · obtain ⟨V, hV⟩ := H.exists' p p' (isPairQ_swap hpq)
    exact ⟨_, entryLim_mirror h _ _ _ hV⟩
  · have hpq' := isPairQ_swap hpq
    obtain ⟨A, hA⟩ := H.exists' p p' hpq'
    obtain ⟨B, hB⟩ := H.exists' _ _ (isPairQ_map hL hpq' h1 h0)
    rw [hV.unique (entryLim_mirror h _ _ _ hA), hW.unique (entryLim_mirror h _ _ _ hB),
      ← mirrorOp_vecAct, ← H.cov L _ _ (isSpinLift_mirrorOp hL) p p' hpq' h1 h0 A B hA hB μ]
    simp only [mirrorOp_mul, mirrorOp_mirrorOp, Matrix.mul_assoc]

theorem pauliAtCanonical_mirror (H : CovFamily m (EntryLim Y)) (e : ℝ) {Q : ℝ} (hQ : 0 < Q) :
    CovFamily.pauliAtCanonical (EntryLim X) e m Q =
      CovFamily.pauliAtCanonical (EntryLim Y) e m Q := by
  have hc := H.isPairQ_canonical hQ
  obtain ⟨A, hA⟩ := H.exists' _ _ (isPairQ_swap hc)
  have h1 := (covFamily_mirror h H).formFactorProj₂_eq_pauliAtCanonical hc
    (entryLim_mirror h _ _ _ hA) e
  have h2 := H.formFactorProj₂_eq_pauliAtCanonical (isPairQ_swap hc) hA e
  have hq := QED.TwoLoop.PauliZero.dot_boostMomentum_sub_restMomentum H.pos hQ.le
  rw [hq] at h1
  rw [dot_sub_swap, hq] at h2
  rw [← h1, ← h2, formFactorProj₂_mirrorOp]

end Family

section Diagrams
open QED.ChainProof.SetCPauli QED.ChainProof.GradedMirror

/-- The mirror family: f3b ↔ f3e, f3d ↔ f3f. -/
def mirrorFam : Fin 10 → Fin 10 := ![0, 4, 2, 5, 1, 3, 6, 7, 8, 9]

/-- The reversal of the seven vertices. -/
def rev7 : Equiv.Perm (Fin 7) := permK ![6, 5, 4, 3, 2, 1, 0] ![6, 5, 4, 3, 2, 1, 0]

theorem ccC_seDiag : ∀ f : Fin 10, f = 1 ∨ f = 3 ∨ f = 4 ∨ f = 5 → ∀ j : Fin 5,
    ccC (seDiag f j) = relabelK rev7 (fun _ => rfl) (seDiag (mirrorFam f) j.rev) := by
  decide +kernel

theorem sameCycle_seDiag : ∀ f j x, Equiv.Perm.SameCycle (seDiag f j).1.1 x (.inl 0) := by
  decide +kernel

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F)

theorem clsVal_mirror {f : Fin 10} (hf : f = 1 ∨ f = 3 ∨ f = 4 ∨ f = 5) (j p' p μ) :
    clsVal P Φ D (seDiag f j) 0 p' p μ =
      θ (clsVal P Φ D (seDiag (mirrorFam f) j.rev) 0 p p' μ) := by
  have h1PI := (seDiag_props f j).1
  have hsum : ∑ v, externalMomentum (seDiag f j) (fun _ => p') (fun _ => p)
      (fun _ => p' - p) v = 0 := by rw [sum_externalMomentum h1PI.1]; simp
  suffices H : θ (clsVal P Φ D (seDiag f j) 0 p' p μ) =
      clsVal P Φ D (seDiag (mirrorFam f) j.rev) 0 p p' μ by rw [← H, mirrorOp_mirrorOp]
  ext a b
  rw [mirrorOp, chir_mul_mul_chir_apply, QED.TwoLoop.LimitMirror.chargeConj_transpose_apply]
  have h1 := contractionValue_ccC P Φ D (seDiag f j) h1PI.1.1 h1PI.2.1 0 (fun _ => p')
    (fun _ => p) (fun _ => p' - p) hsum (fun _ => ccIdx b) (fun _ => ccIdx a) (fun _ => μ)
  have h2 := contractionValue_neg P Φ D (ccC (seDiag f j)) (isOnePI_ccC h1PI).1.1 0
    (fun _ => p) (fun _ => p') (fun _ => p - p') (fun _ => a) (fun _ => b) (fun _ => μ)
  have h3 : Graded.contractionValue P Φ D (ccC (seDiag f j)) 0 (fun _ => p) (fun _ => p')
      (fun _ => p - p') (fun _ => a) (fun _ => b) (fun _ => μ) =
      clsVal P Φ D (seDiag (mirrorFam f) j.rev) 0 p p' μ a b := by
    refine (contractionValue_eq_ctLevel P Φ D _
      (fun x => Equiv.Perm.sameCycle_inv.2 (sameCycle_seDiag f j x)) 0 _ _ _ _ _ _).trans
      (Eq.trans ?_ (contractionValue_eq_ctLevel P Φ D _ (sameCycle_seDiag _ _) 0 _ _ _ _ _ _).symm)
    rw [ccC_seDiag f hf j]
    exact value_relabelK _ (by simp) (seDiag_props _ _).1 _ _ _ _ _
  have hk : (-fun _ : Fin 1 => p - p') = fun _ => p' - p := by funext _; simp
  simp only [ccIdx_ccIdx, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
    pow_one, ccSign_ccIdx] at h1 h2
  rw [hk, h3] at h2
  generalize clsVal P Φ D (seDiag (mirrorFam f) j.rev) 0 p p' μ a b = Y at h2 ⊢
  simp only [clsVal, Matrix.of_apply]
  linear_combination (Inv.sg a * Inv.sg b) * (h2.symm.trans h1) +
    Y * (Inv.sg b * Inv.sg b * Inv.sg_mul_self a + Inv.sg_mul_self b)

/-- **The mirror identity of the five diagrams of a family**, at fixed `ε`. -/
theorem famDiag_mirror {f : Fin 10} (hf : f = 1 ∨ f = 3 ∨ f = 4 ∨ f = 5) (p' p μ) :
    famDiag P Φ D f p' p μ = θ (famDiag P Φ D (mirrorFam f) p p' μ) := by
  simp only [famDiag, mirrorOp_sum, clsVal_mirror P Φ D hf]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun j => rfl

theorem diagVertex_mirror {f : Fin 10} (hf : f = 1 ∨ f = 3 ∨ f = 4 ∨ f = 5) (ε p' p μ) :
    diagVertex P Φ D f ε p' p μ = θ (diagVertex P Φ D (mirrorFam f) ε p p' μ) := by
  simp only [diagVertex, mirrorOp_smul, famDiag_mirror _ _ _ hf]

/-- **The link of a family from the link of its mirror family.** -/
theorem familyDiagLink_mirror (P₀ : Params) {f : Fin 10} (hf : f = 1 ∨ f = 3 ∨ f = 4 ∨ f = 5)
    {a : ℝ → ℝ → ℝ} (h : FamilyDiagLink P₀ (mirrorFam f) a) : FamilyDiagLink P₀ f a := by
  intro M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hmΛ hm2 D hD x hx
  obtain ⟨hc, hl⟩ := h M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hmΛ hm2 D hD x hx
  have hXY := diagVertex_mirror (RegLink.regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (RegLink.regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D hf
  refine ⟨covFamily_mirror hXY hc, hl.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with Q hQ
  exact (pauliAtCanonical_mirror hXY hc P₀.e hQ).symm

/-- **The link of f3f from the link of f3d**, with the same coefficient. -/
theorem familyDiagLink_f3f (P₀ : Params) {a : ℝ → ℝ → ℝ} (h : FamilyDiagLink P₀ 3 a) :
    FamilyDiagLink P₀ 5 a := familyDiagLink_mirror P₀ (f := 5) (by decide) h

/-- **The link of f3e from the link of f3b**, with the same coefficient. -/
theorem familyDiagLink_f3e (P₀ : Params) {a : ℝ → ℝ → ℝ} (h : FamilyDiagLink P₀ 1 a) :
    FamilyDiagLink P₀ 4 a := familyDiagLink_mirror P₀ (f := 4) (by decide) h

/-- A property of all families from the other eight and the two mirror steps. -/
theorem forall_of_eight {q : Fin 10 → Prop} (h : ∀ f, f ≠ 4 → f ≠ 5 → q f) (h4 : q 1 → q 4)
    (h5 : q 3 → q 5) (f) : q f := by
  by_cases e4 : f = 4
  · exact e4 ▸ h4 (h 1 (by decide) (by decide))
  by_cases e5 : f = 5
  · exact e5 ▸ h5 (h 3 (by decide) (by decide))
  exact h f e4 e5

/-- **The links of the ten families from those of the eight families other than f3e and f3f.** -/
theorem familyDiagLink_of_eight (P₀ : Params) {a : Fin 10 → ℝ → ℝ → ℝ}
    (h : ∀ f, f ≠ 4 → f ≠ 5 → FamilyDiagLink P₀ f (a f)) (h4 : a 4 = a 1) (h5 : a 5 = a 3) :
    ∀ f, FamilyDiagLink P₀ f (a f) :=
  forall_of_eight h (h4 ▸ familyDiagLink_f3e P₀) (h5 ▸ familyDiagLink_f3f P₀)

end Diagrams

end QED.ChainProof.SetEMirror

end
