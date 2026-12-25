/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetARegLim
public import QED.ChainProof.SetANestLGW
public import QED.ChainProof.SetANestLGU
public import QED.ChainProof.SetANestLFNested
public import QED.ChainProof.SetANestVB

/-!
# Set (a) at fixed regulators, for any loop flavours

The fixed-regulator link of the set (a) vertex, for arbitrary flavour data `Φ` whose masses are at
least the electron mass `m` and whose blocks satisfy the Pauli–Villars conditions (`LAAdm`). The
electron proof (`QED/ChainProof/SetAPauliLink.lean`, `SetANestedAtPauli.lean`,
`SetANestedAtVal.lean`, `SetACovLimit.lean`, `SetAPhotonReg.lean`) states these steps for the
electron block alone; the inputs used here hold for any flavours.

* `la_nestForm`: the vertex at `ε ∈ (0, 1]` is the one-loop vertex integral with the photon factor
  `Δ Π⁽⁴⁾_ε Δ`, with the vacuum polarization of all flavours.
* `la_exists_limit`, `la_covFamily`: the limits `ε → 0⁺` exist and are covariant.
* `laR Pol`: the photon function `Re Pol(K) K D(K)²` of a transverse form factor `Pol`.
* **`la_fixedLink`**: near `q² = 0⁺` the Pauli form factor is `laValue P Pol` up to `η`, where
  `laValue_eq` writes `laValue P Pol` as an integral over the photon variable.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open scoped Real
open QED.WickModel (Params IsOnePI)

namespace QED.TotalProof.LeptonA

open QED.OneLoop QED.TwoLoop.VPUnitNested QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.UnitVPLink QED.TwoLoop.LimitCovariance QED.TwoLoop.VPHalf
open QED.TwoLoop.VPHalfAtAssembly QED.TwoLoop.Bridge QED.TwoLoop.VPHalfAtLimit
open QED.TwoLoop.VPHalfAtGen QED.TwoLoop.Insertion
open QED.ChainProof QED.ChainProof.HCBB2 QED.ChainProof.HCSide
open QED.ChainProof.SetASpec QED.ChainProof.SetANest QED.ChainProof.SetANestedAt
open QED.ChainProof.SetACov QED.ChainProof.SetALink
open QED.Integration
open QED.GradedProof.RPi4 (IsPol)

variable {F : Type} [Fintype F] [DecidableEq F]

/-- Admissible data at fixed regulators: every loop mass is at least the electron mass `m`, the
open line has mass `m`, the blocks of `rep` satisfy the Pauli–Villars conditions, and `D` is
renormalized through order `e⁴`. -/
structure LAAdm (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (rep : F → F) :
    Prop where
  he : P.e ≠ 0
  hm : 0 < P.m
  hopen : Φ.mass Φ.openLine = P.m
  hmass : ∀ g, P.m ≤ Φ.mass g
  hmγ : 0 < P.mγ
  hmΛ : P.mγ < P.Λ
  hrep : ∀ f, rep (rep f) = rep f
  hPV₁ : ∀ b, rep b = b → ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f = 0
  hPV₂ : ∀ b, rep b = b →
    ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f * Φ.mass f ^ 2 = 0
  hR : Graded.IsRenormalizedThrough P Φ D rep 2

/-- The set (a) vertex at `ε`. -/
noncomputable abbrev laV (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (ε : ℝ)
    (p' p : Fin 4 → ℝ) (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Graded.familyVertex { P with ε := ε } Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetA C) 7 p' p μ

/-- The fourth-order vacuum polarization at `ε`, of all flavours. -/
noncomputable abbrev laVP (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (ε : ℝ) : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℂ :=
  fun ℓ a b => Graded.vacuumPolarizationPart { P with ε := ε } Φ D 2 ℓ a b

/-- The `ε → 0⁺` limits of the set (a) vertex. -/
abbrev laLim (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (p' p : Fin 4 → ℝ)
    (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  Graded.IsFamilyVertexLimit P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetA C) 7 p' p V

variable {P : Params} {Φ : Lepton.Flavors F} {D : Graded.Counterterms F} {rep : F → F}

theorem LAAdm.hΛ (hA : LAAdm P Φ D rep) : 0 < P.Λ := hA.hmγ.trans hA.hmΛ

/-- The common lower bound of all masses. -/
noncomputable abbrev laLo (P : Params) : ℝ := min P.m (min P.mγ P.Λ)

theorem LAAdm.lo_pos (hA : LAAdm P Φ D rep) : 0 < laLo P :=
  lt_min hA.hm (lt_min hA.hmγ hA.hΛ)

theorem laLo_le_mγ : laLo P ≤ P.mγ := (min_le_right _ _).trans (min_le_left _ _)

theorem laLo_le_Λ : laLo P ≤ P.Λ := (min_le_right _ _).trans (min_le_right _ _)

theorem laLo_le_saMs4 (i : Fin 4) : laLo P ≤ saMs4 P.mγ P.Λ i := by
  have h1 : laLo P ≤ P.mγ := laLo_le_mγ
  have h2 : laLo P ≤ P.Λ := laLo_le_Λ
  fin_cases i <;> simp only [saMs4] <;> first | exact h1 | exact h2

/-! ### The nested form and the spectral list -/

/-- **The nested form at fixed `ε`**, with the vacuum polarization of all flavours. -/
theorem la_nestForm (hA : LAAdm P Φ D rep) {p' p : Fin 4 → ℝ} (hpq : IsPairQ P.m p' p) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (μ i j : Fin 4) :
    EFInt (nestInt P.e P.m P.mγ P.Λ ε p' p (laVP P Φ D ε) μ i j) ∧
      laV P Φ D ε p' p μ i j = (1 / I) *
        energyFirstIntegral (nestInt P.e P.m P.mγ P.Λ ε p' p (laVP P Φ D ε) μ i j) := by
  have hD := QED.GradedProof.RPi4.hD_of_renormalized _ _ _ hA.hR
  have hH : IntHypA { P with ε := ε } Φ D rep := ⟨hε, hA.hrep, hA.hPV₁, hA.hPV₂, hD⟩
  obtain ⟨hp', hp, hp0', hp0, -⟩ := hpq
  obtain ⟨XVA, XVB, XVC, hVA, hVB, hVC, hV⟩ :=
    loopNested_vertexType _ Φ D rep hH hA.hm hA.hmass p' p
  have hsum := hsum_of_groups { P with ε := ε } Φ D rep P.m hA.hm hA.hmass hA.hmγ hA.hΛ hA.hrep
    hA.hPV₁ hA.hPV₂ hD hε hε1 XVA XVB XVC _ _ _ _ hV
    (fun ℓ a b => gauge_group_sum _ Φ D ℓ a b) (fun ℓ a b => fermion_group_sum _ Φ D ℓ a b)
  have h := familyVertex_setA_eq_nested { P with ε := ε } Φ D hε (by rw [hA.hopen]; exact hA.hm)
    hA.hmγ hA.hmΛ.le (by rw [hA.hopen]; exact hp') (by rw [hA.hopen]; exact hp) hp0' hp0
    XVA XVB XVC _ _ _ _ hVA hVB hVC (loopNested_repGW _ Φ D rep hH hA.hm hA.hmass p' p)
    (loopNested_repGU _ Φ D rep hH hA.hm hA.hmass p' p)
    (loopNested_repFA _ Φ D rep hH hA.hm hA.hmass p' p)
    (loopNested_repFB _ Φ D rep hH hA.hm hA.hmass p' p) hsum μ i j
  rw [hA.hopen] at h
  exact h

/-- A spectral list of the vacuum polarization at every `ε ∈ (0, 1]`. -/
def LASpec (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (L : List (ℂ × SAOuterTerm)) : Prop :=
  (∀ q ∈ L, q.2.Good (laLo P)) ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k a b,
    Graded.vacuumPolarizationPart { P with ε := ε } Φ D 2 k a b = saOuterTensor L ε k a b

theorem la_exists_spec (hA : LAAdm P Φ D rep) : ∃ L, LASpec P Φ D L :=
  setASpecU_vacuumPolarizationPart_two P Φ D rep P.m hA.hm hA.hmass hA.hmγ hA.hΛ hA.hrep
    hA.hPV₁ hA.hPV₂ (QED.GradedProof.RPi4.hD_of_renormalized _ _ _ hA.hR)

theorem LASpec.vp_eq {L : List (ℂ × SAOuterTerm)} (hL : LASpec P Φ D L) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) : laVP P Φ D ε = fun k a b => saOuterTensor L ε k a b :=
  funext fun k => funext fun a => funext fun b => hL.2 ε hε hε1 k a b

/-! ### The limits `ε → 0⁺` -/

/-- **The limits `ε → 0⁺` of the set (a) vertex exist.** -/
theorem la_exists_limit (hA : LAAdm P Φ D rep) {p' p : Fin 4 → ℝ} (hpq : IsPairQ P.m p' p) :
    ∃ V, laLim P Φ D p' p V := by
  obtain ⟨hp', hp, hp0', hp0, -⟩ := id hpq
  obtain ⟨L, hL⟩ := la_exists_spec hA
  refine isFamilyVertexLimit_of_outerSpec P Φ D _ 7 hA.hm hp' hp hp0' hp0
    ⟨laLo P, laLo P, 2, saMs4 P.mγ P.Λ, hA.lo_pos, le_rfl, laLo_le_saMs4, fun μ a b => ?_⟩
  obtain ⟨s, c, τ, hτ, hval⟩ := (saOuterForm_list hA.hm hA.lo_pos le_rfl laLo_le_mγ laLo_le_Λ
    hp' hp hp0' hp0 P.e L hL.1 μ a b).exists_finset
  refine ⟨s, fun i => (1 / I) * c i, τ, hτ, fun ε hε hε1 => ?_⟩
  obtain ⟨-, he⟩ := la_nestForm hA hpq hε hε1 μ a b
  rw [hL.vp_eq hε hε1] at he
  refine he.trans ?_
  have e2 : energyFirstIntegral (nestInt P.e P.m P.mγ P.Λ ε p' p
      (fun k a b => saOuterTensor L ε k a b) μ a b) =
      ∑ i ∈ s, c i * (τ i).val P.m (saMs4 P.mγ P.Λ) p' p ε := (hval ε hε hε1).2
  rw [e2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Every limit is the explicit limit matrix** of the spectral list. -/
theorem laLim_eq (hA : LAAdm P Φ D rep) {Lt : List (ℂ × SAOuterTerm)} (hL : LASpec P Φ D Lt)
    {p' p : Fin 4 → ℝ} (hpq : IsPairQ P.m p' p) {V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hV : laLim P Φ D p' p V) : V = setALimMat P.e P.m P.mγ P.Λ Lt p' p := by
  obtain ⟨hp', hp, hp0', hp0, -⟩ := id hpq
  funext μ
  ext a b
  refine tendsto_nhds_unique (hV μ a b) ?_
  have hval : setALimMat P.e P.m P.mγ P.Λ Lt p' p μ a b = (1 / I) * (Lt.map fun q => q.1 *
      ((q.2.pieces P.e P.m P.mγ P.Λ p' p μ a b).map fun r =>
        r.1 * r.2.lim P.m (saMs4 P.mγ P.Λ) p' p).sum).sum := by
    simp only [setALimMat, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, list_sum_apply,
      setATermLim_apply]
  rw [hval]
  have hP := fun q (hq : q ∈ Lt) =>
    SAOuterTerm.pieces_hyp (hL.1 q hq) P.e P.m P.mγ P.Λ p' p μ a b
  have hT := tendsto_list_sum' Lt (l := 𝓝[>] (0 : ℝ))
    (f := fun q ε => q.1 * ((q.2.pieces P.e P.m P.mγ P.Λ p' p μ a b).map fun r =>
      r.1 * r.2.val P.m (saMs4 P.mγ P.Λ) p' p ε).sum)
    (a := fun q => q.1 * ((q.2.pieces P.e P.m P.mγ P.Λ p' p μ a b).map fun r =>
      r.1 * r.2.lim P.m (saMs4 P.mγ P.Λ) p' p).sum)
    fun q hq => (tendsto_list_sum' _ fun r hr => (SALimTerm.tendsto hA.hm hA.lo_pos le_rfl hp' hp
      hp0' hp0 laLo_le_saMs4 (hP q hq r hr)).const_mul r.1).const_mul q.1
  refine (hT.const_mul (1 / I)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  obtain ⟨-, he⟩ := la_nestForm hA hpq hε.1 hε.2 μ a b
  refine Eq.trans ?_ he.symm
  congr 1
  have e1 : nestInt P.e P.m P.mγ P.Λ ε p' p (laVP P Φ D ε) μ a b = fun ℓ =>
      (Lt.map fun q => q.1 * q.2.outer P.e P.m P.mγ P.Λ p' p μ a b ε ℓ).sum := by
    funext ℓ
    rw [hL.vp_eq hε.1 hε.2]
    exact saOuterList_eq P.e P.m P.mγ P.Λ p' p μ a b Lt ε ℓ
  have hO : ∀ q ∈ Lt, EFInt (q.2.outer P.e P.m P.mγ P.Λ p' p μ a b ε) ∧
      energyFirstIntegral (q.2.outer P.e P.m P.mγ P.Λ p' p μ a b ε) =
        ((q.2.pieces P.e P.m P.mγ P.Λ p' p μ a b).map fun r =>
          r.1 * r.2.val P.m (saMs4 P.mγ P.Λ) p' p ε).sum := by
    intro q hq
    have e2 : q.2.outer P.e P.m P.mγ P.Λ p' p μ a b ε = fun ℓ =>
        ((q.2.pieces P.e P.m P.mγ P.Λ p' p μ a b).map fun r => r.1 * saLimTermInt r.2.N P.m r.2.j
          (saMs4 P.mγ P.Λ) r.2.r r.2.A r.2.ξ (r.2.w ε) ε p' p ℓ).sum :=
      funext fun ℓ => SAOuterTerm.outer_eq _ _ _ _ _ _ _ _ _ _ hε.1 ℓ
    have hI : ∀ r ∈ q.2.pieces P.e P.m P.mγ P.Λ p' p μ a b, EFInt fun ℓ =>
        r.1 * saLimTermInt r.2.N P.m r.2.j (saMs4 P.mγ P.Λ) r.2.r r.2.A r.2.ξ (r.2.w ε) ε p' p ℓ :=
      fun r hr => (SALimTerm.efInt_val hA.hm hA.lo_pos le_rfl hp' hp hp0' hp0 laLo_le_saMs4
        (hP q hq r hr) hε.1 hε.2).const_mul r.1
    rw [e2]
    refine ⟨?_, ?_⟩
    · rw [← e2]
      obtain ⟨l, -, hf⟩ := SAOuterTerm.outerForm hA.hm hA.lo_pos le_rfl laLo_le_mγ laLo_le_Λ
        hp' hp hp0' hp0 P.e (hL.1 q hq) μ a b
      exact (hf ε hε.1 hε.2).1
    · rw [efi_list_sum _ _ hI]
      exact congrArg List.sum (List.map_congr_left fun r _ => by
        rw [efi_const_mul]; rfl)
  rw [e1, efi_list_sum Lt _ fun q hq => (hO q hq).1.const_mul q.1]
  exact congrArg List.sum (List.map_congr_left fun q hq => by rw [efi_const_mul, (hO q hq).2])

/-- **The set (a) limits form a covariant family.** -/
theorem la_covFamily (hA : LAAdm P Φ D rep) : CovFamily P.m (laLim P Φ D) where
  pos := hA.hm
  exists' := fun _ _ hpq => la_exists_limit hA hpq
  unique := by
    intro p' p _ V W hV hW
    funext μ
    ext i j
    exact tendsto_nhds_unique (hV μ i j) (hW μ i j)
  cov := by
    intro L S T h p' p hpq h0 h1 V W hV hW
    obtain ⟨Lt, hLt⟩ := la_exists_spec hA
    obtain ⟨hp', hp, hp0', hp0, hq⟩ := id hpq
    have hpqL : IsPairQ P.m (L *ᵥ p') (L *ᵥ p) := by
      refine ⟨by rw [h.dot_mulVec]; exact hp', by rw [h.dot_mulVec]; exact hp, h0, h1, ?_⟩
      rw [← Matrix.mulVec_sub, h.dot_mulVec]
      exact hq
    rw [laLim_eq hA hLt hpq hV, laLim_eq hA hLt hpqL hW]
    exact covRel_setALimMat hA.hm hA.hmγ hA.hΛ h hpq h0 h1 hLt.1

/-- The mirror identity passes to the limits. -/
theorem la_isMirrorRel (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (m : ℝ) :
    QED.ChainProof.IsMirrorRel m (laLim P Φ D) := by
  intro p' p _ V W hV hW μ
  refine chargeConj_lim_eq_of_eventually (hV μ) (hW μ) (Eventually.of_forall fun ε => ?_)
  exact SetAMirror.chargeConj_familyVertex_setA { P with ε := ε } Φ D p' p μ

/-! ### The Pauli numerator of the limits -/

theorem la_pauliNum_eq (hA : LAAdm P Φ D rep) {L : List (ℂ × SAOuterTerm)} (hL : LASpec P Φ D L)
    {p' p : Fin 4 → ℝ} (hpq : IsPairQ P.m p' p) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    pauliNum P.m p' p (laV P Φ D ε p' p) = (1 / I) *
      (L.map fun q => q.1 * (termCoef P.mγ P.Λ q.2 *
        (pauliTerm P.e P.m p' p q.2).val P.m (saMs4 P.mγ P.Λ) p' p ε)).sum := by
  obtain ⟨hp', hp, hp0', hp0, hq⟩ := id hpq
  have hent := fun (j : Idx) => la_nestForm hA hpq hε hε1 j.1 j.2.1 j.2.2
  rw [pauliNum_eq_sum_idx]
  have e1 : ∀ j : Idx, pauliWt P.m p' p j.1 j.2.1 j.2.2 *
      laV P Φ D ε p' p j.1 j.2.1 j.2.2 = (1 / I) * energyFirstIntegral
        (fun ℓ => pauliWt P.m p' p j.1 j.2.1 j.2.2 * nestInt P.e P.m P.mγ P.Λ ε p' p
          (laVP P Φ D ε) j.1 j.2.1 j.2.2 ℓ) := by
    intro j
    rw [(hent j).2, efi_const_mul]
    ring
  simp only [e1, ← Finset.mul_sum]
  congr 1
  rw [← efi_sum _ fun j _ => (hent j).1.const_mul _]
  have e2 : (fun ℓ => ∑ j : Idx, pauliWt P.m p' p j.1 j.2.1 j.2.2 *
      nestInt P.e P.m P.mγ P.Λ ε p' p (laVP P Φ D ε) j.1 j.2.1 j.2.2 ℓ) =
      fun ℓ => (L.map fun q => q.1 * termPauli P.e P.m P.mγ P.Λ p' p q.2 ε ℓ).sum := by
    funext ℓ
    rw [← pauliNum_nestPhoton_list P.mγ P.Λ hA.hm.ne' hp' hp hq hε L ℓ, pauliNum_eq_sum_idx,
      hL.vp_eq hε hε1]
    rfl
  have hI : ∀ q ∈ L, EFInt fun ℓ => q.1 * termPauli P.e P.m P.mγ P.Λ p' p q.2 ε ℓ :=
    fun q hq => ((SALimTerm.efInt_val hA.hm hA.lo_pos le_rfl hp' hp hp0' hp0 laLo_le_saMs4
      (pauliTerm_hyp (hL.1 q hq)) hε hε1).const_mul (termCoef P.mγ P.Λ q.2)).const_mul q.1
  rw [e2, efi_list_sum L (fun q ℓ => q.1 * termPauli P.e P.m P.mγ P.Λ p' p q.2 ε ℓ) hI]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  simp only [termPauli, efi_const_mul, SALimTerm.val, pauliTerm, SAOuterTerm.engine]

/-- The Pauli numerator of every limit, from the spectral list. -/
theorem la_pauliNum_lim (hA : LAAdm P Φ D rep) {L : List (ℂ × SAOuterTerm)}
    (hL : LASpec P Φ D L) {p' p : Fin 4 → ℝ} (hpq : IsPairQ P.m p' p)
    {V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hV : laLim P Φ D p' p V) :
    pauliNum P.m p' p V = (1 / I) * setAPauliLim P.e P.m P.mγ P.Λ L p' p := by
  obtain ⟨hp', hp, hp0', hp0, -⟩ := id hpq
  have hT : Tendsto (fun ε => pauliNum P.m p' p (laV P Φ D ε p' p))
      (𝓝[>] 0) (𝓝 (pauliNum P.m p' p V)) := by
    simp only [pauliNum_eq_sum_idx]
    exact tendsto_finsetSum _ fun j _ => (hV j.1 j.2.1 j.2.2).const_mul _
  have hT2 := (tendsto_list_sum' L (l := 𝓝[>] (0 : ℝ))
    (f := fun q ε => q.1 * (termCoef P.mγ P.Λ q.2 *
      (pauliTerm P.e P.m p' p q.2).val P.m (saMs4 P.mγ P.Λ) p' p ε))
    (a := fun q => q.1 * (termCoef P.mγ P.Λ q.2 *
      (pauliTerm P.e P.m p' p q.2).lim P.m (saMs4 P.mγ P.Λ) p' p))
    fun q hq => ((SALimTerm.tendsto hA.hm hA.lo_pos le_rfl hp' hp hp0' hp0 laLo_le_saMs4
      (pauliTerm_hyp (hL.1 q hq))).const_mul _).const_mul _).const_mul (1 / I)
  refine tendsto_nhds_unique hT (hT2.congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  exact (la_pauliNum_eq hA hL hpq hε.1 hε.2).symm

/-! ### The photon function -/

/-- **The photon function** of a form factor `Pol`: `Re Pol(K) K D(K)²` for `K > 0`. -/
noncomputable def laR (Pol : ℝ → ℂ) (mγ Λ K : ℝ) : ℝ :=
  if 0 < K then (Pol K).re * K * photonD mγ Λ K ^ 2 else 0

/-- The `g` part of the spectral list is `K Pol(K)`. -/
theorem la_piG_eq (hA : LAAdm P Φ D rep) {L : List (ℂ × SAOuterTerm)} (hL : LASpec P Φ D L)
    {Pol : ℝ → ℂ} (hPol : IsPol P Φ D (4 * P.m ^ 2) Pol) {K : ℝ} (hK : 0 < K) :
    piG L K = Pol K * K := by
  have hm := hA.hm
  have hk : -(4 * P.m ^ 2) < Minkowski.dot (spVec K) (spVec K) := by
    rw [dot_spVec hK.le]; nlinarith
  have hT : Tendsto (fun ε => saOuterTensor L ε (spVec K) 2 2) (𝓝[>] 0)
      (𝓝 (Pol (Minkowski.dot (spVec K) (spVec K)) *
        ((Minkowski.dot (spVec K) (spVec K) * Minkowski.metric 2 2 -
          spVec K 2 * spVec K 2 : ℝ) : ℂ))) := by
    refine (hPol (spVec K) hk 2 2).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    exact hL.2 ε hε.1 hε.2 _ 2 2
  have hg := piG_eq_of_tendsto hA.lo_pos hL.1 hK.le hT
  rwa [dot_spVec hK.le] at hg

theorem la_piG_mul_photonD (hA : LAAdm P Φ D rep) {L : List (ℂ × SAOuterTerm)}
    (hL : LASpec P Φ D L) {Pol : ℝ → ℂ} (hPol : IsPol P Φ D (4 * P.m ^ 2) Pol) {K : ℝ}
    (hK : 0 < K) :
    piG L K * ((photonD P.mγ P.Λ K ^ 2 : ℝ) : ℂ) = ((laR Pol P.mγ P.Λ K : ℝ) : ℂ) := by
  have hm := hA.hm
  have hre := pol_im_eq_zero P Φ D rep P.m hA.hm hA.hmass hA.hmγ hA.hΛ hA.hrep hA.hPV₁ hA.hPV₂
    (QED.GradedProof.RPi4.hD_of_renormalized _ _ _ hA.hR) hPol (s := K) (by nlinarith)
  have hP : Pol K = ((Pol K).re : ℂ) := Complex.ext rfl (by simpa using hre)
  rw [la_piG_eq hA hL hPol hK, hP]
  simp only [laR, hK, ↓reduceIte]
  push_cast
  ring

/-- **Regularity of the photon function**: measurable, continuous on `(0, ∞)`, bounded on
`[0, ∞)`. -/
theorem laR_reg (hA : LAAdm P Φ D rep) {Pol : ℝ → ℂ} (hPol : IsPol P Φ D (4 * P.m ^ 2) Pol) :
    Measurable (laR Pol P.mγ P.Λ) ∧ ContinuousOn (laR Pol P.mγ P.Λ) (Ioi 0) ∧
      ∃ C : ℝ, ∀ t, 0 ≤ t → |laR Pol P.mγ P.Λ t| ≤ C := by
  obtain ⟨L, hL⟩ := la_exists_spec hA
  set f : ℝ → ℝ := fun t => (piG L t).re * photonD P.mγ P.Λ t ^ 2
  have hf : ∀ t, 0 < t → laR Pol P.mγ P.Λ t = f t := by
    intro t ht
    simp only [laR, ht, ↓reduceIte, f]
    rw [la_piG_eq hA hL hPol ht, Complex.re_mul_ofReal]
  have hc : ContinuousOn f (Ioi 0) :=
    (Complex.continuous_re.comp_continuousOn
      ((continuousOn_piG hA.lo_pos hL.1).mono Ioi_subset_Ici_self)).mul
      ((continuousOn_photonD hA.hmγ hA.hmΛ).pow 2)
  have hR : laR Pol P.mγ P.Λ = (Ioi (0 : ℝ)).piecewise f 0 := by
    funext t
    by_cases ht : 0 < t
    · rw [hf t ht, Set.piecewise_eq_of_mem _ _ _ (show t ∈ Ioi (0 : ℝ) from ht)]
    · rw [Set.piecewise_eq_of_notMem _ _ _ (show t ∉ Ioi (0 : ℝ) from ht)]
      simp [laR, ht]
  refine ⟨?_, hc.congr fun t ht => hf t ht, ?_⟩
  · rw [hR]
    exact hc.measurable_piecewise continuousOn_const measurableSet_Ioi
  · obtain ⟨C, hC⟩ := exists_norm_piG_mul_le hA.lo_pos hA.hmγ hA.hmΛ L hL.1
    refine ⟨max C 0, fun t ht => ?_⟩
    rcases ht.lt_or_eq with ht | rfl
    · rw [hf t ht, abs_mul, abs_of_nonneg (sq_nonneg (photonD P.mγ P.Λ t))]
      exact ((mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (sq_nonneg _)).trans
        (hC t ht.le)).trans (le_max_left _ _)
    · simp [laR]

/-! ### The nested value and the fixed link -/

/-- **The nested value at fixed `q² = Q > 0`** of every limit at the canonical pair. -/
theorem la_nestedAt (hA : LAAdm P Φ D rep) {Pol : ℝ → ℂ}
    (hPol : IsPol P Φ D (4 * P.m ^ 2) Pol) {Q : ℝ} (hQ : 0 < Q)
    {V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hV : laLim P Φ D (boostMomentum P.m Q) (restMomentum P.m) V) :
    formFactorProj₂ P.e P.m (boostMomentum P.m Q) (restMomentum P.m) V =
      ((P.e ^ 2 * HCValue.outerAt P.m Q (laR Pol P.mγ P.Λ) : ℝ) : ℂ) := by
  have hm := hA.hm
  have hpq := HCValue.isPairQ_canonical' hm hQ
  have hqQ := dot_boostMomentum_sub_restMomentum (m := P.m) hm hQ.le
  obtain ⟨L, hL⟩ := la_exists_spec hA
  set p' := boostMomentum P.m Q
  set p := restMomentum P.m
  obtain ⟨hp', hp, hp0', hp0, hq⟩ := id hpq
  set s := Minkowski.dot (p' - p) (p' - p)
  have h1 := la_pauliNum_lim hA hL hpq hV
  rw [setAPauliLim_eq hm hp' hp hp0' hp0 hq hA.lo_pos hA.hmγ hA.hΛ hL.1] at h1
  have hint : ∫ z, ((2 * z.2 ^ 2 * P.m ^ 2 * photonD P.mγ P.Λ (vpK P.m s z) ^ 2 : ℝ) : ℂ) *
      piG L (vpK P.m s z) ∂feynmanMeasure =
      ((∫ z, 2 * (z.2 ^ 2 * P.m ^ 2 * laR Pol P.mγ P.Λ (vpK P.m s z)) ∂feynmanMeasure :
        ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_feynmanMeasure_ne_one.mono fun z hz => ?_)
    obtain ⟨hz, hz1⟩ := hz
    have hK : 0 < vpK P.m s z := HCValue.vpK_pos hm.ne' hq.le
      ⟨hz.1, hz.2.1, lt_of_le_of_ne hz.2.2 hz1⟩
    have e1 := la_piG_mul_photonD hA hL hPol hK
    push_cast at e1 ⊢
    linear_combination (2 * (z.2 : ℂ) ^ 2 * (P.m : ℂ) ^ 2) * e1
  rw [hint] at h1
  have h2 := formFactorProj₂_of_pauliNum hA.he hm hq (rfl : s = s) (Y := V)
    (R := laR Pol P.mγ P.Λ) (by rw [h1]; push_cast; ring)
  rw [h2, show s = Q from hqQ]

/-- **The fixed-regulator value** `64π⁶ e² outerAt m 0 R / e⁶` of set (a). -/
noncomputable def laValue (P : Params) (Pol : ℝ → ℂ) : ℝ :=
  64 * π ^ 6 * (P.e ^ 2 * HCValue.outerAt P.m 0 (laR Pol P.mγ P.Λ)) / P.e ^ 6

/-- **The fixed-regulator value as an integral over the photon variable.** -/
theorem laValue_eq (he : P.e ≠ 0) (Pol : ℝ → ℂ) :
    laValue P Pol = ∫ y in (0 : ℝ)..1, 16 * π ^ 4 * P.m ^ 2 / P.e ^ 4 *
      (y ^ 2 * laR Pol P.mγ P.Λ (P.m ^ 2 * photonVar y)) := by
  rw [intervalIntegral.integral_const_mul]
  unfold laValue
  rw [HCValue.outerAt_zero]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **The fixed-regulator link of set (a), for any flavours**: near `q² = 0⁺` the limits exist,
have form-factor pairs, and `64π⁶ F₂/e⁶` is within `η` of `laValue P Pol`. -/
theorem la_fixedLink (hA : LAAdm P Φ D rep) {Pol : ℝ → ℂ}
    (hPol : IsPol P Φ D (4 * P.m ^ 2) Pol) {η : ℝ} (hη : 0 < η) :
    ∃ q₀ > 0, ∀ p' p, IsPairQ P.m p' p → Minkowski.dot (p' - p) (p' - p) < q₀ →
      (∃ V, laLim P Φ D p' p V) ∧ ∀ V, laLim P Φ D p' p V →
        (∃ F : ℂ × ℂ, IsFormFactorPair P.e P.m p' p V F) ∧
        ∀ F : ℂ × ℂ, IsFormFactorPair P.e P.m p' p V F →
          ‖64 * (π : ℂ) ^ 6 * F.2 / (P.e : ℂ) ^ 6 - ((laValue P Pol : ℝ) : ℂ)‖ < η := by
  have H := la_covFamily hA
  have hMir := fun p' p hpq V hV =>
    H.isMirrorSymmetric_of_mirrorRel (la_isMirrorRel P Φ D P.m) (p' := p') (p := p) hpq
      (V := V) hV
  obtain ⟨hRm, hRc, C, hRb⟩ := laR_reg hA hPol
  have hN : ∀ᶠ Q in 𝓝[>] (0 : ℝ), ∀ V, laLim P Φ D (boostMomentum P.m Q) (restMomentum P.m) V →
      formFactorProj₂ P.e P.m (boostMomentum P.m Q) (restMomentum P.m) V =
        ((P.e ^ 2 * HCValue.outerAt P.m Q (laR Pol P.mγ P.Λ) : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with Q (hQ : 0 < Q) V hV
    exact la_nestedAt hA hPol hQ hV
  have hb := H.tendsto_pauliAtCanonical_of_nested P.e (P.e ^ 2) hRm hRc hRb hN
  obtain ⟨q₀, hq₀, hall⟩ := H.formFactor_pauli_of_tendsto hMir hA.he hb η hη
  refine ⟨q₀, hq₀, fun p' p hpq hqq => ⟨la_exists_limit hA hpq, fun V hV => ?_⟩⟩
  obtain ⟨hex, hbd⟩ := hall p' p hpq hqq V hV
  refine ⟨hex, fun F hF => ?_⟩
  have e1 : ((laValue P Pol : ℝ) : ℂ) = 64 * (π : ℂ) ^ 6 *
      ((P.e ^ 2 * HCValue.outerAt P.m 0 (laR Pol P.mγ P.Λ) : ℝ) : ℂ) / (P.e : ℂ) ^ 6 := by
    unfold laValue
    push_cast
    ring
  rw [e1]
  exact hbd F hF

end QED.TotalProof.LeptonA

end
