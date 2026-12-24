/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEFixedFamily
public import QED.ChainProof.SetCLimCtD
public import QED.TwoLoop.ReflCovarianceClasses

/-!
# Limits and covariance of the set (e) counterterm graphs known from two loops

For any parameters `P` with `m_γ, Λ > 0`, flavours `Φ` with positive open-line mass and counterterms
`D` (no renormalization condition), the entrywise `ε → 0⁺` limits of the following graded values
form a covariant family (`CovFamily`). No split of the level-`1` data is involved.

* `covFamily_seTwoG`: the 30 two-loop graphs with a level-`0` `gaugeCt`. The value is `δ₁` times
  that of the two-loop class `SetESplit.innerRep s j`.
* `covFamily_seOneGF`: the 6 one-loop graphs with a level-`0` `gaugeCt` and `fermionCt`. The value
  is `δ₁` times that of the class of the `fermionCt` alone.
* `covFamily_seOneGG`: the 3 one-loop graphs with two level-`0` `gaugeCt`, `δ₁²` times the one-loop
  vertex.
* `covFamily_sVal`: the 5 level-`1` graphs, at any level-`1` data, in particular at the shares of a
  family.
* **`covFamily_famVertex_of_parts`**: hence the vertex of a family is a covariant family if its five
  diagrams are, and its graphs with only `fermionCt` counterterms (`seTwoF`, `seOneFF`). The
  families a, c, d, f and i have no such graph (`covFamily_famVertex_of_diag`).
-/

@[expose] public section

open Complex Matrix Filter Topology
open QED.WickModel (Params Contraction IsOnePI VerticesConnected loopCount contractionValue₂)

namespace QED.ChainProof.SetEFixed

open QED.TwoLoop.LimitCovariance QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.ChainProof.SetEEnum QED.ChainProof.SetCPauli QED.ChainProof.SetESplit
open QED.ChainProof.SetCLink (ctParamsLevel)

/-- The value (T₁₀) of a contraction as a vertex. -/
noncomputable def cv₂ (Q : Params) {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) :
    VertexFun := fun p' p μ =>
  Matrix.of fun i j => contractionValue₂ Q C (fun _ => p') (fun _ => p) (fun _ => p' - p)
    (fun _ => i) (fun _ => j) (fun _ => μ)

/-! ### The two-loop classes -/

section Classes

variable (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ)

include hm hmγ hΛ in
/-- The six open-line classes with five `gauge` vertices are covariant families. -/
theorem covFamily_class {c : Class5} (hc : c ∈ QED.TwoLoop.ClassIntegrable.openClasses) :
    CovFamily Q.m (EntryLim fun ε => cv₂ { Q with ε := ε } c.rep) := by
  have hlim : ∀ p' p, IsPairQ Q.m p' p →
      EntryLim (fun ε => cv₂ { Q with ε := ε } c.rep) p' p (classLimitV c Q p p') := by
    intro p' p hpq μ i j
    obtain ⟨_, -, -, h⟩ := QED.TwoLoop.ClassLimit.tendsto_contractionValue₂_open hc Q hm hmγ hΛ
      (pOut := fun _ => p') (pIn := fun _ => p) (kIn := fun _ => p' - p) (by simp) hpq.2.1 hpq.1
      hpq.2.2.2.2.le (fun _ => i) (fun _ => j) (fun _ => μ)
    exact tendsto_nhds_limUnder ⟨_, h⟩
  refine covFamily_entryLim hm (fun p' p hpq => ⟨_, hlim p' p hpq⟩)
    fun L S T h p' p hpq h0 h1 V W hV hW μ => ?_
  rw [hV.unique (hlim p' p hpq), hW.unique (hlim _ _ (isPairQ_map h hpq h0 h1))]
  exact QED.TwoLoop.ReflCovariance.classLimitV_map hc Q hm hmγ hΛ h hpq.2.1 hpq.1 hpq.2.2.2.2.le μ

include hm hmγ hΛ in
/-- The order-`e⁵` counterterm classes are covariant families. -/
theorem covFamily_ctClass (c : CtClass) :
    CovFamily Q.m (EntryLim fun ε => cv₂ { Q with ε := ε } c.rep) := by
  have hlim : ∀ p' p, IsPairQ Q.m p' p →
      EntryLim (fun ε => cv₂ { Q with ε := ε } c.rep) p' p (ctLimitV c Q p p') :=
    fun p' p hpq μ i j => tendsto_ctLimitV c Q hm hmγ hΛ hpq.1 hpq.2.1 hpq.2.2.1 hpq.2.2.2.1
      hpq.2.2.2.2.le μ i j
  refine covFamily_entryLim hm (fun p' p hpq => ⟨_, hlim p' p hpq⟩)
    fun L S T h p' p hpq h0 h1 V W hV hW μ => ?_
  rw [hV.unique (hlim p' p hpq), hW.unique (hlim _ _ (isPairQ_map h hpq h0 h1))]
  exact QED.TwoLoop.PauliZero.ctLimitV_map c Q hm hmγ hΛ h hpq.2.1 hpq.1 hpq.2.2.2.1 hpq.2.2.1
    h1 h0 hpq.2.2.2.2.le μ

end Classes

/-! ### Replacing `gaugeCt` by `gauge` -/

section Kind

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind}

/-- The value of an open-line contraction whose kind change is a relabelling of `R`. -/
theorem cv₂_toGK (Q : Params) {C : Contraction 1 1 κ}
    (hcyc : ∀ x, Equiv.Perm.SameCycle C.1.1 x (.inl 0)) (hC : IsOnePI C)
    {R : Contraction 1 1 κ'} (hR : IsOnePI R) (π : Equiv.Perm (Fin N))
    (hκ : ∀ t, gKinds κ (π t) = κ' t) (hG : toGK C = relabelK π hκ R)
    (hL : loopCount C = loopCount R) : cv₂ Q C = ctWK Q.δ₁ κ • cv₂ Q R := by
  funext p' p μ
  ext i j
  have hmom : (fun _ : Fin 1 => p') 0 = (fun _ : Fin 1 => p) 0 + (fun _ : Fin 1 => p' - p) 0 := by
    simp
  have hV' : VerticesConnected (toGK C) := by
    rw [hG]
    exact (verticesConnected_relabelK_iff π hκ R).mpr hR.2.1
  have hL' : loopCount (toGK C) = loopCount C := by
    rw [hG, loopCount_relabelK π hκ R hR.2.1, hL]
  have hsum : ∑ v, QED.WickModel.externalMomentum C (fun _ => p') (fun _ => p)
      (fun _ => p' - p) v = 0 := by
    rw [QED.TwoLoop.Relabel.sum_externalMomentum hC.1]
    simp
  simp only [cv₂, Pi.smul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [contractionValue₂_toGK Q hcyc hC.2.1 hV' hL' hsum, hG, value_relabelK Q hmom hR]

/-- The value of an open-line contraction of `gauge` vertices does not read `δ₁`. -/
theorem cv₂_gauge_congr (Q : Params) (δ : ℝ) (C : Contraction 1 1 κ) (hκ : ∀ t, κ t = .gauge)
    (hcyc : ∀ x, Equiv.Perm.SameCycle C.1.1 x (.inl 0)) : cv₂ Q C = cv₂ { Q with δ₁ := δ } C := by
  funext p' p μ
  ext i j
  simp only [cv₂, Matrix.of_apply, contractionValue₂,
    QED.TwoLoop.Insertion.regulatedAmplitude₂_eq_zeroFlavoring _ hcyc,
    QED.WickModel.contractionAmplitude₂]
  congr 1
  funext ℓ
  congr 1
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  congr 3
  exact Finset.prod_congr rfl fun t _ =>
    QED.GradedProof.vertexFactor_of_gauge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t (hκ t)

end Kind

/-- The graded value of an open-line graph at a constant grading as a vertex (T₁₀). -/
theorem clsVal_eq_cv₂ (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
    (hcyc : ∀ x, Equiv.Perm.SameCycle C.1.1 x (.inl 0)) (n : ℕ) :
    clsVal P Φ D C (fun _ => n) = cv₂ (ctParamsLevel P Φ D n) C := by
  funext p' p μ
  ext i j
  exact contractionValue_eq_ctLevel P Φ D C hcyc n _ _ _ _ _ _

/-- Along `ε`, a graded value that is `w` times a covariant family is a covariant family. -/
theorem covFamily_clsVal_of_eq (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) {N N' : ℕ} {κ : Fin N → Wick.VertexKind}
    {κ' : Fin N' → Wick.VertexKind} (C : Contraction 1 1 κ) (R : Contraction 1 1 κ')
    (hcyc : ∀ x, Equiv.Perm.SameCycle C.1.1 x (.inl 0)) (n : ℕ) (w : ℝ → ℂ)
    (hval : ∀ Q : Params, cv₂ Q C = w Q.δ₁ • cv₂ Q R)
    (hR : CovFamily (Φ.mass Φ.openLine)
      (EntryLim fun ε => cv₂ { ctParamsLevel P Φ D n with ε := ε } R)) :
    CovFamily (Φ.mass Φ.openLine)
      (EntryLim fun ε => clsVal { P with ε := ε } Φ D C (fun _ => n)) := by
  have h : (fun ε => clsVal { P with ε := ε } Φ D C (fun _ => n)) =
      fun ε p' p μ => w (ctParamsLevel P Φ D n).δ₁ •
        cv₂ { ctParamsLevel P Φ D n with ε := ε } R p' p μ := by
    funext ε
    rw [clsVal_eq_cv₂ _ Φ D C hcyc n, hval]
    rfl
  rw [h]
  exact covFamily_smul hR _

/-! ### The combinatorics of the graphs -/

theorem cycle_seTwoG : ∀ s j v x, Equiv.Perm.SameCycle (seTwoG s j v).1.1 x (.inl 0) := by
  decide +kernel

theorem cycle_seOneGF : ∀ v l x, Equiv.Perm.SameCycle (seOneGF v l).1.1 x (.inl 0) := by
  decide +kernel

theorem cycle_seOneGG : ∀ v x, Equiv.Perm.SameCycle (seOneGG v).1.1 x (.inl 0) := by
  decide +kernel

theorem isOnePI_seTwoG : ∀ s j v, IsOnePI (seTwoG s j v) := by decide +kernel

theorem isOnePI_seOneGF : ∀ v l, IsOnePI (seOneGF v l) := by decide +kernel

theorem isOnePI_seOneGG : ∀ v, IsOnePI (seOneGG v) := by decide +kernel

theorem kinds_seKG : ∀ v t, gKinds (seKG v) (Equiv.refl (Fin 5) t) = gauges 5 t := by
  decide +kernel

theorem toGK_seTwoG : ∀ s j v, toGK (seTwoG s j v) =
    relabelK (Equiv.refl (Fin 5)) (kinds_seKG v) (innerRep s j).rep := by
  decide +kernel

theorem loopCount_seTwoG : ∀ s j v, loopCount (seTwoG s j v) = loopCount (innerRep s j).rep := by
  simp only [loopCount_eq_card]
  decide +kernel

theorem innerRep_mem : ∀ s j, innerRep s j ∈ QED.TwoLoop.ClassIntegrable.openClasses := by decide

/-- The class of the `fermionCt` on line `l` of the one-loop vertex. -/
def lineRep (l : Fin 2) : Contraction 1 1 k_gggf := ![repD2In, repD2Out] l

/-- The positions of the vertices of `lineRep l` on the open line. -/
def linePerm (l : Fin 2) : Equiv.Perm (Fin 4) :=
  ![permK ![0, 2, 3, 1] ![0, 3, 1, 2], permK ![0, 1, 3, 2] ![0, 1, 3, 2]] l

theorem kinds_seKGF : ∀ v l t, gKinds (seKGF v l) (linePerm l t) = k_gggf t := by decide +kernel

theorem toGK_seOneGF : ∀ v l, toGK (seOneGF v l) =
    relabelK (linePerm l) (kinds_seKGF v l) (lineRep l) := by
  decide +kernel

theorem loopCount_seOneGF : ∀ v l, loopCount (seOneGF v l) = loopCount (lineRep l) := by
  simp only [loopCount_eq_card]
  decide +kernel

theorem isOnePI_lineRep : ∀ l, IsOnePI (lineRep l) := by decide +kernel

theorem kinds_seKGG : ∀ v t, gKinds (seKGG v) (Equiv.refl (Fin 3) t) = gKinds k_ggC t := by
  decide +kernel

theorem toGK_seOneGG : ∀ v, toGK (seOneGG v) =
    relabelK (Equiv.refl (Fin 3)) (kinds_seKGG v) (toGK repD1At3) := by
  decide +kernel

theorem loopCount_seOneGG : ∀ v, loopCount (seOneGG v) = loopCount repD1At3 ∧
    loopCount (toGK repD1At3) = loopCount repD1At3 := by
  simp only [loopCount_eq_card]
  decide +kernel

theorem cycle_repD1At3 : ∀ x, Equiv.Perm.SameCycle repD1At3.1.1 x (.inl 0) := by decide +kernel

theorem toGK_repD1At3_refl : toGK repD1At3 =
    relabelK (Equiv.refl (Fin 3)) (fun _ => rfl) (toGK repD1At3) := by decide +kernel

theorem isOnePI_toGK_repD1At3 : IsOnePI (toGK repD1At3) := by decide +kernel

theorem ctWK_seKG (δ : ℝ) (v : Fin 5) : ctWK δ (seKG v) = δ := by
  fin_cases v <;> simp [ctWK, seKG]

theorem ctWK_seKGF (δ : ℝ) (v : Fin 3) (l : Fin 2) : ctWK δ (seKGF v l) = δ := by
  rw [ctWK, Finset.prod_eq_single ((seIns1 l).succAbove v)]
  · have h : seKGF v l ((seIns1 l).succAbove v) = .gaugeCt := by revert v l; decide
    simp [h]
  · intro t _ ht
    have h : ∀ v l t, t ≠ (seIns1 l).succAbove v → seKGF v l t ≠ .gaugeCt := by decide
    simp [h v l t ht]
  · simp

theorem ctWK_seKGG (δ : ℝ) (v : Fin 3) : ctWK δ (seKGG v) = δ * δ := by
  fin_cases v <;> simp [ctWK, Fin.prod_univ_three, seKGG]

theorem ctWK_ggC (δ : ℝ) : ctWK δ k_ggC = δ := by
  simp [ctWK, Fin.prod_univ_three, k_ggC]

/-! ### The covariant families -/

section Main

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F) (hM : 0 < Φ.mass Φ.openLine) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
include hM hmγ hΛ

/-- **The 30 two-loop graphs with a level-`0` `gaugeCt`.** -/
theorem covFamily_seTwoG (s : Fin 2) (j : Fin 3) (v : Fin 5) :
    CovFamily (Φ.mass Φ.openLine) (EntryLim fun ε => clsVal { P with ε := ε } Φ D
      (seTwoG s j v) 0) :=
  covFamily_clsVal_of_eq P Φ D (seTwoG s j v) (innerRep s j).rep (cycle_seTwoG s j v) 0
    (fun δ => δ) (fun Q => by
      rw [cv₂_toGK Q (cycle_seTwoG s j v) (isOnePI_seTwoG s j v) (rep_isOnePI (innerRep s j)) _ _
        (toGK_seTwoG s j v) (loopCount_seTwoG s j v), ctWK_seKG])
    (covFamily_class (ctParamsLevel P Φ D 0) hM hmγ hΛ (innerRep_mem s j))

/-- **The 6 one-loop graphs with a level-`0` `gaugeCt` and a level-`0` `fermionCt`.** -/
theorem covFamily_seOneGF (v : Fin 3) (l : Fin 2) :
    CovFamily (Φ.mass Φ.openLine) (EntryLim fun ε => clsVal { P with ε := ε } Φ D
      (seOneGF v l) 0) := by
  refine covFamily_clsVal_of_eq P Φ D (seOneGF v l) (lineRep l) (cycle_seOneGF v l) 0
    (fun δ => δ) (fun Q => by
      rw [cv₂_toGK Q (cycle_seOneGF v l) (isOnePI_seOneGF v l) (isOnePI_lineRep l) _ _
        (toGK_seOneGF v l) (loopCount_seOneGF v l), ctWK_seKGF]) ?_
  fin_cases l
  · exact covFamily_ctClass (ctParamsLevel P Φ D 0) hM hmγ hΛ .d2In
  · exact covFamily_ctClass (ctParamsLevel P Φ D 0) hM hmγ hΛ .d2Out

/-- **The 5 level-`1` graphs**, at any counterterms. -/
theorem covFamily_sVal (k : Fin 5) :
    CovFamily (Φ.mass Φ.openLine) (EntryLim fun ε p' p μ =>
      sVal { P with ε := ε } Φ D p' p μ k) := by
  have h : (fun ε p' p μ => sVal { P with ε := ε } Φ D p' p μ k) =
      fun ε => cv₂ { ctParamsLevel P Φ D 1 with ε := ε } (sCls k).rep := by
    funext ε p' p μ
    ext i j
    exact sVal_apply _ Φ D p' p μ k i j
  rw [h]
  exact covFamily_ctClass (ctParamsLevel P Φ D 1) hM hmγ hΛ (sCls k)

/-- **The 3 one-loop graphs with two level-`0` `gaugeCt`.** -/
theorem covFamily_seOneGG (v : Fin 3) :
    CovFamily (Φ.mass Φ.openLine) (EntryLim fun ε => clsVal { P with ε := ε } Φ D
      (seOneGG v) 0) := by
  refine covFamily_clsVal_of_eq P Φ D (seOneGG v) (toGK repD1At3) (cycle_seOneGG v) 0
    (fun δ => δ * δ) (fun Q => by
      rw [cv₂_toGK Q (cycle_seOneGG v) (isOnePI_seOneGG v) isOnePI_toGK_repD1At3 _ _
        (toGK_seOneGG v) ((loopCount_seOneGG v).1.trans (loopCount_seOneGG v).2.symm),
        ctWK_seKGG]) ?_
  have h : (fun ε => cv₂ { ctParamsLevel P Φ D 0 with ε := ε } (toGK repD1At3)) =
      fun ε => cv₂ { { ctParamsLevel P Φ D 0 with δ₁ := 1 } with ε := ε } repD1At3 := by
    funext ε
    rw [cv₂_toGK _ cycle_repD1At3 repD1At3_isOnePI isOnePI_toGK_repD1At3 (Equiv.refl (Fin 3))
      (fun _ => rfl) toGK_repD1At3_refl (loopCount_seOneGG v).2.symm, ctWK_ggC, ofReal_one,
      one_smul, cv₂_gauge_congr _ 1 (toGK repD1At3) (by decide) (by decide +kernel)]
  rw [h]
  exact covFamily_ctClass { ctParamsLevel P Φ D 0 with δ₁ := 1 } hM hmγ hΛ .d1At3

/-- **The covariant family of a family vertex from its parts.** Hypotheses: the five diagrams, and
the graphs with parent in `f` whose counterterms are all level-`0` `fermionCt`. The
statements about the graphs are proved, see `covFamily_famVertex_of_diagrams`
(`SetECtLineFamily.lean`). -/
theorem covFamily_famVertex_of_parts (x : InnerSplit) (f : Fin 10)
    (hD : ∀ j, CovFamily (Φ.mass Φ.openLine) (EntryLim fun ε => clsVal { P with ε := ε } Φ D
      (seDiag f j) 0))
    (hF : ∀ s j l, (parTwoF s j l).1 = f → CovFamily (Φ.mass Φ.openLine)
      (EntryLim fun ε => clsVal { P with ε := ε } Φ D (seTwoF s j l) 0))
    (hFF : ∀ m, (parOneFF m).1 = f → CovFamily (Φ.mass Φ.openLine)
      (EntryLim fun ε => clsVal { P with ε := ε } Φ D (seOneFF m) 0)) :
    CovFamily (Φ.mass Φ.openLine) (EntryLim fun ε => famVertex { P with ε := ε } Φ D x f) := by
  refine covFamily_smul (covFamily_add (covFamily_add (covFamily_sum hM hD) ?_)
    (covFamily_sum hM fun k => covFamily_sVal P Φ _ hM hmγ hΛ k)) (1 / I)
  refine covFamily_add (covFamily_add (covFamily_add (covFamily_add ?_ ?_) ?_) ?_) ?_
  · exact covFamily_sum hM fun s => covFamily_sum hM fun j => covFamily_sum hM fun l =>
      covFamily_ite hM _ (hF s j l)
  · exact covFamily_sum hM fun s => covFamily_sum hM fun j => covFamily_sum hM fun v =>
      covFamily_ite hM _ fun _ => covFamily_seTwoG P Φ D hM hmγ hΛ s j v
  · exact covFamily_sum hM fun m => covFamily_ite hM _ (hFF m)
  · exact covFamily_sum hM fun v => covFamily_sum hM fun l =>
      covFamily_ite hM _ fun _ => covFamily_seOneGF P Φ D hM hmγ hΛ v l
  · exact covFamily_sum hM fun v =>
      covFamily_ite hM _ fun _ => covFamily_seOneGG P Φ D hM hmγ hΛ v

/-- For the families a, c, d, f and i the hypotheses are only about the five diagrams. For all ten
families see `covFamily_famVertex_of_diagrams` (`SetECtLineFamily.lean`). -/
theorem covFamily_famVertex_of_diag (x : InnerSplit) (f : Fin 10)
    (hf : f = 0 ∨ f = 2 ∨ f = 3 ∨ f = 5 ∨ f = 8)
    (hD : ∀ j, CovFamily (Φ.mass Φ.openLine) (EntryLim fun ε => clsVal { P with ε := ε } Φ D
      (seDiag f j) 0)) :
    CovFamily (Φ.mass Φ.openLine) (EntryLim fun ε => famVertex { P with ε := ε } Φ D x f) := by
  have h1 : ∀ f : Fin 10, (f = 0 ∨ f = 2 ∨ f = 3 ∨ f = 5 ∨ f = 8) →
      ∀ s j l, (parTwoF s j l).1 ≠ f := by decide
  have h2 : ∀ f : Fin 10, (f = 0 ∨ f = 2 ∨ f = 3 ∨ f = 5 ∨ f = 8) →
      ∀ m, (parOneFF m).1 ≠ f := by decide
  exact covFamily_famVertex_of_parts P Φ D hM hmγ hΛ x f hD
    (fun s j l h => absurd h (h1 f hf s j l)) fun m h => absurd h (h2 f hf m)

end Main

end QED.ChainProof.SetEFixed

end
