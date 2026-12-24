/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjClass
public import QED.ChainProof.SetECtSmoothPhoton
public import QED.ChainProof.SetECtLineTwoCov
public import QED.ChainProof.SetECtLineOneCov

/-!
# The Pauli projections of the counterterm classes as contour values

`contourValue_seTwoG`, `contourValue_seOneGG`, `contourValue_seOneGF`, `contourValue_oneG` are the
statements of `QED/ChainProof/SetECtProjClass.lean` for the graphs with a `gaugeCt`.

`PauliValue m X β R v`: the canonical Pauli projections of the `ε → 0⁺` limits of the vertex
functions `X ε` tend to `e⁻¹ m ^ (4 L) v` at zero transfer, and `v` is the contour value of the real
integrand `R`. The limit exists and is differentiable at the rest pair by `smoothVertex_*`, and it
is a covariant family by `covFamily_*`, for all 71 graphs: no hypothesis `IsLim` remains.
`pauliValue_twoG`, …, `pauliValue_levelOneF` are the statements for the sums over the classes. The
hypotheses are positivity of the electron mass, of the photon mass and of `Λ`, and `Shift`.
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.WickModel QED.TwoLoop.Enumeration
open QED.ThreeLoopE.SetETrace
open QED.TwoLoop.PauliZero (restMomentum)
open QED.Integration.TwoLoop (class5LoopMatrix)
open QED.ChainProof.HCValue
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtLine QED.ChainProof.SetECtSmooth
open QED.ChainProof.SetEEnum QED.ChainProof.SetESplit
open QED.ChainProof.SetCPauli (clsVal)
open QED.ChainProof.SetCLink (ctParamsLevel)
open QED.ChainProof.SetEFixed

namespace QED.ChainProof.SetECtProj

/-! ### The graphs with a `gaugeCt` -/

section Gauge

variable {P : Params} {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F}
  {D : Graded.Counterterms F} {σ : ℝ} {A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 →
    Matrix (Fin 4) (Fin 4) ℂ}

/-- **`seTwoG s j v`.** -/
theorem contourValue_seTwoG (hσ : Shift (ctParamsLevel P Φ D 0) σ) (s : Fin 2) (j : Fin 3)
    (v : Fin 5) (hA : IsLim P Φ D (seTwoG s j v) 0 A) :
    ContourValue (L := 2) (fun _ => σ) (fun k => linkTwoK (ctParamsLevel P Φ D 0) (k 0) (k 1) *
        seCtTwoG s j v (ctParamsLevel P Φ D 0).δ₁ (cx (k 0)) (cx (k 1)))
      ((((Φ.mass Φ.openLine : ℝ) : ℂ) ^ 8)⁻¹ * linkProj (Φ.mass Φ.openLine) A) :=
  contourValue_two (routeTwoG s j v) Function.surjective_id
    (f := fun i => j.castSucc.succAbove i) Fin.succAbove_right_injective
    (by clear hA; revert s j v; decide +kernel) (by clear hA; revert j; decide +kernel) hσ
    (fun ε _ p' p μ a b => value_seTwoG { P with ε := ε } Φ D s j v 0 p' p μ a b) hA
    fun ℓ hk hD => link_seTwoG { ctParamsLevel P Φ D 0 with ε := 0 } hσ.hm.ne' rfl s j v ℓ hk hD

/-- **`seOneGG v`.** -/
theorem contourValue_seOneGG (hσ : Shift (ctParamsLevel P Φ D 0) σ) (v : Fin 3)
    (hA : IsLim P Φ D (seOneGG v) 0 A) :
    ContourValue (L := 1) (fun _ => -σ) (fun k => linkOneK (ctParamsLevel P Φ D 0) (k 0) *
        seCtOneGG v (ctParamsLevel P Φ D 0).δ₁ (cx (-k 0)))
      ((((Φ.mass Φ.openLine : ℝ) : ℂ) ^ 4)⁻¹ * linkProj (Φ.mass Φ.openLine) A) := by
  have T : OneRoute (openGG v) (rowU _ (-1)) (extU _ (aft _ 1)) fun i => decide (i = 1) :=
    ⟨by clear hA; revert v; decide +kernel, rfl, fun _ => rfl, .inr rfl⟩
  exact contourValue_one T 0 (by clear hA T; revert v; decide +kernel) hσ
    (fun ε _ p' p μ a b => value_seOneGG { P with ε := ε } Φ D v 0 p' p μ a b) hA
    fun ℓ hk hD => link_seOneGG { ctParamsLevel P Φ D 0 with ε := 0 } hσ.hm.ne' rfl v ℓ hk hD

/-- **`seOneGF v l`.** -/
theorem contourValue_seOneGF (hσ : Shift (ctParamsLevel P Φ D 0) σ) (v : Fin 3) (l : Fin 2)
    (hA : IsLim P Φ D (seOneGF v l) 0 A) :
    ContourValue (L := 1) (fun _ => -σ) (fun k => linkOneK (ctParamsLevel P Φ D 0) (k 0) *
        seCtOneGF v l (ctParamsLevel P Φ D 0).δ₁ (ctParamsLevel P Φ D 0).δ₂
          (ctParamsLevel P Φ D 0).δm (cx (-k 0)))
      ((((Φ.mass Φ.openLine : ℝ) : ℂ) ^ 4)⁻¹ * linkProj (Φ.mass Φ.openLine) A) := by
  have T : OneRoute (openGF v l) (rowU _ (-1)) (extU _ (aft _ ((seIns1 l).succAbove 1)))
      fun i => decide (l.predAbove i = 1) :=
    ⟨by clear hA; revert v l; decide +kernel, rfl, fun _ => rfl, .inr rfl⟩
  exact contourValue_one T (![2, 0] l) (by clear hA T; revert v l; decide +kernel) hσ
    (fun ε _ p' p μ a b => value_seOneGF { P with ε := ε } Φ D v l 0 p' p μ a b) hA
    fun ℓ hk hD => link_seOneGF { ctParamsLevel P Φ D 0 with ε := 0 } hσ.hm.ne' rfl v l ℓ hk hD

/-- **`repS4`, `repS3`, `repS2`** (`v = 0, 1, 2`), with the level-`1` `gaugeCt`. -/
theorem contourValue_oneG (hσ : Shift (ctParamsLevel P Φ D 1) σ) (v : Fin 3)
    (hA : IsLim P Φ D (oneG v) 1 A) :
    ContourValue (L := 1) (fun _ => -σ) (fun k => linkOneK (ctParamsLevel P Φ D 1) (k 0) *
        seCtOneG v (ctParamsLevel P Φ D 1).δ₁ (cx (-k 0)))
      ((((Φ.mass Φ.openLine : ℝ) : ℂ) ^ 4)⁻¹ * linkProj (Φ.mass Φ.openLine) A) := by
  have T : OneRoute (openG v) (rowU _ 1) (extU _ (aftR _ 1)) fun i => decide (i = 1) :=
    ⟨by clear hA; revert v; decide +kernel, rfl, fun _ => rfl, .inl rfl⟩
  exact contourValue_one T 0 (by clear hA T; revert v; decide +kernel) hσ
    (fun ε _ p' p μ a b => value_oneG { P with ε := ε } Φ D v 1 p' p μ a b) hA
    fun ℓ hk hD => link_oneG { ctParamsLevel P Φ D 1 with ε := 0 } hσ.hm.ne' rfl v ℓ hk hD

end Gauge

/-! ### Pauli values -/

/-- The canonical Pauli projections of the limits of `X ε` tend to `e⁻¹ m ^ (4 L) v`, and `v` is
the contour value of `R`. -/
structure PauliValue {L : ℕ} (m : ℝ) (X : ℝ → VertexFun) (β : Fin L → ℝ)
    (R : (Fin L → Fin 4 → ℝ) → ℂ) (v : ℂ) : Prop where
  cov : CovFamily m (EntryLim X)
  contour : ContourValue β R v
  lim : ∀ e : ℝ, Tendsto (CovFamily.pauliAtCanonical (EntryLim X) e m) (𝓝[>] 0)
    (𝓝 ((e : ℂ)⁻¹ * ((m : ℂ) ^ (4 * L) * v)))

namespace PauliValue

variable {L : ℕ} {m : ℝ} {β : Fin L → ℝ}

theorem of_smooth {X : ℝ → VertexFun} (hX : SmoothVertex m X) (H : CovFamily m (EntryLim X))
    {R : (Fin L → Fin 4 → ℝ) → ℂ}
    (h : ∀ A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ᶠ x in 𝓝 (restMomentum m, restMomentum m), EntryLim X x.1 x.2 (A x.1 x.2)) →
        ContourValue β R (((m : ℂ) ^ (4 * L))⁻¹ * linkProj m A)) :
    ∃ v, PauliValue m X β R v := by
  obtain ⟨A, -, hA, hlim⟩ := hX.exists_tendsto_pauli H
  have hm : (m : ℂ) ^ (4 * L) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 H.pos.ne')
  exact ⟨_, H, h A hA, fun e => by simpa only [mul_inv_cancel_left₀ hm] using hlim e⟩

/-- Pauli values add over the graphs of a class. -/
theorem exists_sum {κ : Type*} [Fintype κ] (hm : 0 < m) {X : κ → ℝ → VertexFun}
    {R : κ → (Fin L → Fin 4 → ℝ) → ℂ} (h : ∀ i, ∃ v, PauliValue m (X i) β (R i) v) :
    ∃ v, PauliValue m (fun ε p' p μ => ∑ i, X i ε p' p μ) β (fun k => ∑ i, R i k) v := by
  choose v hv using h
  refine ⟨∑ i, v i, covFamily_sum hm fun i => (hv i).cov, .sum _ fun i _ => (hv i).contour,
    fun e => ?_⟩
  simpa only [Finset.mul_sum] using
    tendsto_pauliAtCanonical_sum hm (fun i => (hv i).cov) fun i => (hv i).lim e

theorem congr {X : ℝ → VertexFun} {R R' : (Fin L → Fin 4 → ℝ) → ℂ}
    (h : ∃ v, PauliValue m X β R v) (hR : ∀ k, R k = R' k) : ∃ v, PauliValue m X β R' v :=
  funext hR ▸ h

end PauliValue

section Main

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F) {σ : ℝ}

/-- The value of the graph `C` with all its counterterms of level `n`, as a function of `ε`. -/
noncomputable abbrev valE {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (n : ℕ) :
    ℝ → VertexFun := fun ε => clsVal { P with ε := ε } Φ D C fun _ => n

/-- **The 15 graphs `seTwoG s j v` of a skeleton.** -/
theorem pauliValue_twoG (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (hσ : Shift (ctParamsLevel P Φ D 0) σ)
    (s : Fin 2) : ∃ v, PauliValue (L := 2) (Φ.mass Φ.openLine)
      (fun ε p' p μ => ∑ j, ∑ v, valE P Φ D (seTwoG s j v) 0 ε p' p μ) (fun _ => σ)
      (fun k => linkTwoK (ctParamsLevel P Φ D 0) (k 0) (k 1) *
        ∑ j, ∑ v, seCtTwoG s j v (ctParamsLevel P Φ D 0).δ₁ (cx (k 0)) (cx (k 1))) v :=
  PauliValue.congr (PauliValue.exists_sum hσ.hm fun j =>
    PauliValue.exists_sum hσ.hm fun v => PauliValue.of_smooth
    (smoothVertex_seTwoG P Φ D hσ.hm hmγ hΛ s j v) (covFamily_seTwoG P Φ D hσ.hm hmγ hΛ s j v)
    fun _ hA => contourValue_seTwoG hσ s j v hA) fun k => by simp only [Finset.mul_sum]

/-- **The 12 graphs `seTwoF s j l` of a skeleton.** -/
theorem pauliValue_twoF (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (hσ : Shift (ctParamsLevel P Φ D 0) σ)
    (s : Fin 2) : ∃ v, PauliValue (L := 2) (Φ.mass Φ.openLine)
      (fun ε p' p μ => ∑ j, ∑ l, valE P Φ D (seTwoF s j l) 0 ε p' p μ) (fun _ => σ)
      (fun k => linkTwoK (ctParamsLevel P Φ D 0) (k 0) (k 1) *
        ∑ j, ∑ l, seCtTwoF s j l (ctParamsLevel P Φ D 0).δ₂ (ctParamsLevel P Φ D 0).δm
          (cx (k 0)) (cx (k 1))) v :=
  PauliValue.congr (PauliValue.exists_sum hσ.hm fun j =>
    PauliValue.exists_sum hσ.hm fun l => PauliValue.of_smooth
    (smoothVertex_seTwoF P Φ D hσ.hm hmγ hΛ s j l) (covFamily_seTwoF P Φ D hσ.hm hmγ hΛ s j l)
    fun _ hA => contourValue_seTwoF hσ s j l hA) fun k => by simp only [Finset.mul_sum]

/-- **The 3 graphs `seOneGG v`.** -/
theorem pauliValue_oneGG (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (hσ : Shift (ctParamsLevel P Φ D 0) σ) :
    ∃ v, PauliValue (L := 1) (Φ.mass Φ.openLine)
      (fun ε p' p μ => ∑ v, valE P Φ D (seOneGG v) 0 ε p' p μ) (fun _ => -σ)
      (fun k => linkOneK (ctParamsLevel P Φ D 0) (k 0) *
        ∑ v, seCtOneGG v (ctParamsLevel P Φ D 0).δ₁ (cx (-k 0))) v :=
  PauliValue.congr (PauliValue.exists_sum hσ.hm fun v => PauliValue.of_smooth
    (smoothVertex_seOneGG P Φ D hσ.hm hmγ hΛ v) (covFamily_seOneGG P Φ D hσ.hm hmγ hΛ v)
    fun _ hA => contourValue_seOneGG hσ v hA) fun k => by simp only [Finset.mul_sum]

/-- **The 6 graphs `seOneGF v l`.** -/
theorem pauliValue_oneGF (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (hσ : Shift (ctParamsLevel P Φ D 0) σ) :
    ∃ v, PauliValue (L := 1) (Φ.mass Φ.openLine)
      (fun ε p' p μ => ∑ v, ∑ l, valE P Φ D (seOneGF v l) 0 ε p' p μ) (fun _ => -σ)
      (fun k => linkOneK (ctParamsLevel P Φ D 0) (k 0) *
        ∑ v, ∑ l, seCtOneGF v l (ctParamsLevel P Φ D 0).δ₁ (ctParamsLevel P Φ D 0).δ₂
          (ctParamsLevel P Φ D 0).δm (cx (-k 0))) v :=
  PauliValue.congr (PauliValue.exists_sum hσ.hm fun v =>
    PauliValue.exists_sum hσ.hm fun l => PauliValue.of_smooth
    (smoothVertex_seOneGF P Φ D hσ.hm hmγ hΛ v l) (covFamily_seOneGF P Φ D hσ.hm hmγ hΛ v l)
    fun _ hA => contourValue_seOneGF hσ v l hA) fun k => by simp only [Finset.mul_sum]

/-- **The 3 graphs `seOneFF r`.** -/
theorem pauliValue_oneFF (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (hσ : Shift (ctParamsLevel P Φ D 0) σ) :
    ∃ v, PauliValue (L := 1) (Φ.mass Φ.openLine)
      (fun ε p' p μ => ∑ r, valE P Φ D (seOneFF r) 0 ε p' p μ) (fun _ => -σ)
      (fun k => linkOneK (ctParamsLevel P Φ D 0) (k 0) *
        ∑ r, seCtOneFF r (ctParamsLevel P Φ D 0).δ₂ (ctParamsLevel P Φ D 0).δm (cx (-k 0))) v :=
  PauliValue.congr (PauliValue.exists_sum hσ.hm fun r => PauliValue.of_smooth
    (smoothVertex_seOneFF P Φ D hσ.hm hmγ hΛ r) (covFamily_seOneFF P Φ D hσ.hm hmγ hΛ r)
    fun _ hA => contourValue_seOneFF hσ r hA) fun k => by simp only [Finset.mul_sum]

/-- **The 3 level-`1` graphs with a `gaugeCt`**: `repS4`, `repS3`, `repS2`. -/
theorem pauliValue_levelOneG (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
    (hσ : Shift (ctParamsLevel P Φ D 1) σ) : ∃ v, PauliValue (L := 1) (Φ.mass Φ.openLine)
      (fun ε p' p μ => ∑ v, valE P Φ D (oneG v) 1 ε p' p μ) (fun _ => -σ)
      (fun k => linkOneK (ctParamsLevel P Φ D 1) (k 0) *
        ∑ v, seCtOneG v (ctParamsLevel P Φ D 1).δ₁ (cx (-k 0))) v := by
  have hS : ∀ v : Fin 3, SmoothVertex (Φ.mass Φ.openLine) (valE P Φ D (oneG v) 1) := fun v => by
    have h := smoothVertex_sVal P Φ D hσ.hm hmγ hΛ (![4, 3, 2] v)
    fin_cases v <;> exact h
  have hC : ∀ v : Fin 3, CovFamily (Φ.mass Φ.openLine) (EntryLim (valE P Φ D (oneG v) 1)) :=
    fun v => by
      have h := covFamily_sVal P Φ D hσ.hm hmγ hΛ (![4, 3, 2] v)
      fin_cases v <;> exact h
  exact PauliValue.congr (PauliValue.exists_sum hσ.hm fun v => PauliValue.of_smooth (hS v) (hC v)
    fun _ hA => contourValue_oneG hσ v hA) fun k => by simp only [Finset.mul_sum]

/-- **The 2 level-`1` graphs with a `fermionCt`**: `repS1`, `repS0`. -/
theorem pauliValue_levelOneF (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
    (hσ : Shift (ctParamsLevel P Φ D 1) σ) : ∃ v, PauliValue (L := 1) (Φ.mass Φ.openLine)
      (fun ε p' p μ => ∑ l, valE P Φ D (oneF l) 1 ε p' p μ) (fun _ => -σ)
      (fun k => linkOneK (ctParamsLevel P Φ D 1) (k 0) *
        ∑ l, seCtOneF l (ctParamsLevel P Φ D 1).δ₂ (ctParamsLevel P Φ D 1).δm (cx (-k 0))) v := by
  have hS : ∀ v : Fin 2, SmoothVertex (Φ.mass Φ.openLine) (valE P Φ D (oneF v) 1) := fun v => by
    have h := smoothVertex_sVal P Φ D hσ.hm hmγ hΛ (![1, 0] v)
    fin_cases v <;> exact h
  have hC : ∀ v : Fin 2, CovFamily (Φ.mass Φ.openLine) (EntryLim (valE P Φ D (oneF v) 1)) :=
    fun v => by
      have h := covFamily_sVal P Φ D hσ.hm hmγ hΛ (![1, 0] v)
      fin_cases v <;> exact h
  exact PauliValue.congr (PauliValue.exists_sum hσ.hm fun l => PauliValue.of_smooth (hS l) (hC l)
    fun _ hA => contourValue_oneF hσ l hA) fun k => by simp only [Finset.mul_sum]

end Main

end QED.ChainProof.SetECtProj

end
