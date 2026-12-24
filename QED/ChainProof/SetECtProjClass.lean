/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjValue
public import QED.ChainProof.SetECtNumLinkTwo
public import QED.ChainProof.SetECtNumLinkOneCls

/-!
# The projections of the fermion-counterterm graphs as contour values

At fixed photon mass and `Λ > 0`, `contourValue_seTwoF`, `contourValue_seOneFF` and
`contourValue_oneF` identify `linkProj m A`, for `A` the `ε → 0⁺` limit of the graded value near
the rest pair, with the value on a shifted contour of the projected integrand
`linkTwoK * seCtTwoF`, `linkOneK * seCtOneFF`, `linkOneK * seCtOneF` of
`QED/ThreeLoopE/SetECtNum.lean`, in units of the mass and in the photon momenta. The shift `σ` is
any number with `0 < σ < 1`, `m σ < m_γ` and `m σ < Λ`. `ContourValue.sum` adds these values and
`ContourValue.eq_pvL` turns them into parametric values.

`contourValue_two` and `contourValue_one` are the statements for a general graph with the routing
`TwoRoute` or `OneRoute`.
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.WickModel QED.TwoLoop.Enumeration
open QED.Algebra.DiracTrace (dotV)
open QED.ThreeLoopE.SetETrace
open QED.TwoLoop (jointEnergyFirstIntegral)
open QED.TwoLoop.JointIntegralInvariance (matrixAct matrixAct_apply)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.Integration.LoopParam (pvL)
open QED.Integration.TwoLoop (class5LoopMatrix)
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtLine
open QED.ChainProof.SetEEnum QED.ChainProof.SetESplit
open QED.ChainProof.SetCPauli (clsVal)
open QED.ChainProof.SetCLink (ctParamsLevel)
open QED.ChainProof.SetEFixed (EntryLim)

namespace QED.ChainProof.SetECtProj

/-- The admissible shifts, in units of the mass. -/
structure Shift (Q : Params) (σ : ℝ) : Prop where
  hm : 0 < Q.m
  pos : 0 < σ
  lt_one : σ < 1
  lt_mγ : Q.m * σ < Q.mγ
  lt_Λ : Q.m * σ < Q.Λ

theorem Shift.photon {Q : Params} {σ : ℝ} (h : Shift Q σ) (b : Bool) :
    (Q.m * σ) ^ 2 < (if b then Q.Λ else Q.mγ) ^ 2 := by
  have h0 := mul_pos h.hm h.pos
  have h1 := h.lt_mγ
  have h2 := h.lt_Λ
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> nlinarith

theorem Shift.electron {Q : Params} {σ : ℝ} (h : Shift Q σ) {c : ℝ} (hc : c = 1 ∨ c = 2) :
    (Q.m * (1 - c * σ)) ^ 2 < Q.m ^ 2 := by
  have h0 := h.pos
  have h1 := h.lt_one
  rw [mul_pow]
  refine mul_lt_of_lt_one_right (pow_pos h.hm 2) ?_
  rcases hc with rfl | rfl <;> nlinarith

theorem dotV_smul_add (m : ℝ) (k : Fin 4 → ℝ) :
    dotV (cx (m • k)) (cx (m • k)) + (m : ℂ) ^ 2 = (m : ℂ) ^ 2 * (dotV (cx k) (cx k) + 1) := by
  simp only [ProjLines.dotV_self, cx, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  push_cast
  ring

section Graph

variable {n L : ℕ} {κ : Fin (n + 1) → Wick.VertexKind} {C : Contraction 1 1 κ} {O : OpenData C L}
  {Q : Params} {row : Line C → Fin L → ℤ} {side : Fin n → Bool}

/-- The electron denominators at the loop momenta `m ℓ`. -/
theorem den_electron (ℓ : Fin L → Fin 4 → ℝ) (i : Fin n) :
    (projLines O Q row side).den 0 0 0 (fun s => cx (Q.m • ℓ s)) (.inl i) = (Q.m : ℂ) ^ 2 *
      (dotV (cx (restU + ∑ s, row (.inl (O.line i)) s • ℓ s))
        (cx (restU + ∑ s, row (.inl (O.line i)) s • ℓ s)) + 1) := by
  rw [← dotV_smul_add, ProjLines.den, ofReal_zero, zero_mul, sub_zero]
  have h : (projLines O Q row side).qx 0 0 (fun s => cx (Q.m • ℓ s)) (.inl i) =
      cx (Q.m • (restU + ∑ s, row (.inl (O.line i)) s • ℓ s)) := by
    funext μ
    simp only [ProjLines.qx, projLines, Sum.elim_inl, restMomentum_eq, cx, Pi.smul_apply,
      Pi.add_apply, Finset.sum_apply, smul_eq_mul, zero_mul, add_zero, zsmul_eq_mul,
      Pi.mul_apply, Pi.intCast_apply]
    push_cast
    rw [mul_add, Finset.mul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [h]
  rfl

end Graph

/-! ### Two loops -/

/-- The photon momenta of the routing of `innerRep s j`. -/
def photN (s : Fin 2) (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ :=
  .of fun c => class5LoopMatrix (innerRep s j) (![4, 5] c)

/-- The loop momenta in terms of the photon momenta. -/
def loopN (s : Fin 2) (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ :=
  .of (![![![![-1, -1], ![0, 1]], ![![-1, -1], ![0, -1]], ![![-1, -1], ![0, -1]]],
    ![![![-1, -1], ![0, 1]], ![![-1, -1], ![-1, 0]], ![![-1, 0], ![0, 1]]]] s j)

/-- The coefficients of the photon momenta in the electron segments. -/
def segC (s : Fin 2) : Fin 3 → Fin 2 → ℤ :=
  ![![-1, 0], ![-1, -1], ![![0, -1], ![-1, 0]] s]

theorem photN_loopN : ∀ s j, photN s j * loopN s j = 1 := by decide +kernel

theorem isUnit_photN (s : Fin 2) (j : Fin 3) : IsUnit (photN s j).det ∧ IsUnit (loopN s j).det := by
  simp only [Int.isUnit_iff]
  revert s j
  decide +kernel

theorem electron_row : ∀ s j (p : Fin 4) t,
    class5LoopMatrix (innerRep s j) (Fin.castLE (by decide) p) t =
    ∑ c, segC s (j.predAbove p) c * photN s j c t := by decide +kernel

theorem electron_off : ∀ s j (p : Fin 4), (∑ t, class5LoopMatrix (innerRep s j)
    (Fin.castLE (by decide) p) t * ∑ r, loopN s j t r) = -1 ∨ (∑ t, class5LoopMatrix (innerRep s j)
      (Fin.castLE (by decide) p) t * ∑ r, loopN s j t r) = -2 := by decide +kernel

theorem photon_off : ∀ s j c, ∑ t, photN s j c t * ∑ r, loopN s j t r = 1 := by decide +kernel

theorem phTwo_loopN (s : Fin 2) (j : Fin 3) (k : Fin 2 → Fin 4 → ℝ) (c : Fin 2) :
    phTwo s j (matrixAct (Fin 4 → ℝ) (loopN s j) k) c = k c := by
  have h : ∀ r, ∑ t, photN s j c t * loopN s j t r = if c = r then 1 else 0 := fun r => by
    rw [← Matrix.mul_apply, photN_loopN, Matrix.one_apply]
  change ∑ t, photN s j c t • matrixAct (Fin 4 → ℝ) (loopN s j) k t = _
  simp only [matrixAct_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

variable {n : ℕ} {κ : Fin (n + 1) → Wick.VertexKind}

/-- **Two loops.** Among the electron lines there has to be, for each segment of the skeleton, one
without `fermionCt` at its head (`f`). -/
theorem contourValue_two {C : Contraction 1 1 κ} {O : OpenData C 2} {row : Line C → Fin 2 → ℤ}
    {ext : Line C → Fin 2 → ℤ} {s : Fin 2} {j : Fin 3} {pos : Fin n → Fin 4}
    (T : TwoRoute O row ext s j pos) (hpos : Function.Surjective pos) {f : Fin 3 → Fin n}
    (hf : Function.Injective f) (hκ : ∀ i, κ (O.ord (f i).succ) ≠ .fermionCt)
    (hseg : ∀ i, j.predAbove (pos (f i)) = i) {Q : Params} {σ : ℝ} (hσ : Shift Q σ)
    {X : ℝ → SetEFixed.VertexFun}
    (hX : ∀ ε, 0 < ε → ∀ p' p μ a b, X ε p' p μ a b = jointEnergyFirstIntegral 2 fun ℓ =>
      linkIntegrand { Q with ε := ε } C row ext ℓ p' p μ a b)
    {A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ᶠ x in 𝓝 (restMomentum Q.m, restMomentum Q.m), EntryLim X x.1 x.2 (A x.1 x.2))
    {G : (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    (hG : ∀ ℓ : Fin 2 → Fin 4 → ℝ, (∀ c, dotV (cx (phTwo s j ℓ c)) (cx (phTwo s j ℓ c)) ≠ 0) →
      (∀ i, dotV (cx (elTwo s j ℓ i)) (cx (elTwo s j ℓ i)) + 1 ≠ 0) →
      linkProj Q.m (linkIntegrand { Q with ε := 0 } C row ext fun t => Q.m • ℓ t) =
        linkTwoK Q (phTwo s j ℓ 0) (phTwo s j ℓ 1) *
          G (cx (phTwo s j ℓ 0)) (cx (phTwo s j ℓ 1))) :
    ContourValue (L := 2) (fun _ => σ) (fun k => linkTwoK Q (k 0) (k 1) * G (cx (k 0)) (cx (k 1)))
      (((Q.m : ℂ) ^ 8)⁻¹ * linkProj Q.m A) := by
  have hel : ∀ i, row (.inl (O.line i)) = fun t => ∑ c, segC s (j.predAbove (pos i)) c *
      photN s j c t := fun i => by
    rw [T.hrow]; exact funext (electron_row s j (pos i))
  refine contourValue_graph (N := loopN s j) ⟨T.hside, T.hphot⟩ hσ.hm
    (powerCount_of_pick (isUnit_photN s j).1 T.hrow' hf hκ fun E _ _ ℓ => ?_) (isUnit_photN s j).2
      (fun _ => hσ.pos.ne') ?_ hX hA fun k hk hD => ?_
  · set p := rowv (photN s j 0) ℓ
    set q := rowv (photN s j 1) ℓ
    have h : ∀ i : Fin 3, rowv (row (.inl (O.line (f i)))) ℓ =
        (segC s i 0 : ℝ) • p + (segC s i 1 : ℝ) • q := fun i => by
      rw [hel, hseg]
      simp only [rowv, p, q, Fin.sum_univ_two]
      push_cast
      module
    simp only [h, Fin.prod_univ_two, Fin.prod_univ_three]
    have h1 : ‖(-1 : ℝ) • p + (0 : ℝ) • q‖ = ‖p‖ := by simp
    have h2 : ‖(0 : ℝ) • p + (-1 : ℝ) • q‖ = ‖q‖ := by simp
    have h3 : ‖q‖ ≤ ‖(-1 : ℝ) • p + (-1 : ℝ) • q‖ + ‖p‖ := by
      have h4 := norm_sub_le (-((-1 : ℝ) • p + (-1 : ℝ) • q)) p
      rw [norm_neg] at h4
      convert h4 using 2
      module
    have h5 := norm_nonneg p
    have h6 := norm_nonneg q
    set x := ‖(-1 : ℝ) • p + (-1 : ℝ) • q‖
    have h7 : 0 ≤ x := norm_nonneg _
    have e1 : ∀ s, segC s 0 = ![-1, 0] ∧ segC s 1 = ![-1, -1] := by decide
    have e2 : ∀ s, segC s 2 = ![0, -1] ∨ segC s 2 = ![-1, 0] := by decide
    have h8 := mul_nonneg h5 h6
    have h9 := mul_nonneg h5 h7
    have h10 := mul_nonneg h7 h6
    rcases e2 s with e2 | e2 <;>
      simp only [(e1 s).1, (e1 s).2, e2, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
        Int.cast_one, Int.cast_zero, h1, h2]
    · change (1 + ‖p‖) * (1 + ‖q‖) ≤ (1 + ‖p‖) * (1 + x) * (1 + ‖q‖)
      nlinarith [mul_nonneg h9 h6]
    · change (1 + ‖p‖) * (1 + ‖q‖) ≤ (1 + ‖p‖) * (1 + x) * (1 + ‖p‖)
      nlinarith [mul_nonneg h9 h5, mul_nonneg h5 h5, mul_nonneg h5 (sub_nonneg.2 h3)]
  · have key : ∀ g : Fin 2 → ℤ, ∑ t, (g t : ℝ) * (Q.m * ∑ r, loopN s j t r * σ) =
        Q.m * (((∑ t, g t * ∑ r, loopN s j t r : ℤ) : ℝ) * σ) := fun g => by
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
      ring
    rintro (i | ⟨c, b⟩)
    · have h1 : (projLines O Q row fun i => decide (j.val < (pos i).val)).off
          (fun t => Q.m * ∑ r, loopN s j t r * σ) (.inl i) = Q.m * (1 +
            ((∑ t, class5LoopMatrix (innerRep s j) (Fin.castLE (by decide) (pos i)) t *
              ∑ r, loopN s j t r : ℤ) : ℝ) * σ) := by
        simp only [ProjLines.off, projLines, Sum.elim_inl, T.hrow, key, restMomentum_eq]
        simp [restU]
        ring
      rw [h1]
      change _ < Q.m ^ 2
      rcases electron_off s j (pos i) with h | h <;> rw [h]
      · convert hσ.electron (.inl rfl) using 3; push_cast; ring
      · convert hσ.electron (.inr rfl) using 3; push_cast; ring
    · have h1 : (projLines O Q row fun i => decide (j.val < (pos i).val)).off
          (fun t => Q.m * ∑ r, loopN s j t r * σ) (.inr (c, b)) = Q.m * σ := by
        simp only [ProjLines.off, projLines, Sum.elim_inr, T.hrow', key, Pi.zero_apply, add_zero]
        rw [show (∑ t, class5LoopMatrix (innerRep s j) (![4, 5] c) t * ∑ r, loopN s j t r) = 1 from
          photon_off s j c, Int.cast_one, one_mul]
      rw [h1]
      exact hσ.photon b
  · have h1 := hG (matrixAct (Fin 4 → ℝ) (loopN s j) k) (fun c => by
      rw [phTwo_loopN]; exact hk c) fun i => by
        obtain ⟨i', rfl⟩ := hpos i
        have h2 := hD (.inl i')
        rw [den_electron, T.hrow] at h2
        exact right_ne_zero_of_mul h2
    rwa [phTwo_loopN, phTwo_loopN] at h1

/-! ### One loop -/

/-- **One loop**, with the loop momentum along the electron line and the photon momentum `-k`. -/
theorem contourValue_one {C : Contraction 1 1 κ} {O : OpenData C 1} {row : Line C → Fin 1 → ℤ}
    {ext : Line C → Fin 2 → ℤ} {side : Fin n → Bool} (T : OneRoute O row ext side) (i₀ : Fin n)
    (hκ : κ (O.ord i₀.succ) ≠ .fermionCt) {Q : Params} {σ : ℝ} (hσ : Shift Q σ)
    {X : ℝ → SetEFixed.VertexFun}
    (hX : ∀ ε, 0 < ε → ∀ p' p μ a b, X ε p' p μ a b = jointEnergyFirstIntegral 1 fun ℓ =>
      linkIntegrand { Q with ε := ε } C row ext ℓ p' p μ a b)
    {A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ᶠ x in 𝓝 (restMomentum Q.m, restMomentum Q.m), EntryLim X x.1 x.2 (A x.1 x.2))
    {G : (Fin 4 → ℂ) → ℂ}
    (hG : ∀ ℓ : Fin 4 → ℝ, dotV (cx ℓ) (cx ℓ) ≠ 0 →
      dotV (cx (restU + ℓ)) (cx (restU + ℓ)) + 1 ≠ 0 →
      linkProj Q.m (linkIntegrand { Q with ε := 0 } C row ext fun _ => Q.m • ℓ) =
        linkOneK Q ℓ * G (cx (-ℓ))) :
    ContourValue (L := 1) (fun _ => -σ) (fun k => linkOneK Q (k 0) * G (cx (-k 0)))
      (((Q.m : ℂ) ^ 4)⁻¹ * linkProj Q.m A) := by
  have hrow : ∀ i, row (.inl (O.line i)) = fun _ => 1 := fun i => funext fun t => by
    obtain rfl := Subsingleton.elim t 0; exact T.hrow i
  have hN : IsUnit (Matrix.of fun _ : Fin 1 => row (.inr (O.phot 0))).det := by
    rw [Matrix.det_fin_one, Matrix.of_apply, Int.isUnit_iff]; exact T.hrow'
  have h1 : ∀ k : Fin 1 → Fin 4 → ℝ, matrixAct (Fin 4 → ℝ) 1 k = fun _ => k 0 := fun k => by
    funext s
    obtain rfl := Subsingleton.elim s 0
    simp [matrixAct_apply]
  refine contourValue_graph (N := 1) ⟨T.hside, fun c => by
      obtain rfl := Subsingleton.elim c 0; exact T.hphot⟩ hσ.hm
    (powerCount_of_pick (f := fun _ : Fin 1 => i₀) hN (fun c => by
      obtain rfl := Subsingleton.elim c 0; rfl) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => hκ) fun E _ _ ℓ => ?_) (by simp) (fun _ => neg_ne_zero.2 hσ.pos.ne') ?_ hX hA
      fun k hk hD => ?_
  · simp only [Fin.prod_univ_one, hrow, rowv, Fin.sum_univ_one, Matrix.of_apply]
    rcases T.hrow' with h | h <;> simp [h]
  · rintro (i | ⟨c, b⟩)
    · have h : (projLines O Q row side).off (fun s => Q.m *
          ∑ r, (1 : Matrix (Fin 1) (Fin 1) ℤ) s r * -σ) (.inl i) = Q.m * (1 - 1 * σ) := by
        simp [ProjLines.off, projLines, hrow, restMomentum_eq, restU]
        ring
      rw [h]
      exact hσ.electron (.inl rfl)
    · obtain rfl := Subsingleton.elim c 0
      have h : (projLines O Q row side).off (fun s => Q.m *
          ∑ r, (1 : Matrix (Fin 1) (Fin 1) ℤ) s r * -σ) (.inr (0, b)) ^ 2 = (Q.m * σ) ^ 2 := by
        rcases T.hrow' with h | h <;> simp [ProjLines.off, projLines, h]
      rw [h]
      exact hσ.photon b
  · simp only [h1] at hD ⊢
    refine hG (k 0) (hk 0) ?_
    have h2 := hD (.inl i₀)
    rw [den_electron (fun _ => k 0), hrow] at h2
    simpa using right_ne_zero_of_mul h2

/-! ### The classes -/

section Main

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F) {σ : ℝ} {A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 →
    Matrix (Fin 4) (Fin 4) ℂ}

/-- `A` is the `ε → 0⁺` limit of the level-`n` value of the graph `C` near the rest pair. -/
def IsLim {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (n : ℕ)
    (A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ᶠ x in 𝓝 (restMomentum (Φ.mass Φ.openLine), restMomentum (Φ.mass Φ.openLine)),
    EntryLim (fun ε => clsVal { P with ε := ε } Φ D C fun _ => n) x.1 x.2 (A x.1 x.2)

variable {P Φ D}

/-- **`seTwoF s j l`.** -/
theorem contourValue_seTwoF (hσ : Shift (ctParamsLevel P Φ D 0) σ) (s : Fin 2) (j : Fin 3)
    (l : Fin 4) (hA : IsLim P Φ D (seTwoF s j l) 0 A) :
    ContourValue (L := 2) (fun _ => σ) (fun k => linkTwoK (ctParamsLevel P Φ D 0) (k 0) (k 1) *
        seCtTwoF s j l (ctParamsLevel P Φ D 0).δ₂ (ctParamsLevel P Φ D 0).δm (cx (k 0)) (cx (k 1)))
      ((((Φ.mass Φ.openLine : ℝ) : ℂ) ^ 8)⁻¹ * linkProj (Φ.mass Φ.openLine) A) := by
  exact contourValue_two (routeTwoF s j l) (Fin.predAbove_surjective l)
    (f := fun i => l.castSucc.succAbove (j.castSucc.succAbove i))
    (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective)
    (by clear hA; revert s j l; decide +kernel) (by clear hA; revert s j l; decide +kernel) hσ
    (fun ε _ p' p μ a b => value_seTwoF' { P with ε := ε } Φ D s j l 0 p' p μ a b) hA
    fun ℓ hk hD => link_seTwoF { ctParamsLevel P Φ D 0 with ε := 0 } hσ.hm.ne' rfl s j l ℓ hk hD

theorem routeOneFF (m : Fin 3) : OneRoute (openFF m) rowOne extOne
    fun i => decide ((![3, 2, 1] m : Fin 5) ≤ i.castSucc) :=
  ⟨by revert m; decide +kernel, rfl, fun _ => rfl, .inr rfl⟩

/-- **`seOneFF r`.** -/
theorem contourValue_seOneFF (hσ : Shift (ctParamsLevel P Φ D 0) σ) (r : Fin 3)
    (hA : IsLim P Φ D (seOneFF r) 0 A) :
    ContourValue (L := 1) (fun _ => -σ) (fun k => linkOneK (ctParamsLevel P Φ D 0) (k 0) *
        seCtOneFF r (ctParamsLevel P Φ D 0).δ₂ (ctParamsLevel P Φ D 0).δm (cx (-k 0)))
      ((((Φ.mass Φ.openLine : ℝ) : ℂ) ^ 4)⁻¹ * linkProj (Φ.mass Φ.openLine) A) := by
  exact contourValue_one (routeOneFF r) (![3, 1, 0] r) (by clear hA; revert r; decide +kernel) hσ
    (fun ε _ p' p μ a b => value_seOneFF' { P with ε := ε } Φ D r 0 p' p μ a b) hA
    fun ℓ hk hD => link_seOneFF { ctParamsLevel P Φ D 0 with ε := 0 } hσ.hm.ne' rfl r ℓ hk hD

/-- **`repS1`, `repS0`** (`l = 0, 1`), with the level-`1` `fermionCt`. -/
theorem contourValue_oneF (hσ : Shift (ctParamsLevel P Φ D 1) σ) (l : Fin 2)
    (hA : IsLim P Φ D (oneF l) 1 A) :
    ContourValue (L := 1) (fun _ => -σ) (fun k => linkOneK (ctParamsLevel P Φ D 1) (k 0) *
        seCtOneF l (ctParamsLevel P Φ D 1).δ₂ (ctParamsLevel P Φ D 1).δm (cx (-k 0)))
      ((((Φ.mass Φ.openLine : ℝ) : ℂ) ^ 4)⁻¹ * linkProj (Φ.mass Φ.openLine) A) := by
  have T : OneRoute (openF l) (rowU _ 1) (extU _ (aftR _ (![1, 2] l)))
      fun i => decide (l.predAbove i = 1) :=
    ⟨by clear hA; revert l; decide +kernel, rfl, fun _ => rfl, .inl rfl⟩
  exact contourValue_one T (![2, 0] l) (by clear hA T; revert l; decide +kernel) hσ
    (fun ε _ p' p μ a b => value_oneF { P with ε := ε } Φ D l 1 p' p μ a b) hA
    fun ℓ hk hD => link_oneF { ctParamsLevel P Φ D 1 with ε := 0 } hσ.hm.ne' rfl l ℓ hk hD

end Main

end QED.ChainProof.SetECtProj

end
