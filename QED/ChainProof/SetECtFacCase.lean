/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtFacNum

/-!
# The counterterm factors as contour values

`CtCase` collects the finite checks for one factor of `ctDens`: `l` photon parameters, `q` electron
parameters, its lines in a three-loop family and its powers.

`CtCase.value`: if `v` is the contour value of the labels `T` times the regulated photons, with the
other loops Gaussian, then the electron integral of `ctInt` is integrable against the regulator in
the photon parameters, and `v` is `I³ π⁶ ∏ 1 / Γ(νᵢ)` times this integral.
-/

@[expose] public section

open Complex MeasureTheory
open QED.Algebra.IBPCert QED.ThreeLoopE
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetEShp (setERegulator)
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj QED.ChainProof.SetECrossDom
open QED.DimReg.DilVal

namespace QED.ChainProof.SetEThree

/-! ### Two groups of variables -/

/-- `Fin.append` as an equivalence. -/
def appendEquiv (l q : ℕ) : (Fin l → ℝ) × (Fin q → ℝ) ≃ᵐ (Fin (l + q) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin l ⊕ Fin q => ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)

theorem appendEquiv_apply (l q : ℕ) (p : (Fin l → ℝ) × (Fin q → ℝ)) :
    appendEquiv l q p = Fin.append p.1 p.2 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, ← finSumFinEquiv_apply_left]
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) finSumFinEquiv _ (Sum.inl j)
  · rw [Fin.append_right, ← finSumFinEquiv_apply_right]
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) finSumFinEquiv _ (Sum.inr j)

theorem measurePreserving_appendEquiv (l q : ℕ) : MeasurePreserving (appendEquiv l q) :=
  (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : Fin l ⊕ Fin q => ℝ).trans
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv)

theorem preimage_posT (l q : ℕ) :
    appendEquiv l q ⁻¹' posT (l + q) = orth (Fin l) ×ˢ orth (Fin q) := by
  ext p
  simp only [Set.mem_preimage, appendEquiv_apply, Set.mem_prod, mem_orth, posT, Set.mem_ofPred_eq]
  refine ⟨fun h => ⟨fun i => by simpa using h (Fin.castAdd q i),
    fun i => by simpa using h (Fin.natAdd l i)⟩, fun h i => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa using h.1 j
  · simpa using h.2 j

/-- Iterated integration over the two groups. -/
theorem integrableOn_append {l q : ℕ} {g : (Fin (l + q) → ℝ) → ℂ}
    (h : IntegrableOn g (posT (l + q))) :
    IntegrableOn (fun a => ∫ s in orth (Fin q), g (Fin.append a s)) (orth (Fin l)) ∧
      ∫ α in posT (l + q), g α = ∫ a in orth (Fin l), ∫ s in orth (Fin q), g (Fin.append a s) := by
  have hm := measurePreserving_appendEquiv l q
  have h1 := (hm.integrableOn_comp_preimage (appendEquiv l q).measurableEmbedding).2 h
  have h2 := hm.setIntegral_preimage_emb (appendEquiv l q).measurableEmbedding g (posT (l + q))
  rw [preimage_posT, Measure.volume_eq_prod] at h1 h2
  have h3 : g ∘ appendEquiv l q = fun p => g (Fin.append p.1 p.2) :=
    funext fun p => congrArg g (appendEquiv_apply l q p)
  rw [h3] at h1
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, ← Measure.prod_restrict] at h1
    exact h1.integral_prod_left
  · rw [← h2]
    simp only [appendEquiv_apply]
    exact setIntegral_prod _ h1

/-! ### One factor -/

/-- The powers on the lines of the family. -/
def ctNu (π : Equiv.Perm (Fin 9)) (ν : List ℤ) (j : Fin 9) : ℕ := (ν.getD (π.symm j).val 0).toNat

/-- **The finite checks for one factor.** -/
structure CtCase {l q : ℕ} (f : Fin 10) (ph : Finset (Fin 3)) (L : Fin 9 → Fin 3 → ℤ)
    (e : Fin 9 → ℤ) (ν : List ℤ) (pos : Fin (l + q) → Fin 9) (π : Equiv.Perm (Fin 9))
    (act : Finset (Fin 9)) (pad : (Fin l → ℝ) → Fin 3 → ℝ) : Prop where
  lines : CtLines f L e π act
  tab : CtTab f ph (ctNu π ν) pos
  nonneg : ∀ i : Fin 9, 0 ≤ ν.getD i.val 0
  phot : ∀ c ∈ ph, ctNu π ν (phLine c) = 1
  only : ∀ j, seTraceMassSq f j ≠ 1 → ctNu π ν j ≠ 0 → j ∈ ph.image phLine
  par : ∀ a s i, extCt ph pos (Fin.append a s) (π i) = extT (Fin.append (pad a) s) i
  out : ∀ a (s : Fin q → ℝ), ∀ i ∉ act, extT (Fin.append (pad a) s) i = 0
  wt : ∀ a (s : Fin q → ℝ), ∏ i, ((Fin.append (pad a) s i : ℝ) : ℂ) ^ (ν.getD i.val 0 - 1).toNat =
    ∏ j, ((Fin.append a s j : ℝ) : ℂ) ^ (ctNu π ν (pos j) - 1)
  reg : ∀ j, (pos j).val < 3 ↔ j.val < l

namespace CtCase

variable {l q : ℕ} {f : Fin 10} {ph : Finset (Fin 3)} {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ}
  {ν : List ℤ} {pos : Fin (l + q) → Fin 9} {π : Equiv.Perm (Fin 9)} {act : Finset (Fin 9)}
  {pad : (Fin l → ℝ) → Fin 3 → ℝ}

theorem ctRe_eq (H : CtCase f ph L e ν pos π act pad) (a : Fin l → ℝ) (s : Fin q → ℝ) :
    ctRe π act (extT (Fin.append (pad a) s)) = extCt ph pos (Fin.append a s) := by
  funext j
  obtain ⟨i, rfl⟩ := π.surjective j
  rw [ctRe, Equiv.symm_apply_apply, H.par]
  split_ifs with hi
  exacts [rfl, (H.out a s i hi).symm]

theorem regulator_eq (H : CtCase f ph L e ν pos π act pad) (m : ℝ) (r : ℝ × ℝ) (a : Fin l → ℝ)
    (s : Fin q → ℝ) : setERegulator (Finset.univ.filter fun j => (pos j).val < 3) m r
      (Fin.append a s) = setERegulator Finset.univ m r a := by
  simp only [setERegulator, H.reg, Finset.prod_filter, Fin.prod_univ_add]
  simp

/-- The integrand of the labels with regulated photons and Gaussian loops. -/
noncomputable def integrand (ph : Finset (Fin 3)) (π : Equiv.Perm (Fin 9))
    (T : LinComb) (lam Lam : ℝ) (D : Fin 9 → ℂ) : ℂ :=
  LinComb.eval (seTraceEvalKiraLabel fun i => D (π i)) 4 T * exp (-∑ c ∈ phᶜ, D (phLine c)) *
    ∏ c ∈ ph, (D (phLine c) *
      ((D (phLine c) + (lam : ℂ) ^ 2)⁻¹ - (D (phLine c) + (Lam : ℂ) ^ 2)⁻¹))

theorem integrand_eq (H : CtCase f ph L e ν pos π act pad) {T : LinComb}
    (hT : T.all (ctOk act ν) = true) (lam Lam : ℝ) {D : Fin 9 → ℂ} (hD : ∀ i, D i ≠ 0) :
    integrand ph π T lam Lam D = kernCt f ph (ctNu π ν) lam Lam (ctPoly π ν T) D := by
  have hp : Function.Injective phLine := Fin.castLE_injective (by decide)
  have h0 : ∀ c, seTraceMassSq f (phLine c) ≠ 1 := fun c => by
    rw [phLine, (coeffs_photon f c 0).2]; decide
  have h1 : ∏ i, D (π i) ^ (ν.getD i.val 0).toNat = (∏ c ∈ ph, D (phLine c)) *
      ∏ i with seTraceMassSq f i = 1, D i ^ ctNu π ν i := by
    have h2 : ∏ i, D (π i) ^ (ν.getD i.val 0).toNat = ∏ j, D j ^ ctNu π ν j := by
      rw [← Equiv.prod_comp π fun j => D j ^ ctNu π ν j]
      simp [ctNu]
    rw [h2, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j => seTraceMassSq f j = 1), mul_comm]
    congr 1
    rw [← Finset.prod_subset (s₁ := ph.image phLine), Finset.prod_image hp.injOn]
    · exact Finset.prod_congr rfl fun c hc => by rw [H.phot c hc, pow_one]
    · intro j hj
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h0 c⟩
    · intro j hj hj'
      by_cases h : ctNu π ν j = 0
      · rw [h, pow_zero]
      · exact absurd (H.only j (Finset.mem_filter.1 hj).2 h) hj'
  have h3 : ∏ i with seTraceMassSq f i = 1, D i ^ ctNu π ν i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hD i)
  rw [kernCt, ← eval_ctPoly π H.nonneg hT hD, h1, integrand, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]
  field_simp

/-- **A factor from its contour value.** -/
theorem value (H : CtCase f ph L e ν pos π act pad) {T : LinComb}
    (hT : T.all (ctOk act ν) = true) {m mγ Λ : ℝ} (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ < Λ)
    {β : Fin 3 → ℝ} (hβ : ShiftThree (mγ / m) β) {R : (Fin 3 → Fin 4 → ℝ) → ℂ} {v : ℂ}
    (h : ContourValue β R v) (hR : ∀ ℓ, (∀ i, denW f (fun s => cx (ℓ s)) i ≠ 0) →
      R ℓ = integrand ph π T (mγ / m) (Λ / m) (denW f fun s => cx (ℓ s))) :
    IntegrableOn (fun a => (setERegulator Finset.univ m (mγ, Λ) a : ℂ) *
        eInt (q := q) (ctInt L e ν T 4) (pad a)) (orth (Fin l)) ∧
      (∏ j, ((ctNu π ν (pos j) - 1).factorial : ℂ)) * v = I ^ 3 * (Real.pi : ℂ) ^ 6 *
        ∫ a in orth (Fin l), (setERegulator Finset.univ m (mγ, Λ) a : ℂ) *
          eInt (q := q) (ctInt L e ν T 4) (pad a) := by
  obtain ⟨hint, rfl⟩ := contourValue_kernCt f ph (ctNu π ν) (div_lt_div_of_pos_right hΛ hm)
    (ctPoly π ν T) hβ h fun ℓ hD => (hR ℓ hD).trans (H.integrand_eq hT _ _ hD)
  obtain ⟨h1, h2⟩ := H.tab.swap hm hmγ hΛ hβ _ hint
  obtain ⟨h3, h4⟩ := integrableOn_append h1
  have hπ : (Real.pi : ℂ) ^ 6 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)
  have hor : ∀ n, MeasurableSet (orth (Fin n)) := fun n =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have e1 : ∀ a ∈ orth (Fin l), ∫ s in orth (Fin q), (setERegulator
      (Finset.univ.filter fun j => (pos j).val < 3) m (mγ, Λ) (Fin.append a s) : ℂ) *
        ((∏ j, ((Fin.append a s j : ℝ) : ℂ) ^ (ctNu π ν (pos j) - 1)) *
          ∫ ℓ, MvPolynomial.eval (wickDen f ℓ) (ctPoly π ν T) *
            exp (-∑ i, (extCt ph pos (Fin.append a s) i : ℂ) * wickDen f ℓ i)) =
      (Real.pi : ℂ) ^ 6 * ((setERegulator Finset.univ m (mγ, Λ) a : ℂ) *
        eInt (q := q) (ctInt L e ν T 4) (pad a)) := fun a ha => by
    rw [eInt, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun (hor q) fun s hs => ?_
    have hp : Fin.append a s ∈ posT (l + q) := by
      have : (a, s) ∈ appendEquiv l q ⁻¹' posT (l + q) := by
        rw [preimage_posT]; exact ⟨ha, hs⟩
      simpa [appendEquiv_apply] using this
    have hg := H.tab.extCt_mem hp
    rw [← H.ctRe_eq] at hg
    rw [H.regulator_eq, ← H.ctRe_eq, H.lines.integral_ctPoly hT hg, ctInt, H.wt]
    ring
  refine ⟨?_, ?_⟩
  · refine ((h3.congr_fun e1 (hor l)).const_mul ((Real.pi : ℂ) ^ 6)⁻¹).congr
      (.of_forall fun a => ?_)
    exact inv_mul_cancel_left₀ hπ _
  · rw [mul_left_comm, h2, h4, setIntegral_congr_fun (hor l) e1, integral_const_mul]
    ring

end CtCase

end QED.ChainProof.SetEThree

end
