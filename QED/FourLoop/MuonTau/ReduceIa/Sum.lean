module

public import QED.FourLoop.MuonTau.ReduceIa.Words

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory QED.WickModel QED.ChainProof QED.ChainProof.HCValue
open QED.ChainPilot QED.ChainPilot.Spectral QED.TotalProof.LeptonB
open QED.TwoLoop.UnitVPLink (photonD specJ)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.GradedProof.X2 (hmParams)
open QED.Chain.ChainB
open scoped Real

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- Sum the unsubtracted spacelike spectral bubbles over complete blocks, keeping the lower
subtraction constant explicit. -/
theorem sum_block_spec (hp : Physical P H) {s : ℝ} (hs : 0 ≤ s) :
    ∑ b : Option (Fin n), piSpec (blockParams P H b) s =
      dOf P.e (leptonFlavors P H) + P.e ^ 2 / (4 * π ^ 2) * regulatedP P H s := by
  have hb (b : Option (Fin n)) :
      piSpec (blockParams P H b) s =
        (∑ f, (blockParams P H b).loopCoeff f * piZero P.e ((blockParams P H b).mass f)) +
        P.e ^ 2 / (4 * π ^ 2) * ∑ f, (blockParams P H b).loopCoeff f *
          ThreeLoop.piHatTwo (s / (blockParams P H b).mass f ^ 2) := by
    have hmass : ∀ f, (blockParams P H b).mass f ≠ 0 := by
      have h := mass_ne_zero_of_admissible (blockShell_admissible hp b)
      cases b <;> exact h
    unfold piSpec
    rw [vacuumPolarizationLoop_zero_eq]
    have he : (blockParams P H b).e = P.e := by cases b <;> rfl
    simp only [he, nu, smul_eq_mul, specJ_mass_eq (hmass _) hs]
  simp_rw [hb, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · rw [Fintype.sum_option, dOf, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  · rw [Fintype.sum_option, regulatedP, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl

/-- Summing the two counterterm orientations and the bubble gives the subtracted scalar. -/
theorem letter_sum (hp : Physical P H) (hd : Lower P H D) {s : ℝ} (hs : 0 ≤ s) :
    (∑ l : Fin 3, letter P H (hmParams P D).δ₃ l s) =
      P.e ^ 2 / (4 * π ^ 2) * regulatedP P H s := by
  rw [Fin.sum_univ_three]
  norm_num [letter, sum_block_spec hp hs, ia_delta3 hp hd]
  ring

/-- Each word has a measurable real scalar kernel on the full momentum line. -/
theorem measurable_wordKernel (δ : ℝ) (w : Word) : Measurable (wordKernel P H δ w) := by
  have h (l : Fin 3) : Measurable (letter P H δ l) := by
    unfold letter
    split
    · exact Finset.measurable_sum _ fun b _ => measurable_piSpec _
    · exact measurable_const
  unfold wordKernel
  exact ((Finset.measurable_prod _ fun i _ => h (w i)).mul (measurable_id.pow_const 3)).mul
    ((measurable_photonD _ _).pow_const 4)

private theorem block_piece_bound (hp : Physical P H) (b : Option (Fin n)) {s : ℝ} (hs : 0 ≤ s) :
    |piSpec (blockParams P H b) s * (s * photonD P.mγ P.Λ s)| ≤ Kernels.cap (blockShell P H b) := by
  have h := Kernels.piece_bound (blockShell_admissible hp b) 0 hs
  simp only [Kernels.piece, ite_true] at h
  have he : piSpec (blockShell P H b) s = piSpec (blockParams P H b) s := rfl
  have hγ : (blockShell P H b).mγ = P.mγ := by cases b <;> rfl
  have hΛ : (blockShell P H b).Λ = P.Λ := by cases b <;> rfl
  rw [he, hγ, hΛ] at h
  exact h

/-- Local scalar kernels are bounded by the already established single-block kernel estimates. -/
theorem wordKernel_bounded (hp : Physical P H) (δ : ℝ) (w : Word) :
    ∃ C : ℝ, ∀ s, 0 ≤ s → |wordKernel P H δ w s| ≤ C := by
  let A := ∑ b : Option (Fin n), Kernels.cap (blockShell P H b)
  have hA : 0 ≤ A := Finset.sum_nonneg fun b _ =>
    (abs_nonneg _).trans (Kernels.piece_bound (blockShell_admissible hp b) 0 (s := 0) le_rfl)
  let C := A + |δ| / 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hγ := hp.photon
  have hΛ := hp.photon.trans hp.ordered
  refine ⟨C ^ 3 * (1 / P.mγ ^ 2), fun s hs => ?_⟩
  have hD := photonD_nonneg hγ hp.ordered.le hs
  have hle : photonD P.mγ P.Λ s ≤ 1 / P.mγ ^ 2 := by
    unfold photonD
    exact (sub_le_self _ (by positivity)).trans (one_div_le_one_div_of_le (by positivity)
      (le_add_of_nonneg_left hs))
  have hb (l : Fin 3) : |letter P H δ l s * (s * photonD P.mγ P.Λ s)| ≤ C := by
    unfold letter
    split
    · rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      refine (Finset.sum_le_sum fun b _ => ?_).trans (le_add_of_nonneg_right (by positivity) : A ≤ C)
      exact block_piece_bound hp b hs
    · rw [abs_mul, abs_of_nonneg (mul_nonneg hs hD), abs_div, abs_neg, abs_two]
      have h := (photonD_bounds hγ hp.ordered.le hs).2
      exact (mul_le_of_le_one_right (by positivity) h).trans (le_add_of_nonneg_left hA)
  have he : wordKernel P H δ w s =
      (∏ i, letter P H δ (w i) s * (s * photonD P.mγ P.Λ s)) * photonD P.mγ P.Λ s := by
    simp only [wordKernel, Fin.prod_univ_three]
    ring
  rw [he, abs_mul, Finset.abs_prod, abs_of_nonneg hD]
  refine mul_le_mul ?_ hle hD (pow_nonneg hC _)
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun _ _ => abs_nonneg _) (fun i _ => hb (w i))

theorem wordKernel_integrable (hp : Physical P H) (δ : ℝ) (w : Word) {q : ℝ} (hq : 0 ≤ q) :
    IntegrableAt P.m q (wordKernel P H δ w) := by
  obtain ⟨C, hC⟩ := wordKernel_bounded hp δ w
  have hm : Measurable (fun z : ℝ × ℝ => QED.TwoLoop.VPHalf.vpK P.m q z) := by
    unfold QED.TwoLoop.VPHalf.vpK QED.TwoLoop.VPUnitNested.kC
    fun_prop
  exact integrableAt_of_bound hq ((measurable_wordKernel (P := P) (H := H) δ w).comp hm).aestronglyMeasurable hC

/-- The cube of the subtracted full-flavour bubble is obtained by summing all 27 words. -/
theorem wordKernel_sum (hp : Physical P H) (hd : Lower P H D) {s : ℝ} (hs : 0 ≤ s) :
    (∑ w : Word, wordKernel P H (hmParams P D).δ₃ w s) =
      (P.e ^ 2 / (4 * π ^ 2)) ^ 3 * iaKernel P H s := by
  simp only [wordKernel, ← Finset.sum_mul]
  rw [← Fintype.sum_pow (fun l => letter P H (hmParams P D).δ₃ l s), letter_sum hp hd hs]
  unfold iaKernel
  ring

/-- The summed positive-transfer scalar functional, including all photon counterterm words. -/
theorem word_outer_sum (hp : Physical P H) (hd : Lower P H D) {q : ℝ} (hq : 0 ≤ q) :
    (∑ w : Word, outerAt P.m q (wordKernel P H (hmParams P D).δ₃ w)) =
      (P.e ^ 2 / (4 * π ^ 2)) ^ 3 * outerAt P.m q (iaKernel P H) := by
  rw [← outerAt_sum Finset.univ (fun w _ => wordKernel_integrable hp _ w hq),
    ← outerAt_const_mul]
  exact outerAt_congr hq fun s hs => wordKernel_sum hp hd hs

end QED.FourLoop.MuonTau
end
end
