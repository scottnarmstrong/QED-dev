/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyRooted
public import QED.FourLoop.SetOneD.ElectronSumProof
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bound of the loops with two photons without their singular parts

`rooted_two`: `Remainders.two` with an explicit integrable function, from the majorants of the 8
tables, the symmetry of the words, the bound of the derivative of a piece, and `InnerLink φ`.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.FourLoop.Nested
open QED.ThreeLoopE.SetEPC (pMaj)
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Copies

noncomputable section

/-- The integrable function in the bound of `restTwo`. -/
def twoMajor (K : ℝ) (t : ℝ × ℝ) : ℝ :=
  5 / 16 * (K * ∫ α in posT 6, rayMajor 6 (1 / 34) (t, α))

theorem rooted_piece (hd : PieceSlope) {S : Data} {K : ℝ} (h0 : 0 ≤ K)
    (hK : ∀ α : Fin 9 → ℝ, (∀ i, 0 < α i) → ‖S.dens 4 α‖ ≤ K * pMaj (1 / 34) α)
    {f : ℝ × ℝ → ℝ × ℝ} (hf : Measurable f) (hq : ∀ t ∈ quadrant, f t ∈ quadrant)
    (hr : ∀ t α, rayMajor 6 (1 / 34) (f t, α) = rayMajor 6 (1 / 34) (t, α)) :
    Rooted (volume.restrict quadrant) (fun t s => pieceInt S (f t) s)
      fun t => K * ∫ α in posT 6, rayMajor 6 (1 / 34) (t, α) := by
  have H : Rooted ((volume.restrict quadrant).prod (volume.restrict (posT 6)))
      (fun p s => piece S s (f p.1, p.2)) fun p => K * rayMajor 6 (1 / 34) p := by
    rw [← allParams_measure]
    refine ⟨fun s hs => ?_, (rayMajor_integrable 6 (by norm_num)).const_mul K, ?_⟩
    · exact ((piece_measurable S hs).comp
        ((hf.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_allParams 6)] with p hp s hs
      have h := hd S K h0 hK (f p.1, p.2) ⟨hq _ hp.1, hp.2⟩ s hs
      rwa [hr p.1 p.2] at h
  have h1 := H.integral
  simp only [integral_const_mul] at h1
  exact h1

/-- **The loops with two photons without their singular parts grow at most like `√s`**, with an
integrable function of the photon parameters; the same for the derivative. -/
theorem rooted_two {K : ℝ} {φ : ℝ → ℝ} (hd : PieceSlope) (hm : MoveStatement) (hK : TableBound K)
    (hi : InnerLink φ) : Rooted (volume.restrict quadrant) (restTwo φ) (twoMajor K) := by
  have h (i : Fin 8) := ((rooted_piece hd hK.1 (hK.2 i) measurable_id (fun _ ht => ht)
    fun _ _ => rfl).add (rooted_piece hd hK.1 (hK.2 i) measurable_swap
      (fun t ht => ⟨ht.2, ht.1⟩) fun t α => by
        simp only [rayMajor, Prod.fst_swap, Prod.snd_swap, mul_comm (logMajor (1 / 34) t.2)])
        ).const_mul (classCount i : ℝ)
  have h1 := (Rooted.sum Finset.univ fun i _ => h i).const_mul (1 / 96)
  have e : (fun t => |(1 / 96 : ℝ)| * ∑ i, |(classCount i : ℝ)| *
      ((K * ∫ α in posT 6, rayMajor 6 (1 / 34) (t, α)) +
        K * ∫ α in posT 6, rayMajor 6 (1 / 34) (t, α))) = twoMajor K := by
    funext t
    have h2 : ∑ i, |(classCount i : ℝ)| = 15 := by
      have h3 : ∑ i, classCount i = 15 := by decide
      simp only [Nat.abs_cast]
      exact_mod_cast h3
    rw [← Finset.sum_mul, h2, twoMajor, abs_of_pos (by norm_num)]
    ring
  rw [e] at h1
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with t ht s hs
  rw [pieceSum_of hm hK hi t ht s hs]
  rfl

end

end QED.FourLoop.QuenchedLoop.Copies
end
