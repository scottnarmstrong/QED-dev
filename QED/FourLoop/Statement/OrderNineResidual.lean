/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.OrderNineSplit
import QED.LeptonProof.HMAssemblyAux
import QED.Algebra.FormFactorProjector
import Mathlib.Tactic.Linarith

/-!
# The residual numerical goal

Removing the proved three-bubble limit costs no approximation in the
physical problem. At the last numerical step we include its rational radius.
-/

@[expose] public section

open Filter QED.WickModel QED.ChainPilot QFT
namespace QED.OrderNine

def Band (Y : Amplitude) (A r : ℝ) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η → Small P (Estimate Y A (η+r))

theorem Band.exact_iff {Y : Amplitude} {A : ℝ} : Band Y A 0 ↔ Block Y A := by
  simp only [Band,Block,add_zero]

theorem Block.neg {Y : Amplitude} {A : ℝ} (h : Block Y A) : Block (-Y) (-A) := by
  intro X he hm η hη
  have hY := h X he hm η hη
  apply Small.zip hY hY
  rintro P D p' p ⟨V,F,hV,hF,ha⟩ _
  refine ⟨-V,-F,fun μ i j => (hV μ i j).neg,?_,?_⟩
  · simpa only [neg_one_smul] using Lepton.Proof.HM.isFormFactorPair_smul (-1 : ℂ) hF
  · simpa only [observable, Prod.snd_neg, mul_neg,neg_div,Complex.ofReal_neg,
      neg_sub_neg,norm_sub_rev] using ha

theorem Band.add {Y Z : Amplitude} {A B r : ℝ} (h : Band Y A r) (k : Block Z B) :
    Band (Y+Z) (A+B) r := by
  intro P he hm η hη
  apply Small.zip (h P he hm _ (half_pos hη)) (k P he hm _ (half_pos hη))
  rintro X D p' p ⟨V,F,hV,hF,hA⟩ ⟨W,G,hW,hG,hB⟩
  refine ⟨V+W,F+G,fun μ i j => (hV μ i j).add (hW μ i j),
    Lepton.Proof.HM.isFormFactorPair_add hF hG,?_⟩
  rw [show observable X (F+G) - ((A+B:ℝ):ℂ) =
    observable X F - (A:ℂ) + (observable X G - (B:ℂ)) by
      simp only [observable,Prod.snd_add,mul_add,add_div,Complex.ofReal_add]
      abel]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hA hB).trans_eq (by ring))

theorem window_of_total {A r : ℝ} (h : Band total A r) (hD : Available) : Window A r := by
  intro P he hm η hη
  change Cutoffs P (fun X => control X _)
  apply Cutoffs.zip (hD P he hm) (h P he hm η hη)
  intro X he' hm' av hX
  refine ⟨av,fun D hd => ?_⟩
  obtain ⟨Q,hQ,hs⟩ := hX D hd
  refine ⟨Q,hQ,fun p' p hp => ?_⟩
  obtain ⟨V,F,hV,hF,hA⟩ := hs p' p hp
  refine ⟨⟨V,hV⟩,fun W hW => ?_⟩
  have hw : W = V := by
    funext μ
    exact Matrix.ext fun i j => tendsto_nhds_unique (hW μ i j) (hV μ i j)
  subst W
  refine ⟨⟨F,hF⟩,fun G hG => ?_⟩
  have proj := @OneLoop.eq_formFactorProj_of_isFormFactorPair X.e X.m
    (he'.trans_ne he) (hm'.trans_ne hm.ne') p' p hp.1 hp.2.1 hp.2.2.2.2.1 V
  rw [(proj hG).trans (proj hF).symm]
  exact hA

theorem Window.availability {A r : ℝ} (h : Window A r) : Available := by
  intro P he hm
  have hx : Cutoffs P (fun X => control X (fun z => ‖z-(A:ℂ)‖ < 1+r)) := h P he hm 1 one_pos
  exact hx.zip hx fun _ _ _ q _ => q.1

theorem Window.total_band {A r : ℝ} (h : Window A r) : Band total A r := by
  intro P he hm η hη
  have hx : Cutoffs P (fun X => control X (fun z => ‖z-(A:ℂ)‖ < η+r)) := h P he hm η hη
  apply Cutoffs.zip hx hx
  intro X _ _ g _ D hd
  obtain ⟨Q,hQ,hq⟩ := g.2 D hd
  refine ⟨Q,hQ,fun p' p hp => ?_⟩
  obtain ⟨⟨V,hV⟩,hv⟩ := hq p' p hp
  obtain ⟨⟨F,hF⟩,hf⟩ := hv V hV
  exact ⟨V,F,hV,hF,hf F hF⟩

theorem solved : Block triple (moment 3) := block_of_laws Spectral.Path.laws

/-- Necessary and sufficient, including for nonzero error tolerance. -/
theorem window_iff_rest {A r : ℝ} :
    Window A r ↔ Available ∧ Band rest (A - moment 3) r := by
  constructor
  · intro h
    have hB := h.total_band.add solved.neg
    rw [exact_split,add_comm triple,add_neg_cancel_right,← sub_eq_add_neg] at hB
    exact ⟨h.availability,hB⟩
  · rintro ⟨hd,h⟩
    have hB := h.add solved
    rw [sub_add_cancel,add_comm rest,← exact_split] at hB
    exact window_of_total hB hd

theorem target_iff_rest {A : ℝ} :
    Target A ↔ Available ∧ Block rest (A - moment 3) := by
  rw [Target,window_iff_rest,Band.exact_iff]

def ia : Ball := Ball.ofBounds 0.0008768658588899899 0.0008768658588899911

theorem ia_covers : ia.Covers (moment 3) := by
  apply Ball.bounds <;> norm_num <;> linarith [eight_bounds.1,eight_bounds.2]

theorem ia_width : 2 * ia.rad = 0.0000000000000000012 := by decide +kernel

def plusIA (b : Ball) : Ball := ⟨b.mid + ia.mid, b.rad + ia.rad⟩

theorem plusIA_covers {b : Ball} {B : ℝ} (hb : b.Covers B) :
    (plusIA b).Covers (B + moment 3) := by
  rw [plusIA,Ball.Covers]
  push_cast
  rw [show B + moment 3 - ((b.mid:ℝ)+ia.mid) =
    (B-b.mid) + (moment 3 - ia.mid) by ring]
  exact (abs_add_le _ _).trans (add_le_add hb ia_covers)

theorem release_rest {b : Ball} {B : ℝ} {out : Ball} {width : ℚ}
    (hd : Available) (hr : Block rest B) (hb : b.Covers B)
    (cost : (plusIA b).accepts out = true) (tight : 2 * out.rad ≤ width) :
    Enclosed (out.mid-out.rad) (out.mid+out.rad) width := by
  have h : Target (B + moment 3) := target_iff_rest.mpr ⟨hd,by simpa using hr⟩
  exact from_solution h (Ball.sound (plusIA_covers hb) cost) tight

end QED.OrderNine
end
