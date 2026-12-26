/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkPauli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Charge subtraction and uniqueness of the marked scalar function
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion.Continuation (inside region)
open Tube.Second (threshold_pos)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform (Cover)
variable {T : ℝ} {L : ℕ} {C : Plate n r s}
variable {B : ℝ}
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open QED.ChainPilot.Dispersion.Continuation (exists_expansion)
open QED.ChainProof.SetANestedAt QED.ChainProof.SetAPauli
open QED.GradedProof.RPi4 QED.ChainProof.SetCRegDisp
open scoped Real

def Valid (P : Params) (f : ℂ → ℂ) :=
  Expansion (Tube.Second.threshold P) 1 f ∧ Matches P f

theorem exists_valid (hp : Physical P) : ∃ f, Valid P f := by
  obtain ⟨D,hd⟩ := hp.toRegulated.lower_exists
  exact exists_expansion hp hd

theorem form_zero (hp : Physical P) : Tube.Second.form P 0 = 0 := by
  obtain ⟨D,hd⟩ := hp.toRegulated.lower_exists
  have ha : SetAAdm P P.M₁ P.M₂ P.c₁ P.c₂ P.mγ P.Λ D :=
    ⟨hp.h₁,hp.h₂,hp.ha,hp.hb,hp.hγ,hp.hΛ,hp.hL,hp.ht,hd⟩
  obtain ⟨A,hA⟩ := exists_isPol hp.hm ha
  have ht : 0 < 4*P.m^2 := mul_pos (by norm_num) (sq_pos_of_pos hp.hm)
  rw [Tube.Second.form,setAPol_eq hp.he hp.hm ha hA (neg_lt_zero.mpr ht)]
  exact pol_zero _ _ D ht hA (hd.2 2 (by decide) le_rfl).2

theorem origin (hp : Regulated P) : (0:ℂ) ∈ zone P := by
  change -(Tube.Second.threshold P^2) < QFT.Fold.Extension.height _
  simpa only [QFT.Fold.Extension.height,zero_re,zero_im,mul_zero,sub_zero] using
    neg_lt_zero.mpr (sq_pos_of_pos (Tube.Second.threshold_pos hp))

theorem Valid.zero (h : Valid P f) (hp : Physical P) : f 0 = 0 := by
  have ht := neg_lt_zero.mpr (sq_pos_of_pos (Tube.Second.threshold_pos hp.toRegulated))
  simpa only [ofReal_zero,form_zero hp] using h.2 0 ht

theorem convex (P : Params) : Convex ℝ (zone P) := by
  let m := Tube.Second.threshold P
  rintro z (hz : -(m^2) < QFT.Fold.Extension.height z) w
    (hw : -(m^2) < QFT.Fold.Extension.height w) a b ha hb hab
  change -(m^2) < QFT.Fold.Extension.height _
  have he : QFT.Fold.Extension.height (a • z + b • w) =
      a * QFT.Fold.Extension.height z + b * QFT.Fold.Extension.height w := by
    simp only [QFT.Fold.Extension.height,add_re,add_im,smul_re,smul_im,smul_eq_mul]
    ring
  rw [he]
  exact convex_Ioi (-(m^2):ℝ) hz hw ha hb hab

theorem Valid.agree {g : ℂ → ℂ} (hf : Valid P f) (hg : Valid P g) (hp : Regulated P) :
    Set.EqOn f g (zone P) := by
  have ht := Tube.Second.threshold_pos hp
  refine QFT.Fold.Extension.from_real (hf.1.holomorphic ht) (hg.1.holomorphic ht)
    (convex P).isPreconnected (origin hp) ?_
  filter_upwards [self_mem_nhdsWithin] with t (h : 0 < t)
  have hs := (neg_lt_zero.mpr (sq_pos_of_pos ht)).trans h
  exact (hf.2 _ hs).trans (hg.2 _ hs).symm
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
