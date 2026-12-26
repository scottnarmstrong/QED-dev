/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.OrderNineOpen
import QED.LeptonProof.HMAssemblyAux
import Mathlib.Tactic.Linarith

/-!
# Leave the cutoffs shared and move the open-line integrals into the center of the test
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration Real
namespace QED.OrderNine
noncomputable section


variable {Y Z : Amplitude} {x y : ℂ} {a b A r : ℝ} {P : Params} {D : Ct}

theorem At.add (h : At Y x a P D) (k : At Z y b P D) : At (Y+Z) (x+y) (a+b) P D := by
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨V,hV,hv⟩ := k
  refine ⟨min U V,lt_min hU hV,?_⟩
  rintro p' p ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  rw [lt_min_iff] at h₆
  obtain ⟨V,F,hV,hF,hA⟩ := hu p' p ⟨h₁,h₂,h₃,h₄,h₅,h₆.1⟩
  obtain ⟨W,G,hW,hG,hB⟩ := hv p' p ⟨h₁,h₂,h₃,h₄,h₅,h₆.2⟩
  refine ⟨V+W,F+G,fun μ i j => (hV μ i j).add (hW μ i j),
    Lepton.Proof.HM.isFormFactorPair_add hF hG,?_⟩
  rw [show observable P (F+G) - (x+y) = observable P F - x + (observable P G - y) by
    simp only [observable,Prod.snd_add,mul_add,add_div]
    abel]
  exact (norm_add_le _ _).trans_lt (add_lt_add hA hB)

theorem At.neg (h : At Y x a P D) : At (-Y) (-x) a P D := by
  obtain ⟨U,hU,hu⟩ := h
  refine ⟨U,hU,fun p' p hp => ?_⟩
  obtain ⟨V,F,hV,hF,ha⟩ := hu p' p hp
  refine ⟨-V,-F,fun μ i j => (hV μ i j).neg,?_,?_⟩
  · simpa only [neg_one_smul] using Lepton.Proof.HM.isFormFactorPair_smul (-1 : ℂ) hF
  · simpa only [observable, Prod.snd_neg, mul_neg,neg_div,neg_sub_neg,norm_sub_rev] using ha

theorem At.move (h : At Mixed.others x a P D) (hx : Regulated P) (hb : 0 < b) :
    At otherSector (x - openValue P D) (a+b) P D := by
  have hh := h.add (open_at hx D hb).neg
  rw [split_open,add_comm openSector,add_neg_cancel_right,← sub_eq_add_neg] at hh
  exact hh

theorem At.restore (h : At otherSector (x - openValue P D) a P D) (hx : Regulated P)
    (hb : 0 < b) : At Mixed.others x (a+b) P D := by
  have hh := h.add (open_at hx D hb)
  rw [add_comm otherSector,← split_open,sub_add_cancel] at hh
  exact hh

def Offset (B r : ℝ) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => ∃ D, lower X D ∧ ∃ s a c b, Sources X D s a c b ∧
      let E := canonical X D s a c b
      At otherSector ((B:ℂ) - openValue X E) (η+r) X E

theorem offset_iff : Offset A r ↔ WithSources Mixed.others A r := by
  constructor
  · intro h P he hm η hη
    apply Cutoffs.zip (regulated he hm) (h P he hm _ (half_pos hη))
    rintro X _ _ hx ⟨D,hd,s,a,c,b,hs,hq⟩
    refine ⟨D,hd,s,a,c,b,hs,?_⟩
    dsimp only at hq
    have hh := hq.restore hx (half_pos hη)
    rwa [show η/2+r+η/2 = η+r by ring] at hh
  · intro h P he hm η hη
    apply Cutoffs.zip (regulated he hm) (h P he hm _ (half_pos hη))
    rintro X _ _ hx ⟨D,hd,s,a,c,b,hs,hq⟩
    refine ⟨D,hd,s,a,c,b,hs,?_⟩
    have hh := (close_iff.mp hq).move hx (half_pos hη)
    rwa [show η/2+r+η/2 = η+r by ring] at hh

theorem window_iff_offset : Window A r ↔ Offset (A-knownValue) r := by
  rw [offset_iff,window_iff_sources]

theorem target_iff_offset : Target A ↔ Offset (A-knownValue) 0 := window_iff_offset

end
end QED.OrderNine
end
