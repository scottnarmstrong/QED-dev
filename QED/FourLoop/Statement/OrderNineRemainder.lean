/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.OrderNinePair
import Mathlib.Tactic.Linarith

/-!
# Only the analytic sources and one signed remainder are needed

The equivalences for finite radii use the exact values of both known
blocks. The combined cost of their numerical evaluation is charged
separately in release_others.
-/

@[expose] public section

open Filter Topology QED.WickModel QED.Numerical.Level
open QED.Graded QED.ChainPilot QED.GradedProof.X2
namespace QED.OrderNine
noncomputable section
open KS QFT

variable {Y Z : Amplitude} {A B r : ℝ}

theorem split_two : total = knownPart + Mixed.others := by
  rw [Mixed.split,knownPart,add_assoc]

theorem known_block : Block knownPart knownValue := solved.add Mixed.mixed_block

theorem window_iff_others :
    Window A r ↔ Available ∧ Band Mixed.others (A-knownValue) r := by
  constructor
  · intro h
    have hB := h.total_band.add known_block.neg
    rw [split_two,add_comm knownPart,add_neg_cancel_right,← sub_eq_add_neg] at hB
    exact ⟨h.availability,hB⟩
  · rintro ⟨hd,h⟩
    have hB := h.add known_block
    rw [sub_add_cancel,add_comm Mixed.others,← split_two] at hB
    exact window_of_total hB hd

theorem target_iff_others :
    Target A ↔ Available ∧ Block Mixed.others (A-knownValue) := by
  rw [Target,window_iff_others,Band.exact_iff]

/-- Only one choice of lower counterterms and a single four-number extension
are needed. This includes existence of the extra level. -/
def WithSources (Y : Amplitude) (A r : ℝ) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => ∃ D, lower X D ∧ ∃ s a c b, Sources X D s a c b ∧
      CloseAt Y A (η+r) X (canonical X D s a c b)

theorem WithSources.add (h : WithSources Y A r)
    (k : ∀ P : Params, P.e ≠ 0 → 0 < P.m → LowerBounded Z B P) :
    WithSources (Y+Z) (A+B) r := by
  intro P he hm η hη
  have hj := Cutoffs.zip (regulated he hm) (h P he hm _ (half_pos hη))
    (K:=fun X => Regulated X ∧ ∃ D, lower X D ∧ ∃ s a c b, Sources X D s a c b ∧
      CloseAt Y A (η/2+r) X (canonical X D s a c b)) (fun _ _ _ g q => ⟨g,q⟩)
  apply Cutoffs.zip hj (k P he hm _ (half_pos hη))
  rintro X _ _ ⟨hx,D,hd,s,a,c,b,hu,hq⟩ hv
  have h₁ := hq.plus (hv _ (hu.renorm hx hd).lower)
  rw [show η/2+r+η/2 = η+r by ring] at h₁
  exact ⟨D,hd,s,a,c,b,hu,h₁⟩

theorem lower_neg {P : Params} (h : LowerBounded Y A P) : LowerBounded (-Y) (-A) P := by
  intro η hη
  apply Cutoffs.zip (h η hη) (h η hη)
  intro X _ _ hu _ D hd
  exact (hu D hd).negative

theorem selected_lower (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m) :
    LowerBounded Mixed.selected mixed P :=
  (lower_iff he hm).mpr (Mixed.mixed_value he hm)

theorem rest_eq : rest = Mixed.selected + Mixed.others := Mixed.decompose Mixed.table

theorem window_iff_sources :
    Window A r ↔ WithSources Mixed.others (A-knownValue) r := by
  rw [window_iff_reduced]
  change WithSources rest _ r ↔ _
  constructor
  · intro h
    have hv := h.add (fun P he hm => lower_neg (selected_lower P he hm))
    rw [rest_eq,add_comm Mixed.selected,add_neg_cancel_right,
      ← sub_eq_add_neg,sub_sub,← show knownValue = moment 3 + mixed from rfl] at hv
    exact hv
  · intro h
    have hv := h.add selected_lower
    rw [knownValue,← sub_sub,sub_add_cancel,add_comm Mixed.others,← rest_eq] at hv
    exact hv

theorem target_iff_sources :
    Target A ↔ WithSources Mixed.others (A-knownValue) 0 := window_iff_sources

def WithWard (Y : Amplitude) (B r : ℝ) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => ∃ D, lower X D ∧ ∃ s a b, WardInputs X D s a b ∧
      CloseAt Y B (η+r) X (canonical X D s a (-(X.e*a)) b)

theorem WithWard.sources (h : WithWard Y B r) : WithSources Y B r := by
  intro P he hm η hη
  have hh := h P he hm η hη
  apply Cutoffs.zip hh hh
  rintro X _ hX ⟨D,hd,s,a,b,hu,hq⟩ _
  exact ⟨D,hd,s,a,_,b,hu.sources (hX.symm ▸ hm),hq⟩

theorem WithSources.window (h : WithSources Mixed.others B r) :
    Window (B+knownValue) r :=
  window_iff_sources.mpr (by simpa using h)

theorem WithWard.window (h : WithWard Mixed.others B r) :
    Window (B+knownValue) r := h.sources.window

def both : Ball := Ball.ofBounds 0.0162021487609029199 0.0162021487609034211

theorem both_covers : both.Covers knownValue := by
  apply Ball.bounds <;> norm_num <;> linarith [known_bounds.1,known_bounds.2]

theorem both_cost : both.rad = 0.0000000000000002506 := by decide +kernel

def addBoth (b : Ball) : Ball := ⟨b.mid + both.mid, b.rad + both.rad⟩

theorem addBoth_covers {b : Ball} (hb : b.Covers B) :
    (addBoth b).Covers (B + knownValue) := by
  rw [addBoth,Ball.Covers]
  push_cast
  rw [show B + knownValue - ((b.mid:ℝ)+both.mid) =
    (B-b.mid) + (knownValue - both.mid) by ring]
  exact (abs_add_le _ _).trans (add_le_add hb both_covers)

theorem release_others {b out : Ball} {width : ℚ}
    (h : WithSources Mixed.others B 0) (hb : b.Covers B)
    (cost : (addBoth b).accepts out = true) (tight : 2 * out.rad ≤ width) :
    Enclosed (out.mid-out.rad) (out.mid+out.rad) width :=
  from_solution h.window (Ball.sound (addBoth_covers hb) cost) tight

end
end QED.OrderNine
end
