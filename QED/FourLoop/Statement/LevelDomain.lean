/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.LevelExtension
public import QED.FourLoop.Statement.OrderNineBlocks
public import QED.GradedProof.RPi4Reduce

/-!
# The one-physical-lepton problem at finite admissible regulators

Only the physical electron needs external on-shell conditions. Internal
regulator flavours retain their masses and share its counterterms.
-/

@[expose] public section

open Filter Topology QED.WickModel QED.Numerical.Level
open QED.Graded
namespace QED.OrderNine
noncomputable section

open ChainProof.SetANestedAt GradedProof.RPi4

abbrev electron : Fields := .inl 0
abbrev noHeavy : Fin 0 → Lepton.HeavyLepton := Fin.elim0

theorem rep_eq (f : Fields) : leptonRep f = electron := by
  rcases f with i|⟨j,_⟩
  · rfl
  · exact j.elim0

structure Regulated (P : Params) : Prop where
  he : P.e ≠ 0
  hm : 0 < P.m
  hγ : 0 < P.mγ
  hΛ : 0 < P.Λ
  h₁ : P.m < P.M₁
  h₂ : P.m < P.M₂
  ha : 1 + P.c₁ + P.c₂ = 0
  hb : P.m^2 + P.c₁ * P.M₁^2 + P.c₂ * P.M₂^2 = 0

def lower (P : Params) (D : Ct) : Prop := IsRenormalizedThrough P (flavors P) D leptonRep 2

variable {P : Params} {D E : Ct}

theorem Regulated.fixed (h : Regulated P) (f : Fields) (hf : leptonRep f = f) :
    0 < (flavors P).mass f := by
  rw [rep_eq] at hf
  subst f
  exact h.hm

theorem Regulated.lower_exists (h : Regulated P) : ∃ D, lower P D :=
  exists_renormalized P noHeavy h.he h.hm h.hγ h.hΛ h.h₁ h.h₂ (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    h.ha h.hb (fun j => j.elim0) (fun j => j.elim0)

theorem Regulated.agree (h : Regulated P) (hd : lower P D) (he : lower P E) : Agree D E 2 :=
  agreeBelow_two P (flavors P) leptonRep P.m h.he h.hm
    (le_leptonFlavors_mass P noHeavy h.h₁ h.h₂ (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)) h.hγ h.hΛ
    leptonRep_idem (leptonFlavors_sum_coeff P noHeavy h.ha (fun j => j.elim0))
    (leptonFlavors_sum_coeff_mass P noHeavy h.hb (fun j => j.elim0))
    (leptonFlavors_blockPV₁ P noHeavy h.ha (fun j => j.elim0))
    (leptonFlavors_blockPV₂ P noHeavy h.hb (fun j => j.elim0)) hd he

theorem through.lower (h : through P D) : lower P D := prev h (by decide)

theorem Regulated.agree_three (h : Regulated P) (hd : through P D) (he : through P E) :
    Agree D E 3 := by
  have ha := h.agree hd.lower he.lower
  obtain ⟨u,hu⟩ := recover (k:=1) he ha
  have hs : ∀ G, through P G → Agree D G 2 →
      atLevel G 2 = solution P (flavors P) leptonRep 2 u := by
    intro G hg hx
    exact (hu.solve h.he h.fixed leptonRep_idem hd.lower _).mp
      ((isRenormalizedThrough_congr (replace_read hx) P _ _).mpr hg)
  have hh : atLevel D 2 = atLevel E 2 :=
    (hs D hd (h.agree hd.lower hd.lower)).trans (hs E he ha).symm
  have h₀ := replace_read (h.agree hd.lower hd.lower)
  rw [hh] at h₀
  exact below_trans (below_symm h₀) (replace_read ha)

end
end QED.OrderNine
end
