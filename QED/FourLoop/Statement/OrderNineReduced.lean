/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.LevelThree
public import QED.FourLoop.Statement.LevelPauli

/-!
# A formulation with a single explicit representative of the counterterms

The exact limit and the finite-tolerance problems both reduce to analytic
data at the cleared sixth order and one Pauli estimate for the signed
remainder. No unused higher-order counterterms need to be determined.
-/

@[expose] public section

open Filter Topology QED.WickModel QED.Numerical.Level
open QED.Graded QED.ChainPilot QED.GradedProof.X2
namespace QED.OrderNine
noncomputable section

open QFT

theorem regulated {P : Params} (he : P.e ≠ 0) (hm : 0 < P.m) : Cutoffs P Regulated := by
  refine ⟨P.m,?_⟩
  intro M N c d hM hN _ _ hc hd
  exact ⟨1,one_pos,0,fun _ _ hg hL _ _ => ⟨he,hm,hg,hL,hM,hN,hc,hd⟩⟩

def Supply : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → Cutoffs P fun X =>
    ∀ D, lower X D → ∃ s a c b, Sources X D s a c b

theorem available_iff_supply : Available ↔ Supply := by
  constructor
  · intro h P he hm
    apply Cutoffs.zip (regulated he hm) (h P he hm)
    rintro X _ _ hx ⟨E,he⟩ D hd
    exact hx.sources hd he
  · intro h P he hm
    apply Cutoffs.zip (regulated he hm) (h P he hm)
    intro X _ _ hx hu
    obtain ⟨D,hd⟩ := hx.lower_exists
    exact (through_iff_sources hx hd).mpr (hu D hd)

/-- Choose the lower counterterms, obtain the four analytic numbers, and
control the remaining Pauli coefficient with the explicit new level.
The order of the cutoff, transfer and prescription quantifiers is unchanged. -/
def Reduced (B r : ℝ) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => ∃ D, lower X D ∧ ∃ s a c b, Sources X D s a c b ∧
      ∃ Q > 0, ∀ p' p, shell X.m Q p' p →
        Estimate rest B (η+r) X (canonical X D s a c b) p' p

theorem reduced_iff {B r : ℝ} : Reduced B r ↔ Available ∧ Band rest B r := by
  constructor
  · intro h
    constructor
    · intro P he hm
      apply Cutoffs.zip (regulated he hm) (h P he hm 1 one_pos)
      rintro X _ _ hx ⟨D,hd,s,a,c,b,hu,_⟩
      exact ⟨_,hu.renorm hx hd⟩
    · intro P he hm η hη
      apply Cutoffs.zip (regulated he hm) (h P he hm η hη)
      rintro X _ _ hx ⟨D,hd,s,a,c,b,hu,Q,hQ,hq⟩ E hE
      have hde := hx.agree_three (hu.renorm hx hd) hE
      exact ⟨Q,hQ,fun p' p hp => (estimate_rest_congr hde).mp (hq p' p hp)⟩
  · rintro ⟨ha,hr⟩ P he hm η hη
    have hs := available_iff_supply.mp ha P he hm
    apply Cutoffs.zip (Cutoffs.zip (regulated he hm) hs (K:=fun X =>
      Regulated X ∧ ∀ D, lower X D → ∃ s a c b, Sources X D s a c b)
      (fun _ _ _ u v => ⟨u,v⟩)) (hr P he hm η hη)
    rintro X _ _ ⟨hx,hu⟩ hv
    obtain ⟨D,hd⟩ := hx.lower_exists
    obtain ⟨s,a,c,b,hs⟩ := hu D hd
    exact ⟨D,hd,s,a,c,b,hs,hv _ (hs.renorm hx hd)⟩

theorem window_iff_reduced {A r : ℝ} : Window A r ↔ Reduced (A - moment 3) r :=
  window_iff_rest.trans reduced_iff.symm

theorem target_iff_reduced {A : ℝ} : Target A ↔ Reduced (A - moment 3) 0 :=
  window_iff_reduced

theorem release_reduced {B : ℝ} {b out : Ball} {width : ℚ}
    (h : Reduced B 0) (hb : b.Covers B)
    (cost : (plusIA b).accepts out = true) (tight : 2 * out.rad ≤ width) :
    Enclosed (out.mid-out.rad) (out.mid+out.rad) width := by
  obtain ⟨hd,hr⟩ := reduced_iff.mp h
  exact release_rest hd (Band.exact_iff.mp hr) hb cost tight

end
end QED.OrderNine
end
