/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixResult
public import QED.FourLoop.Statement.OrderNineWard
import QED.Algebra.FormFactorProjector
import QED.LeptonProof.HMAssemblyAux
import QED.LeptonProof.EmbedRelabel
import Mathlib.Tactic.Linarith

/-!
# Two proved terms of the electron vertex

Both terms can be defined separately or together using only the first
two counterterm levels. This prevents a possible vacuous assertion
through an extension whose existence has yet to be shown.
-/

@[expose] public section

open Filter Topology QED.WickModel QED.Numerical.Level
open QED.Graded QED.ChainPilot QED.GradedProof.X2
namespace QED.OrderNine
noncomputable section
open KS QFT

open QED.ChainProof QED.ChainPilot.Words

variable {Y Z : Amplitude} {P : Params} {D : Ct} {A B a b : ℝ} {p' p : Momentum}

theorem Estimate.tested {G : ℂ → Prop} (he : P.e ≠ 0) (hm : 0 < P.m)
    {Q : ℝ} (hp : shell P.m Q p' p) (h : Estimate Y A a P D p' p)
    (g : ∀ z, ‖z - (A:ℂ)‖ < a → G z) :
    (∃ V, Approaches (Y P D p' p) V) ∧ ∀ V, Approaches (Y P D p' p) V → test P p' p V G := by
  obtain ⟨V,F,hV,hF,hA⟩ := h
  refine ⟨⟨V,hV⟩,fun W hW => ?_⟩
  have hw : W = V := by
    funext μ
    exact Matrix.ext fun i j => tendsto_nhds_unique (hW μ i j) (hV μ i j)
  subst W
  refine ⟨⟨F,hF⟩,fun H hH => ?_⟩
  have proj := @OneLoop.eq_formFactorProj_of_isFormFactorPair P.e P.m he hm.ne' p' p
    hp.1 hp.2.1 hp.2.2.2.2.1 V
  rw [(proj hH).trans (proj hF).symm]
  exact g _ hA

theorem Estimate.plus (h : Estimate Y A a P D p' p) (k : Estimate Z B b P D p' p) :
    Estimate (Y+Z) (A+B) (a+b) P D p' p := by
  obtain ⟨V,F,hV,hF,hA⟩ := h
  obtain ⟨W,G,hW,hG,hB⟩ := k
  refine ⟨V+W,F+G,fun μ i j => (hV μ i j).add (hW μ i j),
    Lepton.Proof.HM.isFormFactorPair_add hF hG,?_⟩
  rw [show observable P (F+G) - ((A+B:ℝ):ℂ) =
    observable P F - (A:ℂ) + (observable P G - (B:ℂ)) by
      simp only [observable,Prod.snd_add,mul_add,add_div,Complex.ofReal_add]
      abel]
  exact (norm_add_le _ _).trans_lt (add_lt_add hA hB)

theorem Estimate.negative (h : Estimate Y A a P D p' p) :
    Estimate (-Y) (-A) a P D p' p := by
  obtain ⟨V,F,hV,hF,ha⟩ := h
  refine ⟨-V,-F,fun μ i j => (hV μ i j).neg,?_,?_⟩
  · simpa only [neg_one_smul] using Lepton.Proof.HM.isFormFactorPair_smul (-1 : ℂ) hF
  · simpa only [observable, Prod.snd_neg, mul_neg,neg_div,Complex.ofReal_neg,
      neg_sub_neg,norm_sub_rev] using ha

def CloseAt (Y : Amplitude) (A a : ℝ) (P : Params) (D : Ct) : Prop :=
  ∃ Q > 0, ∀ p' p, shell P.m Q p' p → Estimate Y A a P D p' p

theorem CloseAt.plus (h : CloseAt Y A a P D) (k : CloseAt Z B b P D) :
    CloseAt (Y+Z) (A+B) (a+b) P D := by
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨V,hV,hv⟩ := k
  refine ⟨min U V,lt_min hU hV,?_⟩
  rintro p' p ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  rw [lt_min_iff] at h₆
  exact (hu _ _ ⟨h₁,h₂,h₃,h₄,h₅,h₆.1⟩).plus (hv _ _ ⟨h₁,h₂,h₃,h₄,h₅,h₆.2⟩)

theorem CloseAt.negative (h : CloseAt Y A a P D) : CloseAt (-Y) (-A) a P D := by
  obtain ⟨Q,hQ,hq⟩ := h
  exact ⟨Q,hQ,fun _ _ hs => (hq _ _ hs).negative⟩

def LowerBounded (Y : Amplitude) (A : ℝ) (P : Params) : Prop :=
  ∀ η : ℝ, 0 < η → Cutoffs P fun X => ∀ D, lower X D → CloseAt Y A η X D

theorem lower_iff (he : P.e ≠ 0) (hm : 0 < P.m) :
    LowerBounded Y A P ↔ VertexValue Y P A := by
  constructor
  · intro h η hη
    apply Cutoffs.zip (regulated he hm) (h η hη)
    intro X _ _ hx hd
    refine ⟨hx.lower_exists,fun D hl => ?_⟩
    obtain ⟨Q,hQ,hq⟩ := hd D hl
    exact ⟨Q,hQ,fun p' p hp => (hq _ _ hp).tested hx.he hx.hm hp (fun _ e => e)⟩
  · intro h η hη
    apply Cutoffs.zip (h η hη) (h η hη)
    intro X _ _ hc _ D hd
    obtain ⟨Q,hQ,hq⟩ := hc.2 D hd
    refine ⟨Q,hQ,fun p' p hs => ?_⟩
    obtain ⟨⟨V,hv⟩,ht⟩ := hq _ _ hs
    obtain ⟨⟨F,hf⟩,hg⟩ := ht V hv
    exact ⟨V,F,hv,hf,hg _ hf⟩

theorem LowerBounded.plus (h : LowerBounded Y A P) (k : LowerBounded Z B P) :
    LowerBounded (Y+Z) (A+B) P := by
  intro η hη
  apply Cutoffs.zip (h _ (half_pos hη)) (k _ (half_pos hη))
  intro X _ _ h₁ h₂ D hd
  simpa only [add_halves] using (h₁ _ hd).plus (h₂ _ hd)

theorem triple_lower (he : P.e ≠ 0) (hm : 0 < P.m) : LowerBounded triple (moment 3) P := by
  intro η hη
  obtain ⟨R,δ,hδ,L,h⟩ := conditional_moment Eight.table Spectral.Path.laws η hη
  refine ⟨R*P.m,?_⟩
  intro M₁ M₂ a b h₁ h₂ h₁' h₂' ha hb
  refine ⟨min (δ*P.m) (2*P.m),lt_min (mul_pos hδ hm) (by positivity),max (L*P.m) (2*P.m),?_⟩
  intro mγ Λ hγ hL hγ' hL' D hd
  rw [lt_min_iff] at hγ'
  rw [max_lt_iff] at hL'
  let X := { P with M₁,M₂,c₁ := a,c₂ := b,mγ,Λ }
  have hph := (hm_conditions X noHeavy D hm hγ hL hd).2.2
  have hA : ChainAdmissible (hmParams X D) := ⟨hm,hγ,hL,h₁,h₂,ha,hb,he,hγ'.2.trans hL'.2,hγ'.2,
    (Lepton.Proof.isPhotonOnShell_leptonFlavors_zero_iff' (hmParams X D) noHeavy hm h₁ h₂ ha hb).1 hph⟩
  obtain ⟨Q,hQ,hpair⟩ := h _ hA ((lt_div_iff₀ hm).mpr h₁') ((lt_div_iff₀ hm).mpr h₂')
    ((div_lt_iff₀ hm).mpr hγ'.1) ((lt_div_iff₀ hm).mpr hL'.1)
  refine ⟨Q,hQ,fun p' p hp => ?_⟩
  obtain ⟨V,F,hV,hF,hv⟩ := hpair p' p hp
  rw [scaled_three] at hv
  refine ⟨V,F,?_,hF,hv⟩
  intro μ i j
  simp only [triple_eq]
  exact hV μ i j

def knownPart : Amplitude := triple + Mixed.selected
def knownValue : ℝ := moment 3 + mixed

theorem known_lower (he : P.e ≠ 0) (hm : 0 < P.m) : LowerBounded knownPart knownValue P :=
  (triple_lower he hm).plus ((lower_iff he hm).mpr (Mixed.mixed_value he hm))

theorem known_bounds :
    0.0162021487609029199 < knownValue ∧ knownValue < 0.0162021487609034211 := by
  unfold knownValue
  constructor <;> linarith [eight_bounds.1,eight_bounds.2,KS.enclosure.1,KS.enclosure.2]

theorem certified_pair (he : P.e ≠ 0) (hm : 0 < P.m) :
    (∃! A : ℝ, VertexValue knownPart P A) ∧
    ∀ A, VertexValue knownPart P A →
      (0.0162021487609029199 < A ∧ A < 0.0162021487609034211) ∧ Block knownPart A := by
  have h := (lower_iff he hm).mp (known_lower he hm)
  refine ⟨⟨_,h,fun _ hA => hA.unique hm h⟩,fun A hA => ?_⟩
  rw [hA.unique hm h]
  exact ⟨known_bounds,solved.add Mixed.mixed_block⟩

end
end QED.OrderNine
end
