/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsIntegrated

/-!
# A numerical theorem for the nested mixed vertex

The outer loop is an energy-first Minkowski integral. At positive prescription
the input consists of the two orders of the fully graded photon two-point parts.
The existence of counterterms through level two is part of the conclusion.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
open QED.ChainProof.SetASpec QED.Integration.Feynman QED.ChainPilot.Spectral
open QED.Graded QED.GradedProof.RPi4 QED.OrderNine QED.ChainPilot.Dispersion
namespace QED.ChainPilot.KS
noncomputable section


variable {P : Params} {Y : Amplitude} {A B : ℝ}

def controlAt (Y : Amplitude) (X : Params) (G : ℂ → Prop) : Prop :=
  (∃ D, OrderNine.lower X D) ∧
    ∀ D, OrderNine.lower X D → ∃ Q > 0, ∀ p' p, shell X.m Q p' p →
      (∃ V, Approaches (Y X D p' p) V) ∧
      ∀ V, Approaches (Y X D p' p) V → test X p' p V G

def VertexValue (Y : Amplitude) (P : Params) (A : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → Cutoffs P fun X => controlAt Y X fun z => ‖z - (A:ℂ)‖ < η

theorem VertexValue.unique (hm : 0 < P.m) (h : VertexValue Y P A) (k : VertexValue Y P B) : A = B := by
  by_contra hn
  have hd := dist_pos.mpr hn
  let η := dist A B / 3
  have hη : 0 < η := by unfold η; positivity
  let G := fun (a : ℝ) (z : ℂ) => ‖z - (a:ℂ)‖ < η
  have hj : Cutoffs P fun X => 0 < X.m ∧ controlAt Y X (G A) ∧ controlAt Y X (G B) :=
    (h _ hη).zip (k _ hη) fun _ _ he ha hb => ⟨he.symm ▸ hm,ha,hb⟩
  obtain ⟨X,hX,⟨⟨D,hD⟩,ha⟩,_,hb⟩ := hj.witness hm
  obtain ⟨S,hS,hs⟩ := ha D hD
  obtain ⟨T,hT,ht⟩ := hb D hD
  obtain ⟨v,w,hvw,hvw'⟩ := OrderNine.pair hX hS hT
  obtain ⟨⟨V,hV⟩,h₁⟩ := hs v w hvw
  obtain ⟨⟨F,hF⟩,h₂⟩ := h₁ V hV
  have h₃ := h₂ F hF
  have h₄ := ((ht v w hvw').2 V hV).2 F hF
  have hu := dist_triangle (A:ℂ) (observable X F) (B:ℂ)
  rw [dist_eq_norm (A:ℂ) (B:ℂ),← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm,
    dist_comm (A:ℂ),dist_eq_norm (observable X F) _,dist_eq_norm (observable X F) _] at hu
  dsimp [G,η] at h₃ h₄
  linarith

theorem block (h : ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue Y P A) : Block Y A := by
  intro X he hm η hη
  have hc := h X he hm _ hη
  apply hc.zip hc
  intro P _ _ hh _ D hd
  obtain ⟨T,hT,ht⟩ := hh.2 D hd.lower
  refine ⟨T,hT,fun p' p hs => ?_⟩
  obtain ⟨⟨V,hV⟩,h₁⟩ := ht p' p hs
  obtain ⟨⟨F,hF⟩,h₂⟩ := h₁ V hV
  exact ⟨V,F,hV,hF,h₂ F hF⟩

theorem nested (he : P.e ≠ 0) (hm : 0 < P.m) : VertexValue mixedVertex P mixed := by
  intro η hη
  apply Cutoffs.zip (physical he hm) (scalar_limit he hm hη)
  rintro X _ _ ⟨hX,heq⟩ ⟨T,hT,ht⟩
  rw [← heq] at ht
  refine ⟨hX.toRegulated.lower_exists,fun D hd => ⟨T,hT,?_⟩⟩
  rintro p' p ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have hs : IsPairQ X.m p' p := ⟨h₁,h₂,h₃,h₄,h₅⟩
  obtain ⟨ha,hb⟩ := hX.exact hd hs
  refine ⟨ha,fun V hv => ⟨(hb V hv).1.exists,fun F hf => ?_⟩⟩
  dsimp only
  rw [(hb V hv).2 F hf,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact ht _ h₅ h₆

theorem mixed_block : Block mixedVertex mixed := block fun _ => nested

theorem certified_nested_vertex (he : P.e ≠ 0) (hm : 0 < P.m) :
    (∃! A : ℝ, VertexValue mixedVertex P A) ∧
    ∀ A, VertexValue mixedVertex P A →
      (0.01532528290201293 < A ∧ A < 0.01532528290201343) ∧ Block mixedVertex A := by
  have h := nested he hm
  refine ⟨⟨_,h,fun _ hu => hu.unique hm h⟩,fun A hA => ?_⟩
  rw [hA.unique hm h]
  exact ⟨enclosure,mixed_block⟩
end
end QED.ChainPilot.KS
end
