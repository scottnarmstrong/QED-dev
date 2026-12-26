/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.ChainLaws

/-!
# The fixed positive-transfer step, conditional on the individual rows

A canonical projection for each row suffices. The normalization and the
other on-shell pairs are taken care of here, at every insertion count.
-/

@[expose] public section
open Filter Topology QED.WickModel QED.OrderNine QED.ChainProof
open scoped Real
namespace QED.ChainPilot.Words
open Kernels

noncomputable def scaled (n : ℕ) (P : Params) (F : ℂ × ℂ) :=
  (4 * (π:ℂ)^2)^(n+1) * F.2 / (P.e:ℂ)^(2*(n+1))

theorem scaled_three (P : Params) (F : ℂ × ℂ) :
    scaled 3 P F = observable P F := by
  unfold scaled observable
  ring

variable {n : ℕ} {T : Catalogue n} {P : Params}

theorem Laws.fixed (h : Laws T P) (hA : ChainAdmissible P) :
    ∃ Q₀ > 0, ∀ p' p, shell P.m Q₀ p' p →
      ∃ V F, lim (n := n) P p' p V ∧ OneLoop.IsFormFactorPair P.e P.m p' p V F ∧
        scaled n P F = (scalar P n (Minkowski.dot (p'-p) (p'-p)) : ℂ) := by
  obtain ⟨Q₀,hQ₀,hQ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.projected hA.hm)
  refine ⟨Q₀,hQ₀,?_⟩
  rintro p' p ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have hp : IsPairQ P.m p' p := ⟨h₁,h₂,h₃,h₄,h₅⟩
  have H := h.family hA.hm
  obtain ⟨V,hV⟩ := H.exists' p' p hp
  obtain ⟨F,hF,_⟩ := OneLoop.existsUnique_isFormFactorPair_of_mirror hA.he hA.hm.ne'
    h₁ h₂ h₅ (H.isLittleGroupCovariant hp hV) (H.isMirrorSymmetric_of_mirrorRel (mirror_limit T P (chainFlavors P)) hp hV)
  refine ⟨V,F,hV,hF,?_⟩
  have hproj := hQ (show Minkowski.dot (p'-p) (p'-p) ∈ Set.Ioo 0 Q₀ from ⟨h₅,h₆⟩)
  have h₂' := congrArg Prod.snd (OneLoop.eq_formFactorProj_of_isFormFactorPair
    hA.he hA.hm.ne' h₁ h₂ h₅ hF)
  simp only at h₂'
  rw [scaled,h₂',H.formFactorProj₂_eq_pauliAtCanonical hp hV,hproj,scalar]
  push_cast
  ring

/-- The target at fixed regulators involves the full signed chain, without
any graded counterterm existence hypothesis. -/
theorem conditional_moment (T : Catalogue n) (law : ∀ P, ChainAdmissible P → Laws T P)
    (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∃ δ > 0, ∃ L : ℝ, ∀ P : Params, ChainAdmissible P →
      R < P.M₁/P.m → R < P.M₂/P.m → P.mγ/P.m < δ → L < P.Λ/P.m →
      ∃ Q₀ > 0, ∀ p' p, shell P.m Q₀ p' p →
        ∃ V F, lim (n := n) P p' p V ∧ OneLoop.IsFormFactorPair P.e P.m p' p V F ∧
          ‖scaled n P F - (moment n:ℂ)‖ < η := by
  obtain ⟨R,δ,hδ,L,h⟩ := scalar_limit n η hη
  refine ⟨R,δ,hδ,L,fun P hA ha hb hc hd => ?_⟩
  obtain ⟨U,hu,hU⟩ := (law P hA).fixed hA
  obtain ⟨V,hv,hV⟩ := h P hA ha hb hc hd
  refine ⟨min U V,lt_min hu hv,?_⟩
  rintro p' p ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  rw [lt_min_iff] at h₆
  obtain ⟨W,F,hW,hF,he⟩ := hU p' p ⟨h₁,h₂,h₃,h₄,h₅,h₆.1⟩
  refine ⟨W,F,hW,hF,?_⟩
  rw [he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hV _ h₅ h₆.2

end QED.ChainPilot.Words
end
