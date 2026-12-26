/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.LevelSolver

/-!
# All remaining content of the additional level is analytic

The three real data are necessary and sufficient. In the forward direction
a solution of the renormalization conditions determines the data for the
zeroed level by subtracting the trees. In the other direction the data
determine a unique extension.
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.Graded QED.GradedProof QED.GradedProof.GEx2
open QED.WickModel (Params Contraction IsOnePI fermionSign)
namespace QED.Numerical.Level
noncomputable section

open ChainProof.SetANestedAt
variable {F : Type} [Fintype F] [DecidableEq F] {k : ℕ}
variable {P : Params} {Φ : Lepton.Flavors F} {D E : Counterterms F} {rep : F → F}
variable {u : Readings F}

theorem Inputs.affine (h : Inputs P Φ D rep (k+1) u)
    (hm : ∀ f, rep f = f → 0 < Φ.mass f) (hd : IsRenormalizedThrough P Φ D rep (k+1))
    (z : Coeffs F) :
    IsRenormalizedThrough P Φ (replaceAt D (k+1) z) rep (k+2) ↔
      Equations P Φ rep (k+1) u z := by
  let T := replaceAt D (k+1) z
  have hlo : IsRenormalizedThrough P Φ T rep (k+1) :=
    (isRenormalizedThrough_congr (below D (k+1) z) P Φ rep).mpr hd
  have hTD : Agree T (cleared D (k+1)) (k+1) :=
    below_trans (below D _ _) (below_symm (below D _ _))
  have hS : ∀ f, rep f = f → (IsOnShellAt P Φ T f (k+2) ↔
      P.e^(2*(k+2)) * (z.1 f).2.1 = u.slope f ∧
      P.e^(2*(k+2)) * (z.1 f).2.2 * Φ.mass f = u.value f + u.slope f * Φ.mass f) := by
    intro f hf
    have hs := (h.1 f hf).1.move hTD rfl rfl
    rw [hs.condition (hm f hf)]
    simp only [T,cleared,replaceAt,Counterterms.withLevel,↓reduceIte,Prod.fst_zero,Pi.zero_apply,
      Prod.snd_zero,sub_zero]
    constructor
    · rintro ⟨a,b⟩
      have he := (sub_eq_zero.mp b).symm
      rw [← he]
      exact ⟨rfl,(sub_eq_zero.mp a).symm⟩
    · rintro ⟨a,b⟩
      rw [b,a,sub_self,sub_self]
      exact ⟨rfl,rfl⟩
  have hV : ∀ f, rep f = f → (IsChargeNormalizedAt P Φ T f (k+2) ↔
      u.charge f + P.e^(2*(k+2)+1) * (z.1 f).1 = 0) := by
    intro f hf
    rw [((h.1 f hf).2.move hTD).condition (hm f hf)]
    simp [T,cleared,replaceAt,Counterterms.withLevel]
  have hP : IsPhotonOnShellAt P Φ T (k+2) ↔ P.e^(2*(k+2)) * z.2 = -u.photon := by
    rw [(h.2.move hTD).condition]
    simp only [T,cleared,replaceAt,Counterterms.withLevel,↓reduceIte,Prod.snd_zero,sub_zero]
    constructor <;> intro hp <;> linarith
  constructor
  · intro hR
    obtain ⟨hF,hA⟩ := hR.2 (k+2) (by omega) le_rfl
    refine ⟨fun f => ?_,fun f hf => ⟨(hS f hf).mp (hF f hf).1,
      (hV f hf).mp (hF f hf).2⟩,hP.mp hA⟩
    have hs := hR.1 f (k+1) (by omega)
    simp only [replaceAt,Counterterms.withLevel,↓reduceIte] at hs
    exact Prod.ext hs.1 (Prod.ext hs.2.1 hs.2.2)
  · rintro ⟨hc,hF,hA⟩
    refine ⟨fun f i hi => ?_,fun j hj hj' => ?_⟩
    · by_cases he : i = k+1
      · simp only [replaceAt,Counterterms.withLevel,he,↓reduceIte,← hc f,and_self]
      · exact hlo.1 f i (by omega)
    · by_cases he : j = k+2
      · subst j
        exact ⟨fun f hf => ⟨(hS f hf).mpr (hF f hf).1,(hV f hf).mpr (hF f hf).2⟩,hP.mpr hA⟩
      · exact hlo.2 j hj (by omega)

theorem Inputs.solve (h : Inputs P Φ D rep (k+1) u)
    (he : P.e ≠ 0) (hm : ∀ f, rep f = f → 0 < Φ.mass f)
    (hr : ∀ f, rep (rep f) = rep f) (hd : IsRenormalizedThrough P Φ D rep (k+1))
    (z : Coeffs F) :
    IsRenormalizedThrough P Φ (replaceAt D (k+1) z) rep (k+2) ↔ z = solution P Φ rep (k+1) u :=
  (h.affine hm hd z).trans (equations_iff he hm hr z)

theorem recover (hE : IsRenormalizedThrough P Φ E rep (k+2)) (ha : Agree D E (k+1)) :
    ∃ u, Inputs P Φ D rep (k+1) u := by
  let X := cleared D (k+1)
  have hXE : Agree X E (k+1) := below_trans (below D _ _) ha
  let x := fun f => P.e^(2*(k+2)) * (X.d₂ f (k+1) - E.d₂ f (k+1))
  let y := fun f => P.e^(2*(k+2)) * (X.dm f (k+1) - E.dm f (k+1))
  obtain ⟨hf,hp⟩ := hE.2 (k+2) (by omega) le_rfl
  refine ⟨⟨fun f => 0 + x f * Φ.mass f - y f * Φ.mass f,fun f => 0-x f,
    fun f => 0 + P.e^(2*(k+2)+1) * (X.d₁ f (k+1) - E.d₁ f (k+1)),
    0 + P.e^(2*(k+2)) * (X.d₃ (k+1) - E.d₃ (k+1))⟩,fun f h => ?_,
      (photon_zero.mpr hp).move hXE⟩
  exact ⟨(self_zero.mpr (hf f h).1).move hXE rfl rfl,(charge_zero.mpr (hf f h).2).move hXE⟩

theorem extension_iff (he : P.e ≠ 0) (hm : ∀ f, rep f = f → 0 < Φ.mass f)
    (hr : ∀ f, rep (rep f) = rep f) (hd : IsRenormalizedThrough P Φ D rep (k+1)) :
    (∃! z : Coeffs F, IsRenormalizedThrough P Φ (replaceAt D (k+1) z) rep (k+2)) ↔
    (∃ u, Inputs P Φ D rep (k+1) u) := by
  constructor
  · rintro ⟨z,hz,_⟩
    exact recover hz (below_symm (below D _ z))
  · rintro ⟨u,hu⟩
    exact ⟨_,(hu.solve he hm hr hd _).mpr rfl,fun z hz => (hu.solve he hm hr hd z).mp hz⟩

end
end QED.Numerical.Level
end
