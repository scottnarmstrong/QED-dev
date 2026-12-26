/-
Adapted from QED-dev, GradedProof by Scott Armstrong.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.LevelTrees

/-!
# The three analytic data for an additional level

These ask for real vacuum-polarization, mass-shell value and slope, and
zero-transfer charge data. Only the flavours fixed by the renormalization
scheme will need external-fermion data. The internal flavour sums still
range over the full regulated family.
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.Graded QED.GradedProof QED.GradedProof.GEx2
open QED.WickModel (Params Contraction IsOnePI fermionSign)
namespace QED.Numerical.Level
noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F] {n : ℕ}

def SelfData (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (n : ℕ)
    (f : F) (s a : ℝ) : Prop :=
  ∃ r > 0, ∃ A B : ℝ → ℂ,
    (∀ p : Fin 4 → ℝ, -(Φ.mass f + r) ^ 2 < Minkowski.dot p p → ∀ α β : Fin 4,
      Tendsto (fun ε : ℝ => selfEnergyPart { P with ε := ε } Φ D f n p α β) (𝓝[>] 0)
        (𝓝 ((A (Minkowski.dot p p) • Dirac.slash p
          + (B (Minkowski.dot p p) * Φ.mass f) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) α β))) ∧
    A (-Φ.mass f ^ 2) * ((-Φ.mass f : ℝ) : ℂ) + B (-Φ.mass f ^ 2) * Φ.mass f = s ∧
    HasDerivAt (shellFun A B (Φ.mass f)) (a:ℂ) (-Φ.mass f)

def PhotonData (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (n : ℕ)
    (b : ℝ) : Prop :=
  ∀ p : Fin 4 → ℝ, Minkowski.dot p p = 0 → ∀ μ ν : Fin 4,
    Tendsto (fun ε : ℝ => vacuumPolarizationPart { P with ε := ε } Φ D n p μ ν) (𝓝[>] 0)
      (𝓝 ((b * (p μ * p ν) : ℝ) : ℂ))

def ChargeData (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (n : ℕ)
    (f : F) (c : ℝ) : Prop :=
  ∀ p : Fin 4 → ℝ, Minkowski.dot p p = -Φ.mass f ^ 2 → 0 < p 0 → ∀ (μ : Fin 4)
    (u w : Fin 4 → ℂ), Dirac.slash p *ᵥ u = -((Φ.mass f : ℂ) • u) →
    w ᵥ* Dirac.slash p = -((Φ.mass f : ℂ) • w) →
    Tendsto (fun ε : ℝ => w ⬝ᵥ (vertexPart { P with ε := ε } Φ D f n p p μ *ᵥ u)) (𝓝[>] 0)
      (𝓝 ((c : ℂ) * (w ⬝ᵥ (Dirac.gamma μ *ᵥ u))))

variable {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F} {f : F} {s a b c : ℝ}

theorem self_zero : SelfData P Φ D n f 0 0 ↔ IsOnShellAt P Φ D f n := by
  simp only [SelfData, IsOnShellAt, Complex.ofReal_zero]
  exact Iff.rfl

theorem photon_zero : PhotonData P Φ D n 0 ↔ IsPhotonOnShellAt P Φ D n := by
  simp only [PhotonData, IsPhotonOnShellAt, zero_mul, Complex.ofReal_zero]

theorem charge_zero : ChargeData P Φ D n f 0 ↔ IsChargeNormalizedAt P Φ D f n := by
  simp only [ChargeData, IsChargeNormalizedAt, Complex.ofReal_zero, zero_mul]

theorem SelfData.condition (h : SelfData P Φ D n f s a) (hm : 0 < Φ.mass f) :
    IsOnShellAt P Φ D f n ↔ s = 0 ∧ a = 0 := by
  constructor
  · rintro ⟨r,hr,A,B,hlim,hv,hs⟩
    obtain ⟨r',hr',A',B',hlim',hv',hs'⟩ := h
    obtain ⟨hz,hd⟩ := (onShell_congr (eventuallyEq_of_tendsto hm hr hr' hlim hlim')).mp ⟨hv,hs⟩
    refine ⟨Complex.ofReal_eq_zero.mp (hv'.symm.trans hz),Complex.ofReal_eq_zero.mp ?_⟩
    exact hs'.unique hd
  · rintro ⟨rfl,rfl⟩
    exact self_zero.mp h

theorem PhotonData.condition (h : PhotonData P Φ D n b) : IsPhotonOnShellAt P Φ D n ↔ b = 0 := by
  constructor
  · intro h₀
    have hk := QED.Lepton.Proof.HM.dot_lightlike
    have h1 := Complex.ofReal_eq_zero.mp (tendsto_nhds_unique (h _ hk 0 0) (h₀ _ hk 0 0))
    simpa using h1
  · rintro rfl
    exact photon_zero.mp h

theorem ChargeData.condition (h : ChargeData P Φ D n f c) (hm : 0 < Φ.mass f) :
    IsChargeNormalizedAt P Φ D f n ↔ c = 0 := by
  constructor
  · intro h₀
    set p : Fin 4 → ℝ := Pi.single 0 (Φ.mass f)
    have hp : Minkowski.dot p p = -Φ.mass f ^ 2 := by simp [p,Minkowski.dot_eq]; ring
    have hp0 : 0 < p 0 := by simp [p,hm]
    obtain ⟨u,w,hu,hw,hne⟩ :=
      OneLoop.VertexLimit.exists_sandwich_gamma_zero_ne_zero hm hp hp0
    have hh := tendsto_nhds_unique (h p hp hp0 0 u w hu hw) (h₀ p hp hp0 0 u w hu hw)
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hne)
  · rintro rfl
    exact charge_zero.mp h

end
end QED.Numerical.Level
end
