/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourceThree
public import QED.FourLoop.Statement.LevelThree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The four real readings from the 326 non-tree source terms
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign.Source


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

variable {nf na k N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {g : Graded.Grading κ}

open Matrix QED.Graded QED.GradedProof.GEx2 QED.Numerical.Level

variable {F : Type} [Fintype F] [DecidableEq F]

def SelfLimits (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (f : F) (s a : ℝ) : Prop :=
  ∃ r > 0, ∃ A B : ℝ → ℂ,
    (∀ p : Fin 4 → ℝ, -(Φ.mass f + r) ^ 2 < Minkowski.dot p p → ∀ α β : Fin 4,
      Tendsto (fun ε : ℝ => selfSum { P with ε := ε } Φ D f p α β) (𝓝[>] 0)
        (𝓝 ((A (Minkowski.dot p p) • Dirac.slash p
          + (B (Minkowski.dot p p) * Φ.mass f) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) α β))) ∧
    A (-Φ.mass f ^ 2) * ((-Φ.mass f : ℝ) : ℂ) + B (-Φ.mass f ^ 2) * Φ.mass f = s ∧
    HasDerivAt (shellFun A B (Φ.mass f)) (a:ℂ) (-Φ.mass f)

def PhotonLimits (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (b : ℝ) : Prop :=
  ∀ p : Fin 4 → ℝ, Minkowski.dot p p = 0 → ∀ μ ν : Fin 4,
    Tendsto (fun ε : ℝ => photonSum { P with ε := ε } Φ D p μ ν) (𝓝[>] 0)
      (𝓝 ((b * (p μ * p ν) : ℝ) : ℂ))

def ChargeLimits (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (f : F) (c : ℝ) : Prop :=
  ∀ p : Fin 4 → ℝ, Minkowski.dot p p = -Φ.mass f ^ 2 → 0 < p 0 → ∀ (μ : Fin 4)
    (u w : Fin 4 → ℂ), Dirac.slash p *ᵥ u = -((Φ.mass f : ℂ) • u) →
    w ᵥ* Dirac.slash p = -((Φ.mass f : ℂ) • w) →
    Tendsto (fun ε : ℝ => w ⬝ᵥ (vertexSum { P with ε := ε } Φ D f p p μ *ᵥ u)) (𝓝[>] 0)
      (𝓝 ((c : ℂ) * (w ⬝ᵥ (Dirac.gamma μ *ᵥ u))))

theorem self_iff (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (f : F) (s a : ℝ) :
    SelfData P Φ (cleared D 2) 3 f s a ↔ SelfLimits P Φ D f s a := by
  simp only [SelfData,SelfLimits,self_eq]

theorem photon_iff (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (b : ℝ) :
    PhotonData P Φ (cleared D 2) 3 b ↔ PhotonLimits P Φ D b := by
  simp only [PhotonData,PhotonLimits,photon_eq]

theorem charge_iff (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (f : F) (c : ℝ) :
    ChargeData P Φ (cleared D 2) 3 f c ↔ ChargeLimits P Φ D f c := by
  simp only [ChargeData,ChargeLimits,vertex_eq]

def Limits (P : Params) (D : Ct) (s a c b : ℝ) :=
  SelfLimits P (flavors P) D electron s a ∧
  ChargeLimits P (flavors P) D electron c ∧
  PhotonLimits P (flavors P) D b

theorem source_iff (P : Params) (D : Ct) (s a c b : ℝ) :
    Sources P D s a c b ↔ Limits P D s a c b := by
  rw [Sources,Limits,self_iff,charge_iff,photon_iff]

theorem through_iff_lists {P : Params} {D : Ct} (hp : Regulated P) (hd : lower P D) :
    (∃ E, through P E) ↔ ∃ s a c b, Limits P D s a c b := by
  simp only [through_iff_sources hp hd,source_iff]

theorem Limits.formula {P : Params} {D : Ct} {s a c b : ℝ}
    (h : Limits P D s a c b) (hp : Regulated P) (hd : lower P D) (z : Coeffs Fields) :
    through P (replaceAt D 2 z) ↔ z = coeffs P s a c b :=
  ((source_iff _ _ _ _ _ _).mpr h).solve hp hd z

end Campaign.Source

end
end QED.OrderNine
end
