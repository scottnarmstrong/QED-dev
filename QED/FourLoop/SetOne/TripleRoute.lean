/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TripleAmplitude
public import QED.FourLoop.SetOne.TripleTable

/-!
# The routing theorem for all twenty-seven signed representatives

The equalities apply to the frozen joint energy-first integral. The
integrability of the transformed representation is proved separately by
the nested reduction in TripleReduce.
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
namespace QED.ChainPilot.Spectral
noncomputable section

open QED.ChainPilot.Words QED.ChainProof.Enum QED.TwoLoop.Routing QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration

namespace Path

variable {N n d : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
  {S : Shape n d}

variable {X : Data C n d}

theorem pull_const (c : ℂ) (f : (Fin n → Vec) → ℂ) :
    c * TwoLoop.jointEnergyFirstIntegral n f =
    TwoLoop.jointEnergyFirstIntegral n (fun ℓ => c * f ℓ) := by
  simp only [TwoLoop.jointEnergyFirstIntegral,integral_const_mul]

theorem Valid.value (h : Valid X S) (hl : loopCount C = n+1) (hs : fermionSign C = (-1)^n)
    (P : Params) (p' p : Vec) (μ i j : Index) :
    (fermionSign C : ℂ) * contractionValue₂ P C (fun _ => p') (fun _ => p) (fun _ => p'-p)
      (fun _ => i) (fun _ => j) (fun _ => μ) =
      TwoLoop.jointEnergyFirstIntegral (n+1) (raw P S p' p μ i j) := by
  rw [hs,contractionValue₂_eq_of_loopCount P hl,pull_const,← reroute p (raw P S p' p μ i j)]
  refine congrArg (TwoLoop.jointEnergyFirstIntegral _) (funext fun r => ?_)
  rw [h.forced,← h.integrand]
  push_cast
  rfl

theorem Valid.value_lepton (h : Valid X S) (hl : loopCount C = n+1) (hs : fermionSign C = (-1)^n)
    (P : Params) (p' p : Vec) (ε : ℝ) (μ i j : Index) :
    (fermionSign C : ℂ) * Lepton.contractionValue₂ {P with ε} (chainFlavors P) C
      (fun _ => p') (fun _ => p) (fun _ => p'-p) (fun _ => i) (fun _ => j) (fun _ => μ) =
      TwoLoop.jointEnergyFirstIntegral (n+1) (raw {P with ε} S p' p μ i j) := by
  have hΦ : chainFlavors P = (⟨P.mass, P.loopCoeff, 0⟩ : Lepton.Flavors (Fin 3)) := rfl
  rw [hΦ]
  exact h.value hl hs {P with ε} p' p μ i j

theorem route : WickRoute := by
  intro r
  obtain ⟨n,d,S,X,hn,hf,h⟩ := checked r
  refine ⟨n,d,S,hf,?_⟩
  intro P _ p' p _ ε _
  let R := repAt Eight.table r
  have hl : loopCount R.rep = n+1 := R.loops.trans (by omega)
  have hs : fermionSign R.rep = (-1)^n := R.sign.trans (congrArg ((-1 : ℤ)^·) (by omega))
  funext μ
  ext i j
  exact congrArg ((1/I)*·) (h.value_lepton hl hs P p' p ε μ i j)

theorem laws : TripleLaws := laws_of_route route

end Path

end
end QED.ChainPilot.Spectral
end
