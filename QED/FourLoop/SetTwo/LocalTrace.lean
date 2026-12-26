/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalScalar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pauli projection and spatial linear forms for a doubled electron line
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Local
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPHalfAtGen
open QED.TwoLoop.CountertermLimit QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.ChainProof.CtLoB QED.ChainProof.SetCPauli QED.ChainProof.SetCMainB
open QED.GradedProof.X0 (AffPoly)
open QED.OneLoop (energyFirstIntegral denom)
open QED.ChainPilot.KS (Physical)
variable {d : Fin 2} {T : ℝ}

abbrev M4 := Matrix (Fin 4) (Fin 4) ℂ
abbrev Mat := Fin 4 → M4

theorem Reaches.sum {ι : Type} [Fintype ι] {F : ι → Field} {v : ι → ℂ}
    (h : ∀ i, Reaches (F i) (v i)) :
    Reaches (fun ε k => ∑ i, F i ε k) (∑ i, v i) := by
  refine ⟨fun he => EFInt.sum _ fun i _ => (h i).good he,
    (tendsto_finsetSum _ fun i _ => (h i).limit).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  exact (efi_sum _ fun i _ => (h i).good he).symm

theorem Reaches.trace {F : ℝ → Vec → Mat} {V : Mat}
    (m : ℝ) (p' p : Vec) (h : ∀ μ i j, Reaches (fun ε k => F ε k μ i j) (V μ i j)) :
    Reaches (fun ε k => pauliNum m p' p (F ε k)) (pauliNum m p' p V) := by
  simp_rw [pauliNum_eq_sum]
  apply Reaches.sum
  intro μ
  apply Reaches.sum
  intro i
  apply Reaches.sum
  exact fun j => (h μ i j).mul _

def side (d : Fin 2) (p' p : Vec) := if d = 0 then p else p'
def axis (d : Fin 2) (k : Vec) (μ : Fin 4) : M4 :=
  if d = 0 then gamma μ * slash k else slash k * gamma μ

def spatial (m : ℝ) (d : Fin 2) (p' p : Vec) (k : Vec) :=
  pauliNum m p' p (axis d k)

theorem spatial_zero (m : ℝ) (p' k : Vec) :
    spatial m 0 p' (restMomentum m) k = spatL m p' k :=
  pauliNum_gamma_slash _ _ _ _

theorem spatial_one (m : ℝ) (p k : Vec) :
    spatial m 1 (restMomentum m) p k = spatLO m p k :=
  pauliNum_slash_gamma _ _ _ _

def form (c : Fin 4 → ℂ) (ν : Fin 4) := (Minkowski.metric ν ν : ℂ) * c ν

theorem lower_eq (c : Fin 4 → ℂ) (k : Vec) :
    (∑ ν, (Minkowski.lower k ν : ℂ) * c ν) = affN 0 (form c) k := by
  rw [affN,zero_add]
  refine Finset.sum_congr rfl fun ν _ => ?_
  fin_cases ν <;> simp [Minkowski.lower_eq,Minkowski.metric,form]

theorem spatial_engine (m : ℝ) (d : Fin 2) (p' p : Vec) :
    Engine (spatial m d p' p) 0 := by
  have he (c : Fin 4 → ℂ) : Engine (affN 0 c) 0 :=
    ⟨continuous_affN _ _,affN_cons _ _,_,norm_affN_le _ _⟩
  fin_cases d
  · change Engine (fun k => pauliNum m p' p (fun μ => gamma μ * slash k)) 0
    simp_rw [pauliNum_gamma_slash,lower_eq]
    exact he _
  · change Engine (fun k => pauliNum m p' p (fun μ => slash k * gamma μ)) 0
    simp_rw [pauliNum_slash_gamma,lower_eq]
    exact he _
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
