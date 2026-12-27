/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisPauli
public import QED.FourLoop.SetOne.CubicLowEval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A controlled one-loop passage for the radial moment in II(b)
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Link
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip)
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open Drive (Factor additional mass spectral Growth)

def poles (P : Params) : Factor 1 where
  u := basis (.inl 0)
  N := fun _ => 1
  ms := [P.mγ,P.mγ,P.Λ,P.Λ]
  b := 1
  M := Drive.least P
  d := 0

def factors (P : Params) (T : ℝ) : Fin 2 → Factor 1 :=
  ![poles P,additional P 0 T 4]

theorem valid (hp : Regulated P) (ht : 4 ≤ T) :
    ∀ i, Factor.Valid P (factors P T i) := by
  intro i
  fin_cases i
  · obtain ⟨h,h₁,h₂⟩ := Drive.photon_bounds hp
    change Factor.Valid P (poles P)
    refine ⟨one_pos,?_,fun _ => Drive.photon_at hp _ _ 0 h,Nat.zero_le _,Growth.const _⟩
    intro m hm
    simp only [poles,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact h₁
    · exact h₁
    · exact h₂
    exact h₂
  exact Drive.additional_ok hp (large hp ht) (by norm_num : (0:ℝ) < 4) 0

def choose : Fin 2 → Bool := ![true,false]

theorem span (P : Params) (T : ℝ) :
    Spans (Drive.select choose (fun i => Drive.part (factors P T i).u)) := by
  intro x hx
  have h := hx 0
  funext j
  rw [Subsingleton.elim j 0]
  simpa [Drive.select,choose,factors,poles,basis,reading,Drive.part] using h

theorem pays (P : Params) (T : ℝ) :
    Drive.Pays (fun i => Drive.part (factors P T i).u) (Factor.power ∘ factors P T) choose choose :=
  ⟨span P T,span P T,by intro i;fin_cases i <;> simp [choose,Factor.power,factors,poles,additional]⟩

def term (P : Params) (T ε : ℝ) (k : CVec) :=
  spectral P T 4 ε k * (denC P.mγ ε k)⁻¹^2 * (denC P.Λ ε k)⁻¹^2

theorem controlled (hp : Regulated P) (ht : 4 ≤ T) :
    Drive.Controlled P (fun _ _ ε w => term P T ε (w (0:Fin 1))) := by
  have hc := Factor.product (valid hp ht) (pays P T) 1
  refine hc.congr hp fun p' p ε w _ => ?_
  simp only [Fin.prod_univ_two,factors,Matrix.cons_val_zero,Matrix.cons_val_one,
    Drive.additional_apply,term]
  simp only [Factor.eval,poles,Drive.apply_basis,dProdC,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,one_mul]
  ring
end
end QED.ChainPilot.Twin.Ward.Link
end
