/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DriveGrowth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Resolve Pauli–Villars differences before assigning powers to the two photon lines
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance
open QED.ChainPilot.Mixed (realize)
variable {L : ℕ} {ι : Type} [Fintype ι]
open scoped Classical

def jump (P : Params) := (P.Λ:ℂ)^2 - (P.mγ:ℂ)^2
def least (P : Params) := min P.mγ P.Λ

def ordinary (P : Params) (i : Fin L) (a b : Id) : Factor L where
  u := basis (.inl i)
  N := fun _ => (1/I) * jump P * eta a b
  ms := [P.mγ,P.Λ]
  b := 1
  M := least P
  d := 0

def marked (P : Params) (i : Fin L) (a b : Id) : Factor L where
  u := basis (.inl i)
  N := fun k => (1/I) * Photon.alpha P * jump P ^ 2 * transverse k a b
  ms := [P.mγ,P.Λ,P.mγ,P.Λ]
  b := 1
  M := least P
  d := 2

theorem photon_bounds (hp : Regulated P) :
    4*delta P ≤ least P ∧ (least P)^2 ≤ P.mγ^2 ∧ (least P)^2 ≤ P.Λ^2 := by
  have hd := Coil.width hp
  have h := (lt_min hp.hγ hp.hΛ).le
  unfold least
  exact ⟨by linarith [hd.1,hd.2.2],
    pow_le_pow_left₀ h (min_le_left _ _) _,pow_le_pow_left₀ h (min_le_right _ _) _⟩

variable {w : CLoops L} (i : Fin L) (a b : Id)

theorem ordinary_ok (hp : Regulated P) : Factor.Valid P (ordinary P i a b) := by
  obtain ⟨h,h₁,h₂⟩ := photon_bounds hp
  refine ⟨one_pos,?_,fun _ => photon_at hp _ _ i h,Nat.zero_le _,Growth.const _⟩
  intro m hm
  simp only [ordinary,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact h₁
  exact h₂

theorem marked_ok (hp : Regulated P) : Factor.Valid P (marked P i a b) := by
  obtain ⟨h,h₁,h₂⟩ := photon_bounds hp
  refine ⟨one_pos,?_,fun _ => photon_at hp _ _ i h,(by decide : 2 ≤ 8),(Growth.trans a b).scalar _⟩
  intro m hm
  simp only [marked,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact h₁
  · exact h₂
  · exact h₁
  exact h₂

theorem resolvent (h : Safe P ε w) :
    diff P ε (w i) = jump P * ((denC P.mγ ε (w i))⁻¹ * (denC P.Λ ε (w i))⁻¹) := by
  have he : jump P = denC P.Λ ε (w i) - denC P.mγ ε (w i) := by
    unfold jump denC
    ring
  rw [diff,he]
  have h₁ := (h i).1
  have h₂ := (h i).2
  field_simp

theorem ordinary_apply (h : Safe P ε w) (p' p : Vec) :
    (ordinary P i a b).eval p' p ε w = light P ε (w i) a b := by
  simp only [Factor.eval,ordinary,apply_basis,dProdC,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,one_mul,light,resolvent i h]
  ring

theorem marked_apply (h : Safe P ε w) (p' p : Vec) :
    (marked P i a b).eval p' p ε w = singly P ε (w i) a b := by
  simp only [Factor.eval,marked,apply_basis,dProdC,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,one_mul,singly,resolvent i h]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
end
