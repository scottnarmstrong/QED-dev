/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.ProbeCharge
public import QED.FourLoop.Statement.WardTests
public import QED.FourLoop.Roster.SourceLimits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two estimates to deliver on the 73 real source parents
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign.Source


open Layout QED.ChainProof.SetCLink
namespace Probe

variable {k n : ℕ}

namespace Seven

open Matrix QED.Dirac QED.Numerical.Level QED.Numerical.Level.Ward

variable (P : Params) (D : Ct) (p v : Vec) (u w : Spin)

def sRow (i : ℕ) : Family := fun t ε =>
  sand u w (selfTerm {P with ε} (flavors P) (cleared D 2) electron
    (p + t • v) Sigma.table i)

def vRow (i : ℕ) : Family := fun t ε =>
  contract v fun μ => sand u w (childTerm {P with ε} (flavors P) (cleared D 2) electron
    (p + t • v) p μ trials (children Gamma.table) i)

def parents := serials Sigma.table

theorem along_self :
    alongS P (flavors P) (cleared D 2) 3 electron p v u w =
      ∑ i ∈ parents, sRow P D p v u w i := by
  funext t ε
  simp only [alongS,QED.Numerical.Level.Ward.Sigma,self,parents,Finset.sum_apply,sRow,sand,Matrix.sum_mulVec,dotProduct_sum]

theorem along_vertex :
    alongV P (flavors P) (cleared D 2) 3 electron p v u w =
      ∑ i ∈ parents, vRow P D p v u w i := by
  funext t ε
  simp only [alongV,Vtx,vertex,parents,Finset.sum_apply,vRow,sand,Matrix.sum_mulVec,
    dotProduct_sum,contract,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A worker may deliver a single parent. A cancellation block may include
several parents with their exact signed multiplicities. -/
def Task (J : Finset ℕ) :=
  ∀ p : Vec, Minkowski.dot p p = -P.m^2 → 0 < p 0 →
    ∀ u w : Spin, slash p *ᵥ u = -((P.m : ℂ) • u) →
      w ᵥ* slash p = -((P.m : ℂ) • w) →
        ∀ v : Vec, v = p ∨ Minkowski.dot p v = 0 →
          Tests P.e (∑ i ∈ J, sRow P D p v u w i) (∑ i ∈ J, vRow P D p v u w i)

variable {P D}

theorem Task.join {J K : Finset ℕ} (h : Task P D J) (g : Task P D K) (hd : Disjoint J K) :
    Task P D (J ∪ K) := by
  intro p hp hp0 u w hu hw v hv
  rw [Finset.sum_union hd,Finset.sum_union hd]
  exact (h p hp hp0 u w hu hw v hv).add (g p hp hp0 u w hu hw v hv)

theorem Task.central (h : Task P D parents) :
    Central P (flavors P) (cleared D 2) 3 electron := by
  intro p hp hp0 u w hu hw v hv
  rw [along_self,along_vertex]
  have ht := h p hp hp0 u w hu hw v hv
  exact ⟨ht.vanishes,ht.nearby⟩

theorem Task.sources (h : Task P D parents) (hm : 0 < P.m) {s a b : ℝ}
    (hs : SelfLimits P (flavors P) D electron s a) (hb : PhotonLimits P (flavors P) D b) :
    Sources P D s a (-(P.e*a)) b := by
  have hh := (self_iff P _ D _ _ _).mpr hs
  exact ⟨hh,h.central.charge hh hm,(photon_iff P _ D _).mpr hb⟩

end Seven

end Probe
end Campaign.Source

end
end QED.OrderNine
end
