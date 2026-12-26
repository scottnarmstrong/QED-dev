/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.FeedTests
public import QED.GradedProof.SE2RealFinal
public import QED.GradedProof.VP2RealFinal
public import QED.GradedProof.V5ZeroInput
public import QED.GradedProof.GEx2Inputs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real lower readings at each auxiliary scheme, including the self-energy derivative
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded QED.Numerical.Level
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
open QED.ChainProof.SetCLink QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration

namespace QED.OrderNine.Campaign.Source.Reduction
noncomputable section

open VertexReduction


variable {nf na N k l : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ}


open QED.GradedProof QED.GradedProof.RPi4

def Allowed (D : Ct) :=
  ∀ f, D.d₁ f 0 = D.d₁ (leptonRep f) 0 ∧
    D.d₂ f 0 = D.d₂ (leptonRep f) 0 ∧ D.dm f 0 = D.dm (leptonRep f) 0

theorem off_ok : Allowed off := fun _ => ⟨rfl,rfl,rfl⟩

variable {P : Params} {D : Ct}

theorem ordinary_ok (hd : lower P D) :
    Allowed (ordinary P.e (cleared D 2)) := by
  intro f
  obtain ⟨_,hf,hm⟩ := hd.1 f 0 (by decide)
  simp [ordinary,patch,Charge.Change.patch,cleared,replaceAt,Counterterms.withLevel,hf,hm]

theorem shifted_ok (m : ℕ) (hd : lower P D) :
    Allowed (shifted m P.e (cleared D 2)) := by
  intro f
  obtain ⟨h₀,_,_⟩ := hd.1 f 0 (by decide)
  obtain ⟨h₁,hf,hm⟩ := hd.1 f 1 (by decide)
  simp [shifted,patch,Charge.Change.patch,cleared,replaceAt,Counterterms.withLevel,h₀,h₁,hf,hm]

variable (hp : Regulated P)
include hp

theorem masses : ∀ f, P.m ≤ (OrderNine.flavors P).mass f :=
  le_leptonFlavors_mass P noHeavy hp.h₁ hp.h₂
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)

theorem pv : ∑ f, (OrderNine.flavors P).coeff f = 0 :=
  leptonFlavors_sum_coeff P noHeavy hp.ha (fun j => j.elim0)

theorem pv_mass : ∑ f, (OrderNine.flavors P).coeff f * (OrderNine.flavors P).mass f ^ 2 = 0 :=
  leptonFlavors_sum_coeff_mass P noHeavy hp.hb (fun j => j.elim0)

theorem two_self (D : Ct) : ∃ d, S P.m (sigma2 P D) d := by
  obtain ⟨r,hr,A,B,hlim,s,a,hv,hd⟩ :=
    GEx2.exists_seData P (OrderNine.flavors P) (cleared D 1) electron hp.hm (masses hp)
      hp.hγ hp.hΛ (pv hp) (pv_mass hp)
        (SE2Real.seReal P _ _ _ P.m hp.hm (masses hp) hp.hγ hp.hΛ (pv hp) (pv_mass hp))
  exact ⟨(s,a),r,hr,A,B,hlim,hv,hd⟩

theorem two_charge (D : Ct) : ∃ c, V P.m (gamma2 P D) c :=
  V5Zero.vertexZeroInput P (OrderNine.flavors P) (cleared D 1) electron P.m hp.hm (masses hp)
    hp.hγ hp.hΛ (pv hp) (pv_mass hp)

theorem two_light (D : Ct) (hd : Allowed D) : ∃ b, B (pi2 P D) b := by
  have h₁ := leptonFlavors_blockPV₁ P noHeavy hp.ha (fun j => j.elim0)
  have h₂ := leptonFlavors_blockPV₂ P noHeavy hp.hb (fun j => j.elim0)
  have h : Allowed (cleared D 1) := fun f => hd f
  exact GEx2.exists_vpData P (OrderNine.flavors P) (cleared D 1) leptonRep hp.hm (masses hp)
    hp.hγ hp.hΛ leptonRep_idem h₁ h₂ h
    (VP2Real.vpReal P _ _ leptonRep P.m hp.hm (masses hp) hp.hγ hp.hΛ leptonRep_idem h₁ h₂ h)

end
end QED.OrderNine.Campaign.Source.Reduction
end
