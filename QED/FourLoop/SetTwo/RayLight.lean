/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.FeedAnalytic
public import QED.ChainProof.SetDWardSoftTensor
public import QED.ChainProof.SetDWardIntegrated
public import QED.ChainProof.SetDPauliVertex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The closed-loop vertex vanishes on the diagonal at fixed regulator masses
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


namespace Lines

open QED.GradedProof QED.GradedProof.RPi4
open SetDNest SetDLink SetDWard SetALink
open QED.TwoLoop

def hex (P : Params) (Φ : Lepton.Flavors Fields) (D : Ct) (X : External 1 1) :=
  (1/I) * ∑ i : Fin 6,
    (fermionSign (repSD i) : ℂ) * Graded.contractionValue P Φ D (repSD i) 0
      X.pOut X.pIn X.kIn X.α X.β X.μ

theorem ward_remainder (P : Params) (Φ : Lepton.Flavors Fields) (D : Ct)
    (h : IntHypA P Φ D leptonRep) (p : Momentum) (μ α β : Fin 4) :
    hex P Φ D (probeArgs p μ α β) =
      -(1/I) * (((P.ε:ℂ)*I)*jointEnergyFirstIntegral 3
        (sdModelRemainder P Φ p (p-p) (sdRaisedDirection μ) α β)) := by
  have hx := sd_summedWard_regulated P Φ D leptonRep h p p α β μ
  simp only [sub_self,Minkowski.lower,Pi.zero_apply,neg_zero,mul_zero,Complex.ofReal_zero,
    zero_mul,Finset.sum_const_zero,zero_add] at hx
  simp only [hex,probeArgs,SetDPauli.fermionSign_repSD,Int.cast_neg,Int.cast_one,neg_mul,
    one_mul,Finset.sum_neg_distrib,sub_self]
  rw [hx,mul_neg]

theorem light_zero {P : Params} {D : Ct} (hp : Regulated P) (hd : lower P D) (hm : P.mγ ≤ P.Λ)
    (p : Momentum) (hs : Minkowski.dot p p = -P.m^2) (μ α β : Fin 4) :
    Tendsto (fun ε => hex {P with ε} (OrderNine.flavors P) (cleared D 2) (probeArgs p μ α β))
      (𝓝[>] 0) (𝓝 0) := by
  have hv := sd_modelRemainder_regulator_limit_zero P (OrderNine.flavors P) p p
    (sdRaisedDirection μ) α β hp.hm hp.hγ hm (fun f => hp.hm.trans_le (masses hp f))
    hs hs (by simp [Minkowski.dot])
  have hl := hv.const_mul (-(1/I))
  rw [mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine (ward_remainder {P with ε} (OrderNine.flavors P) (cleared D 2) ?_ p μ α β).symm
  exact ⟨hε,leptonRep_idem,
    leptonFlavors_blockPV₁ P noHeavy hp.ha (fun j => j.elim0),
    leptonFlavors_blockPV₂ P noHeavy hp.hb (fun j => j.elim0),fun f => hd.1 f 0 (by decide)⟩

end Lines
end
end QED.OrderNine.Campaign.Source.Reduction
end
