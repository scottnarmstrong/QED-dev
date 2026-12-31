module

public import QED.FourLoop.MuonTau.ReduceIa.Amplitude
public import QED.FourLoop.MuonTau.ReduceIa.Vertex
public import QED.FourLoop.MuonTau.ReduceIa.Scalar
public import QED.FourLoop.SetOne.BubbleNested
import QED.WickModel.LszPhotonLeg

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open QED.WickModel (Params vacuumPolarizationLoop vacuumPolarizationIntegrand)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.ChainProof QED.ChainProof.HCValue
open QED.ChainPilot.Spectral QED.ChainPilot.Spectral.Path

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

/-- A complete PV block, with the common charge and prescription. -/
def blockParams (P : Params) (H : Fin n → HeavyLepton) : Option (Fin n) → Params
  | none => P
  | some i => { P with
      m := (H i).m
      M₁ := (H i).M₁
      M₂ := (H i).M₂
      c₁ := (H i).c₁
      c₂ := (H i).c₂ }

/-- Each block separately has both PV cancellations and positive masses. -/
theorem block_regular (hp : Fermions P H) (he : 0 < P.ε) (i : Option (Fin n)) :
    QED.ChainPilot.Energy.Regular (blockParams P H i) := by
  cases i with
  | none =>
    exact ⟨hp.hm, hp.electron.first, hp.electron.second, hp.electron.charge, hp.electron.mass, he⟩
  | some i =>
    exact ⟨hp.hm.trans (hp.heavy i), (hp.pairs i).first, (hp.pairs i).second,
      (hp.pairs i).charge, (hp.pairs i).mass, he⟩

/-- The full bubble is a sum over complete PV blocks before any energy integration. -/
theorem flavorBubble_blocks (P : Params) (H : Fin n → HeavyLepton)
    (k q : Vec) (a : QED.ChainPilot.Spectral.Pair) :
    flavorBubble P (leptonFlavors P H) k q a =
      ∑ i : Option (Fin n), vacuumPolarizationIntegrand (blockParams P H i) P.ε k q a.1 a.2 := by
  rw [flavorBubble, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, mul_add]
  simp only [blockParams]
  simp_rw [bubble_eq]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

end QED.FourLoop.MuonTau
end
end
