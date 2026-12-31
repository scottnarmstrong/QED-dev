module

public import QED.FourLoop.MuonTau.Links
public import QED.FourLoop.SetOne.ChainCatalogue
public import QED.TotalProof.LeptonBPauli
import QED.ChainProof.SetCLinkShareTree

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open QED.WickModel (Params)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.GradedProof.X2 (hmParams hm_conditions)
open QED.TotalProof.LeptonB (Base dOf delta3_eq_dOf)
open QED.ChainPilot.Words

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- The level-zero photon subtraction in the selected family uses all of the flavours. -/
theorem ia_delta3 (hp : Physical P H) (hd : Lower P H D) :
    (hmParams P D).δ₃ = dOf P.e (leptonFlavors P H) := by
  have hb : Base (hmParams P D) H :=
    ⟨hp.hm, hp.photon, hp.photon.trans hp.ordered, hp.he, hp.ordered, hp.small,
      hp.electron.first, hp.electron.second, hp.electron.charge, hp.electron.mass,
      hp.heavy, fun i => (hp.pairs i).first, fun i => (hp.pairs i).second,
      fun i => (hp.pairs i).charge, fun i => (hp.pairs i).mass⟩
  exact delta3_eq_dOf hb (hm_conditions P H D hp.hm hp.photon
    (hp.photon.trans hp.ordered) hd).2.2

/-- At the natural order of the three-insertion chain the counterterm grading is zero. -/
theorem ia_familyVertex (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (p' p : Momentum) (ε : ℝ) :
    Graded.familyVertex { P with ε } (leptonFlavors P H) D Family.Ia.select 9 p' p =
      VPChain.vertexChain 3 { hmParams P D with ε } (leptonFlavors P H) p' p := by
  let Q : Params := { hmParams P D with ε }
  change Graded.familyVertex { P with ε } (leptonFlavors P H) D
    (fun C _ => WickModel.IsOnePI C ∧ VPChain.IsVPChain 3 C) (2 * 3 + 3) p' p = _
  rw [ChainProof.SetCLink.familyVertex_params_congr (P := { P with ε }) (Q := Q) rfl rfl rfl rfl
    (leptonFlavors P H) D (fun C _ => WickModel.IsOnePI C ∧ VPChain.IsVPChain 3 C) (2 * 3 + 3)]
  funext μ
  exact QED.ChainPilot.graded_chain_eq 3 Q (leptonFlavors P H) D rfl p' p μ

end QED.FourLoop.MuonTau
end
