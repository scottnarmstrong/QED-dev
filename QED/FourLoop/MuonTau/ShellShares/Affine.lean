module

public import QED.FourLoop.MuonTau.Links
public import QED.GradedProof.LeptonFamilies.Leptons
import Mathlib.Tactic.LinearCombination

/-! The tree response of a level-two share for arbitrary lepton flavours. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open Shares
open Numerical.Level (cleared)
open ChainPilot.Marked.Coil.Panel.Ports (Balance.derivative)
open ChainProof.SetCRegDisp (seShellVal)

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

theorem Physical.share_admissible (hp : Physical P H) :
    LeptonFamilies.Admissible P (leptonFlavors P H) Graded.leptonRep :=
  LeptonFamilies.admissible_leptonFlavors hp.hm hp.photon (hp.photon.trans hp.ordered)
    hp.electron.first hp.electron.second hp.heavy (fun i => (hp.pairs i).first)
    (fun i => (hp.pairs i).second) hp.electron.charge hp.electron.mass
    (fun i => (hp.pairs i).charge) (fun i => (hp.pairs i).mass)

theorem twoLoop_share_iff (s : ℝ × ℝ × ℝ) :
    IsTwoLoopVPShareOnShell P (leptonFlavors P H) D s ↔
      Share P (leptonFlavors P H) D selfA vertexA s := Iff.rfl

theorem chain_share_iff (s : ℝ × ℝ × ℝ) :
    IsVPChainTwoShareOnShell P (leptonFlavors P H) D s ↔
      Share P (leptonFlavors P H) D selfC vertexC s := Iff.rfl

/-- The shell equations with the tree response included characterize the triple
read from the dressed photon line. -/
theorem share_iff_of_readings {S : Selection 1 0} {V : Selection 1 1}
    {R : ℝ → ℝ} (he : P.e ≠ 0) (hm : 0 < P.m)
    (hs : Proper S) (hv : Proper V)
    (hS : SelfReading P (leptonFlavors P H) (cleared D 2) S (leptonFlavors P H).openLine
      (-(P.e ^ 6 * P.m * seShellVal R P.m / (128 * Real.pi ^ 6)))
      (P.e ^ 6 * Balance.derivative P R / (128 * Real.pi ^ 6)))
    (hV : ChargeReading P (leptonFlavors P H) (cleared D 2) V (leptonFlavors P H).openLine
      (-(P.e ^ 7 * Balance.derivative P R / (128 * Real.pi ^ 6))))
    (s : ℝ × ℝ × ℝ) :
    Share P (leptonFlavors P H) D S V s ↔ s = shareOf P R := by
  have hmass : (leptonFlavors P H).mass (leptonFlavors P H).openLine = P.m := rfl
  rw [share_iff hs hv (hmass.symm ▸ hm) hS hV, hmass]
  have hr : (128 * Real.pi ^ 6 : ℝ) ≠ 0 := by positivity
  have h₆ := pow_ne_zero 6 he
  have h₇ := pow_ne_zero 7 he
  constructor
  · rintro ⟨⟨h₂, hₘ⟩, h₁⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change s.1 = Balance.derivative P R / (128 * Real.pi ^ 6)
      apply mul_left_cancel₀ h₇
      linear_combination h₁
    · change s.2.1 = Balance.derivative P R / (128 * Real.pi ^ 6)
      apply mul_left_cancel₀ h₆
      linear_combination h₂
    · change s.2.2 = (Balance.derivative P R - seShellVal R P.m) / (128 * Real.pi ^ 6)
      apply mul_left_cancel₀ (mul_ne_zero h₆ hm.ne')
      linear_combination hₘ
  · rintro rfl
    simp only [shareOf]
    constructor
    · constructor <;> ring
    · ring

end QED.FourLoop.MuonTau

end
