/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsRegLimit
public import QED.FourLoop.Statement.LevelDomain
public import QED.FourLoop.SetOne.TripleTensor
import QED.GradedProof.LevelOnePhoton
import QED.LeptonProof.EmbedRelabel
import QED.WickModel.PhotonOnShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The actual order-two and order-four photon amplitudes

At spacelike momenta the two tensor limits are transverse. We use the
graded one-lepton model with physical and regulator flavours, and any
choice of counterterms renormalized through order four.
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QED.Graded QED.Chain QED.Chain.ChainB
open QED.ChainProof.HCValue QED.ChainProof.SetAKS QED.ChainProof.SetANestedAt
open QED.ChainProof.SetAPauli QED.ChainProof.SetARegLim QED.ChainPilot
open QED.TwoLoop.UnitVPLink QED.TwoLoop.VPHalf QED.TwoLoop.VPUnit QED.OrderNine
open QED.WickModel (Params)
namespace QED.ChainPilot.KS
noncomputable section

open QED.GradedProof QED.GradedProof.RPi4 QED.ChainProof
open QED.TwoLoop.VPHalfAtAssembly QED.TwoLoop.Insertion
open QED.ChainPilot.Spectral (prop Tensor join sandwich pair_merge)

structure Physical (X : Params) : Prop extends Regulated X where
  hL : X.mγ < X.Λ
  ht : X.mγ < 2*X.m

def vp (X : Params) (D : Ct) (n : ℕ) (ε : ℝ) (k : Momentum) : Tensor :=
  vacuumPolarizationPart { X with ε } (flavors X) D n k

def onePol (X : Params) (s : ℝ) := X.e^2/(4*π^2) * bubble X X s

def twoPol (X : Params) (s : ℝ) :=
  (setAPol X X.mγ X.Λ X.M₁ X.M₂ s).re

def update₃ (X : Params) (D : Ct) : Params := { X with δ₃ := X.e^2 * D.d₃ 0 }

variable {X : Params} {D : Ct}

theorem Physical.valid (h : Physical X) : Valid X X :=
  ⟨h.hm,h.he,h.h₁,h.h₂,h.hγ,h.hL⟩

theorem Physical.chain (h : Physical X) (hd : lower X D) :
    ChainAdmissible (update₃ X D) := by
  have hp := (isPhotonOnShellAt_one_iff' X (flavors X) D).mp (hd.2 1 le_rfl (by decide)).2
  exact ⟨h.hm,h.hγ,h.hΛ,h.h₁,h.h₂,h.ha,h.hb,h.he,h.hL,h.ht,
    (Lepton.Proof.isPhotonOnShell_leptonFlavors_zero_iff' (update₃ X D)
      noHeavy h.hm h.h₁ h.h₂ h.ha h.hb).mp hp⟩

theorem Physical.one_eq (h : Physical X) (hd : lower X D) {s : ℝ} (hs : 0 ≤ s) :
    -((update₃ X D).δ₃:ℂ) + (WickModel.vacuumPolarizationLoop (update₃ X D) s:ℂ) =
      (onePol X s:ℂ) := by
  have ha := h.chain hd
  rw [neg_add_eq_sub,← Complex.ofReal_sub,delta3_eq_of_admissible ha,
    vacuumPolarizationLoop_sub_zero _ (mass_ne_zero_of_admissible ha) hs]
  have hv := sum_specJ_mul_sq ha (s/(update₃ X D).m^2)
  have hm := ha.hm
  rw [show (update₃ X D).m^2*(s/(update₃ X D).m^2) = s by field_simp] at hv
  rw [hv]
  rfl

theorem Physical.vp1 (h : Physical X) (hd : lower X D) {k : Momentum}
    (hk : 0 < Minkowski.dot k k) (u v : Fin 4) :
    Tendsto (fun ε => vp X D 1 ε k u v) (𝓝[>] 0)
      (𝓝 (vpT (onePol X (Minkowski.dot k k)) 0 k u v)) := by
  have hl : -(4 * (update₃ X D).m^2) < Minkowski.dot k k := by nlinarith
  have ht := WickModel.tendsto_onePIFunction_vacuumPolarizationLoop (update₃ X D)
    h.hm h.h₁ h.h₂ h.ha h.hb hl u v
  rw [h.one_eq hd hk.le] at ht
  rw [vpT,zero_mul,add_zero]
  refine ht.congr fun ε => ?_
  unfold vp vacuumPolarizationPart
  rw [show 2*1 = 2 from rfl, onePIPart_two_photon,
    ← Lepton.Proof.onePIFunction₂_leptonFlavors_zero_polarization (update₃ X D) noHeavy]
  rfl

theorem Physical.vp2 (h : Physical X) (hd : lower X D) {k : Momentum}
    (hk : 0 < Minkowski.dot k k) (u v : Fin 4) :
    Tendsto (fun ε => vp X D 2 ε k u v) (𝓝[>] 0)
      (𝓝 (vpT (twoPol X (Minkowski.dot k k)) 0 k u v)) := by
  have ha : SetAAdm X X.M₁ X.M₂ X.c₁ X.c₂ X.mγ X.Λ D :=
    ⟨h.h₁,h.h₂,h.ha,h.hb,h.hγ,h.hΛ,h.hL,h.ht,hd⟩
  obtain ⟨A,hA⟩ := exists_isPol h.hm ha
  have hs : -(4 * X.m^2) < Minkowski.dot k k := by nlinarith
  have hr := pol_im_eq_zero X (flavors X) D leptonRep X.m h.hm (regFlavors_mass_ge ha) h.hγ h.hΛ
    leptonRep_idem (leptonFlavors_blockPV₁ X noHeavy h.ha fun j => j.elim0)
    (leptonFlavors_blockPV₂ X noHeavy h.hb fun j => j.elim0)
    (hD_of_renormalized _ _ _ hd) hA hs
  rw [vpT,zero_mul,add_zero,twoPol,setAPol_eq h.he h.hm ha hA hs,
    show ((A (Minkowski.dot k k)).re:ℂ) = A (Minkowski.dot k k) from
      Complex.ext rfl (by simpa using hr.symm)]
  exact hA k hs u v

end
end QED.ChainPilot.KS
end
