/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DriveCarrier
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The extra spectral line costs zero net powers for any positive prescription scale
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

open Photon (admits scale)
variable {T c : ℝ}

def mass (P : Params) (T : ℝ) := Real.sqrt (P.m^2*T)

def additional (P : Params) (j : Fin L) (T c : ℝ) : Factor L where
  u := basis (.inl j)
  N := fun k => dotC k k
  ms := [mass P T]
  b := c
  M := mass P T
  d := 2

def spectral (P : Params) (T c ε : ℝ) (k : CVec) :=
  dotC k k * (denC (mass P T) (c * ε) k)⁻¹

theorem mass_sq (hp : Regulated P) (ht : admits P T) :
    mass P T ^ 2 = P.m^2*T :=
  Real.sq_sqrt (mul_nonneg (sq_nonneg _) (ht.pos hp).le)

theorem mass_pos (hp : Regulated P) (ht : admits P T) :
    0 < mass P T := Real.sqrt_pos.mpr (mul_pos (sq_pos_of_pos hp.hm) (ht.pos hp))

theorem additional_ok (hp : Regulated P) (ht : admits P T) (hc : 0 < c) (j : Fin L) :
    Factor.Valid P (additional P j T c) := by
  have he : 4*delta P ≤ mass P T := by
    apply Real.le_sqrt_of_sq_le
    exact ht
  refine ⟨hc,?_,fun _ => photon_at hp _ _ j he,le_rfl,Growth.square⟩
  intro m hm
  simp only [additional,List.mem_singleton] at hm
  rw [hm]
  exact le_rfl

theorem additional_apply (P : Params) (T c ε : ℝ) (p' p : Vec) (j : Fin L) (w : CLoops L) :
    (additional P j T c).eval p' p ε w = spectral P T c ε (w j) := by
  simp [Factor.eval,additional,apply_basis,dProdC,spectral]

theorem spectral_zero (hp : Regulated P) (ht : admits P T) (c : ℝ) (k : CVec) :
    spectral P T c 0 k = Photon.pole (scale P k) T := by
  have he : (mass P T/P.m)^2 = T := by
    rw [div_pow,mass_sq hp ht,mul_div_cancel_left₀ _ (sq_pos_of_pos hp.hm).ne']
  rw [spectral,mul_zero,as_pole hp.hm,he]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
end
