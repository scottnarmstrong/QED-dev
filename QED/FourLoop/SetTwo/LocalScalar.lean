/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UnityTwice
public import QED.ChainProof.SetCRegDispCtLoBDec
public import QED.ChainProof.SetCRegDispCtLoBXV
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Energy-first limits with a fifth photon pole, including coincident masses
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Local
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPHalfAtGen
open QED.TwoLoop.CountertermLimit QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.ChainProof.CtLoB QED.ChainProof.SetCPauli QED.ChainProof.SetCMainB
open QED.GradedProof.X0 (AffPoly)
open QED.OneLoop (energyFirstIntegral denom)
open QED.ChainPilot.KS (Physical)
variable {d : Fin 2} {T : ℝ}

structure Shell (P : Params) (p' p : Vec) : Prop where
  left : Minkowski.dot p' p' = -P.m ^ 2
  right : Minkowski.dot p p = -P.m ^ 2
  outPos : 0 < p' 0
  inPos : 0 < p 0
  transfer : 0 < Minkowski.dot (p'-p) (p'-p)

abbrev Field := ℝ → Vec → ℂ

structure Reaches (F : Field) (z : ℂ) : Prop where
  good : ∀ {ε}, 0 < ε → EFInt (F ε)
  limit : Tendsto (fun ε => energyFirstIntegral (F ε)) (𝓝[>] 0) (𝓝 z)

namespace Reaches
variable {F G : Field} {w : ℂ}

theorem add (hf : Reaches F z) (hg : Reaches G w) :
    Reaches (fun ε k => F ε k + G ε k) (z+w) := by
  refine ⟨fun he => (hf.good he).add (hg.good he), (hf.limit.add hg.limit).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  exact (efi_add (hf.good he) (hg.good he)).symm

theorem mul (hf : Reaches F z) (c : ℂ) :
    Reaches (fun ε k => c * F ε k) (c*z) :=
  ⟨fun he => (hf.good he).const_mul c, by
    simp_rw [efi_const_mul]
    exact hf.limit.const_mul c⟩

theorem vanish (hf : Reaches F z) :
    Reaches (fun ε k => (ε:ℂ) * I * F ε k) 0 := by
  have he : Tendsto (fun ε : ℝ => (ε:ℂ)*I) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => (ε:ℂ)*I) := by fun_prop
    simpa only [ofReal_zero,zero_mul] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  refine ⟨fun h => (hf.good h).const_mul _, ?_⟩
  simp_rw [efi_const_mul]
  simpa only [zero_mul] using he.mul hf.limit

theorem changeFn (hf : Reaches F z) (h : ∀ {ε}, 0 < ε → ∀ k, F ε k = G ε k) :
    Reaches G z := by
  refine ⟨fun he => (show F _ = G _ from funext (h he)) ▸ hf.good he, hf.limit.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  exact congrArg energyFirstIntegral (funext (h he))

theorem changeVal (hf : Reaches F z) (h : z = w) : Reaches F w := h ▸ hf
end Reaches

def poles (P : Params) (T : ℝ) := specMs P.mγ P.Λ (Drive.mass P T)
def low (P : Params) (T : ℝ) := min (min P.mγ P.Λ) (Drive.mass P T)

theorem low_pos (hp : Regulated P) (ht : Photon.admits P T) : 0 < low P T :=
  lt_min (lt_min hp.hγ hp.hΛ) (Drive.mass_pos hp ht)

theorem low_le (P : Params) (T : ℝ) (i : Fin (3+2)) : low P T ≤ poles P T i := by
  fin_cases i
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

def solo (P : Params) (T : ℝ) (p' p : Vec) (N : Vec → ℂ) (j : ℕ) : Field :=
  fun ε => powInt N P.m j (poles P T) (fun _ => ε) ε p' p

def double (P : Params) (T : ℝ) (p' p : Vec) (N : Vec → ℂ) (j : ℕ) (d : Fin 2) : Field :=
  fun ε => dblPowInt N P.m j (poles P T) (fun _ => ε) ε d p' p

structure Engine (N : Vec → ℂ) (a : ℂ) : Prop where
  cont : Continuous N
  quad : ∀ v : Fin 3 → ℝ, ∃ β γ : ℂ, ∀ t : ℝ, N (Fin.cons t v) = a * (t:ℂ)^2 + β*t + γ
  bound : ∃ C : ℝ, ∀ k, ‖N k‖ ≤ C * (1+‖k‖)^2

variable {N : Vec → ℂ} {a : ℂ} {j : ℕ}

theorem Engine.solo_lim (h : Engine N a) (hp : Regulated P) (ht : Photon.admits P T)
    (hs : Shell P p' p) (hj : j ≤ 3) :
    Reaches (solo P T p' p N j) (powLimit a N P.m p' p j (poles P T)) := by
  obtain ⟨_,b⟩ := h.bound
  exact ⟨fun he => efInt_powInt hp.hm (low_pos hp ht) hs.left hs.right hs.outPos hs.inPos
    h.cont h.quad b hj (low_le P T) (fun _ => he) he,
    tendsto_efi_powInt hp.hm (low_pos hp ht) hs.left hs.right hs.outPos hs.inPos
      h.cont h.quad b tendsto_id j 3 hj _ (fun ε _ => ε) (low_le P T) (fun _ => tendsto_id)⟩

theorem Engine.double_lim (h : Engine N a) (hp : Regulated P) (ht : Photon.admits P T)
    (hs : Shell P p' p) (hj : j ≤ 3) (d : Fin 2) :
    Reaches (double P T p' p N j d) (dblPowLimit a N P.m d p' p j (poles P T)) := by
  obtain ⟨_,b⟩ := h.bound
  exact ⟨fun he => efInt_dblPowInt hp.hm (low_pos hp ht) hs.left hs.right hs.outPos hs.inPos
    h.cont h.quad b d hj (low_le P T) (fun _ => he) he,
    tendsto_efi_dblPowInt hp.hm (low_pos hp ht) hs.left hs.right hs.outPos hs.inPos
      h.cont h.quad b d tendsto_id j 3 hj _ (fun ε _ => ε) (low_le P T) (fun _ => tendsto_id)⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
