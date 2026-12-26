/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UnityLinear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Each of the twelve bare hosts is the established pair of set (c) vertex responses
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.ChainProof.SetCLink QED.ChainProof.SetCUnitM QED.ChainProof.SetCMain
open QED.ChainProof.SetCMainB QED.ChainProof.SetCUnit
open QED.TwoLoop.Enumeration QED.TwoLoop.LimitCovariance
open QED.Integration.TwoLoop (lineDenom lineMomentum castLoopMatrix class5LoopMatrix pvLines)
open QED.ChainPilot.Mixed (realize)
variable {i : Fin 12} {T : ℝ}

structure Shell (P : Params) (p p' : Vec) : Prop where
  left : QED.Minkowski.dot p p = -P.m^2
  right : QED.Minkowski.dot p' p' = -P.m^2
  space : 0 ≤ QED.Minkowski.dot (p'-p) (p'-p)

def G (i : Fin 12) (P : Params) (p p' : Vec) (T : ℝ) : Vertex :=
  unitMLimitV (repBClass i) P (repBSlot i) (repBKappa (1/2)) (values P T) p p' 2

def K (i : Fin 12) (P : Params) (p p' : Vec) (T : ℝ) : Vertex :=
  fun μ => Matrix.of fun a b => kkLimX (kkH i P p p' (half P T) μ a b) (1/2)

def floor (P : Params) (T : ℝ) := min (min P.mγ P.Λ) (half P T)

theorem floor_ok (hp : Regulated P) (ht : Photon.admits P T) :
    0 < floor P T ∧ floor P T ≤ P.mγ ∧ floor P T ≤ P.Λ ∧ floor P T ≤ half P T := by
  exact ⟨lt_min (lt_min hp.hγ hp.hΛ) (half_pos (Drive.mass_pos hp ht)),
    (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),min_le_right _ _⟩

theorem identified (hp : Regulated P) (hs : Shell P p p') (hb : band P p' p)
    (ht : Photon.admits P T) (i : Fin 12) (D : Ct) (t : Ends) :
    (bare i).value P D p' p t T =
      cG P * G i P p p' T t.2.2 t.1 t.2.1 + cK P * K i P p p' T t.2.2 t.1 t.2.1 := by
  have hc : 0 < (4:ℝ) := by norm_num
  have h := Drive.raw i
  obtain ⟨h₀,h₁,h₂,h₃⟩ := floor_ok hp ht
  obtain ⟨hint,hg⟩ := unitM_repB (repBClass_mem i) P hp.hm (four_le_repBSlot i)
    h₀ h₁ h₂ hs.left hs.right hs.space half_mem h₃
  refine split_limit (K:=fun ε => jointEnergyFirstIntegral 2 (k i P p p' t T ε)) (cG P) (cK P)
    (h.limit D t hp hb ht hc) (hg t.2.2 t.1 t.2.1) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  have hh := (((h.spectral D t hp ht hc).scale hb).real ε he).1
  exact integrate i (G:=g i P p p' t T ε) (K:=k i P p p' t T ε) (cG P) (cK P)
    hh (hint ε he t.2.2 t.1 t.2.1) (fun x => dressed_eq i P p p' x t T ε D he)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
end
