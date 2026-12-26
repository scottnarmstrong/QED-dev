/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DrivePay
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A product criterion for the open electron chain and all propagators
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

structure Growth (d : ℕ) (N : CVec → ℂ) : Prop where
  diff : Differentiable ℂ N
  price : ∃ C, 0 ≤ C ∧ ∀ w, ‖N w‖ ≤ C * (1+‖w‖)^d

structure Factor (L : ℕ) where
  u : Linear L
  N : CVec → ℂ
  ms : List ℝ
  b : ℝ
  M : ℝ
  d : ℕ

namespace Factor

def eval (f : Factor L) (p' p : Vec) (ε : ℝ) (w : CLoops L) :=
  let k := applyRow p' p w f.u
  f.N k * dProdC (f.b * ε) f.ms k

def power (f : Factor L) := 2*f.ms.length - f.d

structure Valid (P : Params) (f : Factor L) : Prop where
  active : 0 < f.b
  lower : ∀ m ∈ f.ms, f.M^2 ≤ m^2
  avoids : ∀ {p' p}, band P p' p → At p' p (fun _ => -delta P) f.u f.M
  enough : f.d ≤ 2*f.ms.length
  growth : Growth f.d f.N

theorem product {A : ι → Factor L} {u v : ι → Bool}
    (h : ∀ i, Valid P (A i))
    (hp : Pays (fun i => part (A i).u) (power ∘ A) u v) (c : ℂ) :
    Controlled P (fun p' p ε w => c * ∏ i, (A i).eval p' p ε w) := by
  exact control (u:=fun i => (A i).u) (N:=fun i => (A i).N)
    (b:=fun i => (A i).b) (ms:=fun i => (A i).ms) (M:=fun i => (A i).M)
    (d:=fun i => (A i).d) (fun i => (h i).active) (fun i => (h i).lower)
    (fun hb i => (h i).avoids hb) (fun i => (h i).enough) hp.both.1 hp.both.2
    (fun i => (h i).growth.diff) (fun i => (h i).growth.price) c
end Factor

namespace Growth
variable {d e : ℕ} {F G : CVec → ℂ}

theorem const (c : ℂ) : Growth 0 (fun _ => c) :=
  ⟨differentiable_const c,‖c‖,norm_nonneg _,by simp⟩

theorem mul (h : Growth d F) (k : Growth e G) :
    Growth (d+e) (fun w => F w * G w) := by
  obtain ⟨C,hC,hF⟩ := h.price
  obtain ⟨B,hB,hG⟩ := k.price
  refine ⟨h.diff.mul k.diff,C*B,by positivity,fun w => ?_⟩
  rw [norm_mul,pow_add]
  exact (mul_le_mul (hF w) (hG w) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem scalar (c : ℂ) (h : Growth d F) : Growth d (fun w => c * F w) := by
  simpa only [zero_add] using (const c).mul h

theorem add (h : Growth d F) (k : Growth d G) :
    Growth d (fun w => F w + G w) := by
  obtain ⟨C,hC,hF⟩ := h.price
  obtain ⟨B,hB,hG⟩ := k.price
  refine ⟨h.diff.add k.diff,C+B,by positivity,fun w => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hF w) (hG w))

theorem up (h : Growth d F) (hle : d ≤ e) : Growth e F := by
  obtain ⟨C,hC,hF⟩ := h.price
  exact ⟨h.diff,C,hC,fun w => (hF w).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp) hle) hC)⟩

theorem coord (a : Id) : Growth 1 (fun w => w a) := by
  refine ⟨differentiable_apply _,1,one_pos.le,fun w => ?_⟩
  simpa using (norm_le_pi_norm w a).trans (le_add_of_nonneg_left zero_le_one)
end Growth
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
end
