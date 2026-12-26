/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DriveScaled
public import QED.FourLoop.SetTwo.DriveDisk
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Use each integer momentum row for both the contour and the independent external disk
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

def part (u : Linear L) : Row L := fun i => u (.inl i)
def ext (u : Linear L) (p' p : Vec) := u (.inr false) • p + u (.inr true) • p'
def shift0 (P : Params) (L : ℕ) : Shift L := fun _ _ => -delta P

theorem row_gap {u : Linear L}
    (h : At p' p (fun _ => -delta P) u m) :
    ∃ δ, Gap (part u) (ext u p' p) (shift0 P L) m δ := by
  let a := part u
  let v := ext u p' p
  let d := realize p' p (base (fun _ => -delta P)) u 0
  have hm := lt_of_le_of_lt (abs_nonneg _) h
  have h₁ : d^2 < (1-sq3 0)*m^2 := by
    have hh : |d| < m := h
    simpa [sq3,sq_abs] using pow_lt_pow_left₀ hh (abs_nonneg _) (show 2 ≠ 0 by decide)
  have h₂ (z : Spaces L) : PowerCounting.offset a v (shift0 P L) z =
      project 0 (reading a z + Fin.tail v) + d := by
    simp [PowerCounting.offset,PowerCounting.project,d,reading,realize,Finset.sum_apply,base,
      a,v,ext,part,shift0]
  exact give_gap hm h₁ h₂

theorem row_near {p' p : ℝ → Vec} (h' : Near p') (h : Near p) (u : Linear L) :
    Near (fun t => ext u (p' t) (p t)) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hd⟩ := h'
  refine ⟨fun z => ((u (.inr false):ℤ):ℂ) • f z + ((u (.inr true):ℤ):ℂ) • g z,?_,?_⟩
  · filter_upwards [hf,hg] with z hz hy
    exact (hz.const_smul (u (.inr false):ℂ)).add (hy.const_smul (u (.inr true):ℂ))
  · intro t
    funext j
    simp only [he,hd,Pi.add_apply,Pi.smul_apply,cv,ext,smul_eq_mul]
    simp only [zsmul_eq_mul]
    push_cast
    rfl

def Safe (P : Params) (ε : ℝ) (w : CLoops L) :=
  ∀ i, denC P.mγ ε (w i) ≠ 0 ∧ denC P.Λ ε (w i) ≠ 0

theorem safe_real (P : Params) (he : 0 < ε) (x : E L) :
    Safe P ε (fun i => cv (x i)) := by
  intro i
  rw [denC_cv,denC_cv]
  exact ⟨propDenom_ne_zero he.ne' _,propDenom_ne_zero he.ne' _⟩

theorem photon_at (hp : Regulated P) (p' p : Vec) (i : Fin L) {M : ℝ} (h : 4*delta P ≤ M) :
    At p' p (fun _ => -delta P) (basis (.inl i)) M := by
  have hd := (Coil.width hp).1
  simp [At,basis,realize,base,abs_of_pos hd]
  linarith

theorem apply_basis (p' p : Vec) (w : CLoops L) (i : Fin L) :
    applyRow p' p w (basis (.inl i)) = w i := by
  simp [applyRow,basis]

theorem safe_final (hp : Regulated P) (he : 0 ≤ ε) (x : E L) :
    Safe P ε (mainLine P L x) := by
  intro i
  have hd := Coil.width hp
  have h : 4*delta P ≤ min P.mγ P.Λ := by linarith [hd.1,hd.2.2]
  have safe (M : ℝ) (hm : 4*delta P ≤ M) : denC M ε (mainLine P L x i) ≠ 0 := by
    obtain ⟨δ,hδ⟩ := row_gap (photon_at hp 0 0 i hm)
    rw [← apply_basis 0 0 (mainLine P L x) i,equal_lc]
    exact hδ.final_ne le_rfl he x
  exact ⟨safe _ (h.trans (min_le_left _ _)),safe _ (h.trans (min_le_right _ _))⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
end
