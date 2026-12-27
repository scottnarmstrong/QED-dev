/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisMean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite matrix products with integrated coefficients
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Axial
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip)
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

variable {f g : Vec → ℂ} {n a : ℤ} {i j : Id}

variable {α : Type*} [MeasureSpace α] {r s : α → ℂ} {w : ℂ}
    {F G : α → Mat} {M N : Mat}

theorem Average.smul (hr : Average r z) (M : Mat) :
    Gives (fun x => r x • M) (z • M) :=
  fun i j => hr.right (M i j)

namespace Gives

theorem eq (hf : Gives F M) (h : ∀ x, G x = F x) : Gives G M := (funext h).symm ▸ hf

theorem add (hf : Gives F M) (hg : Gives G N) : Gives (fun x => F x + G x) (M+N) :=
  fun i j => (hf i j).add (hg i j)

theorem sub (hf : Gives F M) (hg : Gives G N) : Gives (fun x => F x - G x) (M-N) :=
  fun i j => (hf i j).sub (hg i j)

theorem smul (c : ℂ) (hf : Gives F M) : Gives (fun x => c • F x) (c • M) :=
  fun i j => (hf i j).left c

theorem sum {ι : Type*} [Fintype ι] {F : ι → α → Mat} {M : ι → Mat}
    (h : ∀ i, Gives (F i) (M i)) : Gives (fun x => ∑ i, F i x) (∑ i, M i) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact Average.sum (r:=fun k x => F k x i j) fun k => h k i j

theorem left (L : Mat) (hf : Gives F M) :
    Gives (fun x => L * F x) (L*M) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Average.sum (r:=fun k x => L i k * F x k j) fun k => (hf k j).left _

theorem right (R : Mat) (hf : Gives F M) :
    Gives (fun x => F x * R) (M*R) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Average.sum (r:=fun k x => F x i k * R k j) fun k => (hf i k).right _

theorem prod {F G : Vec → Mat} (hf : Gives F M) (hg : Gives G N) :
    Gives (fun x : E 2 => F (x 0) * G (x 1)) (M*N) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Average.sum (r:=fun k (x : E 2) => F (x 0) i k * G (x 1) k j)
    fun k => (hf i k).prod (hg k j)

theorem prod' {F G : Vec → Mat} (hf : Gives F M) (hg : Gives G N) :
    Gives (fun x : E 2 => F (x 1) * G (x 0)) (M*N) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Average.sum (r:=fun k (x : E 2) => F (x 1) i k * G (x 0) k j)
    fun k => (hf i k).prod' (hg k j)

theorem project {F : α → Id → Mat} {M : Id → Mat}
    (h : ∀ μ, Gives (fun x => F x μ) (M μ)) (m : ℝ) (p' p : Vec) :
    Average (fun x => pauliNum m p' p (F x)) (pauliNum m p' p M) := by
  simp only [pauliNum_eq_sum_idx]
  exact Average.sum (r:=fun j : Idx => fun x =>
    pauliWt m p' p j.1 j.2.1 j.2.2 * F x j.1 j.2.1 j.2.2)
    fun j => (h j.1 j.2.1 j.2.2).left _

end Gives
end
end QED.ChainPilot.Twin.Ward.Axial
end
