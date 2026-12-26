/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UnityProbe
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Extract all vertex and electron factors without reordering the Dirac chain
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

theorem factors (G : Fin (n+1) → Mat) (F : Fin n → Mat) (a b : Id)
    (c : ℂ) (d : Fin n → ℂ) :
    lineProd n (fun i => c • G i) (fun i => (1/I*d i) • F i) a b =
      c^(n+1) * (1/I)^n * (∏ i, d i) * lineProd n G F a b := by
  simp only [← contract,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem complex_apply {L : ℕ} (p' p : Vec) (x : E L) (u : Linear L) :
    applyRow p' p (cv ∘ x) u = cv (realize p' p x u) := by
  funext j
  simp only [applyRow,realize,ZeroHom.coe_mk,AddMonoidHom.coe_mk,Pi.add_apply,
    Finset.sum_apply,Pi.smul_apply,cv,Function.comp_apply]
  simp only [zsmul_eq_mul]
  push_cast
  rfl

variable (i : Fin 12) (P : Params) (D : Ct) (p p' : Vec) (x : E 2) (t : Ends) (l : Fin 4 → Id)

def fermi (j : Fin 4) := realize p' p x ((bare i).row j)
def fermiDen (ε : ℝ) := ∏ j, (denC P.m ε (cv (fermi i p p' x j)))⁻¹

def spineVal :=
  openChain (fun u => gamma (paint i t.2.2 l u))
    (fun j => electronNumerator P.m (fermi i p p' x j)) t.1 t.2.1

theorem node_gauge (k : CVec) (j : Fin 5) :
    node P D l t k ((bare i).rule j) = (I*P.e) • gamma (paint i t.2.2 l j) := by
  ext
  rfl

theorem seg (ε : ℝ) (k : Vec) :
    (Matrix.of fun a b => (1/I) * epC P.m ε (cv k) a b) =
      ((1/I)*(denC P.m ε (cv k))⁻¹) • electronNumerator P.m k := by
  ext
  simp only [epC,numC,slashC_cv,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    electronNumerator,mul_assoc]

theorem spin (ε : ℝ) :
    (bare i).spin P D p' p t ε (cv ∘ x) l =
      (I * P.e)^5 * (1/I)^4 * fermiDen i P p p' x ε * spineVal i P p p' x t l := by
  simp only [Plate.spin,Function.comp_apply,complex_apply,node_gauge,seg]
  rw [factors]
  rfl
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
end
