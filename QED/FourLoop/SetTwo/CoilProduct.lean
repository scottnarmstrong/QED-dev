/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilFubini
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Use separately evaluated polarizations even when the exterior requires cancellation
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}

abbrev Device := Piece → CVec → Duo → ℂ

def Good (P : Params) (D : Ct) (U : Device) (A : Piece) (k : CVec) :=
  ∀ a, Integrable (bead P D A k a) ∧ zeta^A.d * (∫ y, bead P D A k a y) = U A k a

def Many (P : Params) (D : Ct) (H : Host) (p' p : Vec) (U : Device) :=
  ∀ x i, Good P D U (H.A i) (mark P H p' p x i)

def placed (P : Params) (D : Ct) (H : Host) (p' p : Vec)
    (t : Ends) (U : Device) (x : E H.s) :=
  ∑ d, core P D H p' p t x d * ∏ i, U (H.A i) (mark P H p' p x i) (d.2 i)

variable {U : Device}

theorem fiber (h : Many P D H p' p U) (t : Ends) (x : E H.s) :
    zeta^(∑ i, (H.A i).d) * collapsed P D H p' p t x = placed P D H p' p t U x := by
  let A := fun (d : Keys H) (i : Fin H.r) =>
    bead P D (H.A i) (mark P H p' p x i) (d.2 i)
  have hi (d : Keys H) : Integrable (fun y : Side H => ∏ i, A d i (y i)) :=
    Integrable.fintype_prod_dep (f:=A d) (μ:=fun _ => volume) (fun i => (h x i _).1)
  unfold placed
  change zeta^(∑ i, (H.A i).d) * (∫ y : Side H,
    ∑ d, core P D H p' p t x d * ∏ i, A d i (y i)) = _
  rw [integral_finsetSum _ (fun d _ => (hi d).const_mul (core P D H p' p t x d)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hp := integral_fintype_prod_volume_eq_prod (A d)
  rw [integral_const_mul,hp,mul_left_comm,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  exact congrArg (_ * ·) (Finset.prod_congr rfl (fun i _ => (h x i _).2))

theorem replace (h : Many P D H p' p U) (hc : H.l = H.s + ∑ i, (H.A i).d)
    {t : Ends} (hd : Decomposed P D H p' p t) :
    Integrable (placed P D H p' p t U) ∧
    nested P D H p' p t = zeta^H.s * ∫ x, placed P D H p' p t U x := by
  rw [show placed P D H p' p t U = _ from (funext (fiber h t)).symm]
  refine ⟨hd.outer.const_mul _,?_⟩
  rw [integral_const_mul,← mul_assoc,← pow_add,← hc]
  rfl

theorem transfer {N : ℕ} {e : OrderNine.Campaign.Entry N} (hr : Routed e H)
    (h : Tidy H) (hp : Regulated P) (hd : OrderNine.lower P D) (hb : band P p' p) (t : Ends)
    (hu : Many P D H p' p U) :
    Integrable (placed P D H p' p t U) ∧
    Tendsto (fun ε => term {P with ε} D p' p t H) (𝓝[>] 0)
      (𝓝 (zeta^H.s * ∫ x, placed P D H p' p t U x)) := by
  have hx := universal hr h hp hd hb t
  obtain ⟨X,hv,_⟩ := hr
  obtain ⟨hi,he⟩ := replace hu hv.count hx
  rw [← he]
  exact ⟨hi,hx.limit⟩
end
end QED.ChainPilot.Marked.Coil
end
