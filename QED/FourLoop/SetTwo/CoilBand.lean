/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common energy shift for independent host momenta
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

def delta (P : Params) := min P.m (min P.mγ P.Λ) / 8

def band (P : Params) (p' p : Vec) :=
  |p 0-P.m| < delta P/2 ∧ |p' 0-P.m| < delta P/2

def bearing (s : ℕ) (j : Fin L) : ℤ := if j.val < s then 1 else 0
def slope (s : ℕ) (a : Linear L) := ∑ i, a (.inl i) * bearing s i

def shift (P : Params) (H : Host) : Times H.l :=
  fun j => -(bearing H.s j : ℝ) * delta P

def floating (s : ℕ) (a : Linear L) : Prop :=
  a (.inr false) = 0 ∧ a (.inr true) = 0 ∧ -1 ≤ slope s a ∧ slope s a ≤ 1

def supported (s : ℕ) (a : Linear L) : Prop :=
  (a (.inr false) = 1 ∧ a (.inr true) = 0 ∨
    a (.inr false) = 0 ∧ a (.inr true) = 1) ∧ 1 ≤ slope s a ∧ slope s a ≤ 3

instance (s : ℕ) (a : Linear L) : Decidable (floating s a) := by
  unfold floating; infer_instance

instance (s : ℕ) (a : Linear L) : Decidable (supported s a) := by
  unfold supported; infer_instance

theorem energy (P : Params) (H : Host) (p' p : Vec) (a : Linear H.l) :
    realize p' p (base (shift P H)) a 0 = -(slope H.s a:ℝ) * delta P +
      ((a (.inr false):ℝ) * p 0 + (a (.inr true):ℝ) * p' 0) := by
  simp only [realize,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.add_apply,Finset.sum_apply,
    Pi.smul_apply,base,Fin.cons_zero,shift,slope]
  simp only [zsmul_eq_mul,Int.cast_sum,Int.cast_mul,← Finset.sum_neg_distrib,Finset.sum_mul]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  ring

theorem width (hp : Regulated P) :
    0 < delta P ∧ 8 * delta P ≤ P.m ∧ 8 * delta P ≤ min P.mγ P.Λ := by
  have hm := hp.hm
  have hg := hp.hγ
  have hl := hp.hΛ
  unfold delta
  refine ⟨by positivity,?_,?_⟩
  · linarith [min_le_left P.m (min P.mγ P.Λ)]
  · linarith [min_le_right P.m (min P.mγ P.Λ)]

theorem weak (hp : Regulated P) (p' p : Vec) {a : Linear H.l}
    (h : floating H.s a) : At p' p (shift P H) a (min P.m (min P.mγ P.Λ)) := by
  obtain ⟨e,f,g,k⟩ := h
  obtain ⟨hd,he,hf⟩ := width hp
  rw [At,energy,e,f]
  have hl : (-1:ℝ) ≤ (slope H.s a:ℝ) := by exact_mod_cast g
  have hu : (slope H.s a:ℝ) ≤ 1 := by exact_mod_cast k
  simp only [Int.cast_zero,zero_mul,add_zero,neg_mul,abs_neg]
  have h₁ := mul_le_mul_of_nonneg_right hl hd.le
  have h₂ := mul_le_mul_of_nonneg_right hu hd.le
  rw [lt_min_iff,abs_lt,abs_lt]
  constructor <;> constructor <;> linarith

theorem strong (hp : Regulated P) (hb : band P p' p) {a : Linear H.l}
    (h : supported H.s a) : At p' p (shift P H) a P.m := by
  obtain ⟨e,g,k⟩ := h
  obtain ⟨hd,he,_⟩ := width hp
  have hl : (1:ℝ) ≤ (slope H.s a:ℝ) := by exact_mod_cast g
  have hu : (slope H.s a:ℝ) ≤ 3 := by exact_mod_cast k
  have h₁ := mul_le_mul_of_nonneg_right hl hd.le
  have h₂ := mul_le_mul_of_nonneg_right hu hd.le
  obtain ⟨hb1,hb2⟩ := abs_lt.mp hb.1
  obtain ⟨hb3,hb4⟩ := abs_lt.mp hb.2
  rw [At,energy,abs_lt]
  rcases e with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> push_cast <;> constructor <;> linarith
end
end QED.ChainPilot.Marked.Coil
end
