/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowDetect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tagging closed fermion cycles and testing a single line per cycle
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

abbrev SpinEnds (_C : Contraction nf na κ) := Fin nf ⊕ Wick.FermionVertex κ
abbrev Classes (C : Contraction nf na κ) := Quotient (Equiv.Perm.SameCycle.setoid C.1.1)

def orbit (C : Contraction nf na κ) (a : SpinEnds C) : Classes C := Quotient.mk _ a

def classify (C : Contraction nf na κ) (r : Classes C) : Option (ClosedLoop C) :=
  open Classical in if h : ∀ i : Fin nf, orbit C (.inl i) ≠ r then some ⟨r,h⟩ else none

def tag (C : Contraction nf na κ) (a : SpinEnds C) := classify C (orbit C a)
def cycleOf (f : FermionLine C) := tag C (.inr f.1)

theorem tag_open (C : Contraction nf na κ) (i : Fin nf) : tag C (.inl i) = none :=
  dite_eq_right fun h => h i rfl

theorem tag_around (C : Contraction nf na κ) (a : SpinEnds C) : tag C (C.1.1 a) = tag C a :=
  congrArg (classify C) (Quotient.sound (Equiv.Perm.SameCycle.refl _ _).apply_left)

theorem tag_tail (f : FermionLine C) : tag C (.inr f.tail) = cycleOf f := by
  rw [← sigma,tag_around]
  rfl

theorem tag_rep (z : ClosedLoop C) : tag C z.1.out = some z := by
  unfold tag orbit
  rw [Quotient.out_eq]
  exact dite_eq_left z.2

theorem same_value {X : Type} (w : SpinEnds C → X) (hw : ∀ a, w (C.1.1 a) = w a)
    {a b : SpinEnds C} (e : orbit C a = orbit C b) : w a = w b := by
  have hc : C.1.1.SameCycle a b := Quotient.exact e
  obtain ⟨i,rfl⟩ := hc.exists_nat_pow_eq
  clear e hc
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',Equiv.Perm.mul_apply,hw]; exact ih

theorem by_tag {X : Type} (w : SpinEnds C → X) (hw : ∀ a, w (C.1.1 a) = w a)
    (k : X) (ho : ∀ i, w (.inl i) = k) (a : SpinEnds C) :
    w a = (tag C a).elim k (fun z => w z.1.out) := by
  classical
  unfold tag classify
  split
  · exact same_value w hw (Quotient.out_eq _).symm
  · rename_i hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    exact (same_value w hw hi.symm).trans (ho i)

abbrev Circuit (z : ClosedLoop C) := {f : FermionLine C // cycleOf f = some z}
abbrev Choice (C : Contraction nf na κ) := (z : ClosedLoop C) → Circuit z

theorem tag_line {t : Wick.FermionVertex κ} {z : ClosedLoop C}
    (h : tag C (.inr t) = some z) : (C.1.1 (.inr t)).isRight := by
  have he := (tag_around C (.inr t)).trans h
  cases hx : C.1.1 (.inr t) with
  | inl i => rw [hx,tag_open] at he; cases he
  | inr w => rfl

theorem circuit (z : ClosedLoop C) : Nonempty (Circuit z) := by
  have h := tag_rep z
  cases he : z.1.out with
  | inl i => rw [he,tag_open] at h; cases h
  | inr t =>
    rw [he] at h
    exact ⟨⟨⟨t,tag_line h⟩,h⟩⟩

end
end QED.PowerCounting
end
