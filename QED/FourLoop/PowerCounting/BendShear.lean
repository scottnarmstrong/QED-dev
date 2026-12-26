/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adapting the energy translation to arbitrary boosts
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
variable {B : Contraction 1 na κ}

def shear (s : Times L) (u : Space) : Shift L :=
  fun v i => s i + project u (v i)

theorem shear_cont (s : Times L) (u : Space) : Continuous (shear s u) :=
  continuous_pi fun i => continuous_const.add
    ((project u).continuous_of_finiteDimensional.comp (continuous_apply i))

theorem shear_offset (a : Row L) (q : Vec) (s : Times L) (u : Space) (v : Spaces L) :
    offset a q (shear s u) v =
      project u (reading a v + Fin.tail q) + (reading a s + residual u q) := by
  have he : reading a (shear s u v) = reading a s + project u (reading a v) := by
    rw [← project_read]
    simp [reading,shear,mul_add,Finset.sum_add_distrib]
  rw [offset,he,map_add]
  change _ = _ + (reading a s + (q 0 - project u (Fin.tail q)))
  ring

variable (po pi : Fin nf → Vec) (q : Fin na → Vec)

theorem translate (hc : External C) (hm : ∑ i, po i = ∑ i, pi i + ∑ i, q i)
    {u : Space} {w : Line C → ℝ} (h : supplies po pi q C u w) :
    ∃ s, ∀ i v, offset (coefficients C i) (extPart C po pi q i) (shear s u) v =
      project u (reading (coefficients C i) v + Fin.tail (extPart C po pi q i)) + w i := by
  let y (i : Line C) := residual u (extPart C po pi q i)
  have hy : supplies po pi q C u y := supply_origin po pi q hc hm u
  have hf : drain C (w-y) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact funext fun v => add_right_cancel ((h v).trans (hy v).symm)
  obtain ⟨s,hs⟩ := free_coordinates _ hf
  refine ⟨s, fun i v => ?_⟩
  rw [shear_offset]
  have he : reading (coefficients C i) s = w i - residual u (extPart C po pi q i) :=
    congrFun hs i
  rw [he,sub_add_cancel]

theorem from_spin (e : Ends B) (po pi : Fin 1 → Vec) (q : Fin na → Vec)
    (u : Space) {t : ℝ} (ho : residual u (po 0) = t) (hi : residual u (pi 0) = t)
    (hq : ∀ j, residual u (q j) = 0) {r : ℝ} {f : Line B → ℝ} (hf : SplitFlow e r f) :
    supplies po pi q B u (t • f) := by
  intro v
  have hin : (∃ s : Wick.FermionVertex κ, s.1 = v ∧ B.1.1 (.inr s) = .inl 0) ↔
      e.source.1 = v := by
    refine ⟨fun ⟨s,hs,h⟩ => ?_, fun h => ⟨_,h,e.enter⟩⟩
    rwa [Sum.inr.inj (B.1.1.injective (e.enter.trans h.symm))]
  have hout : (∃ s : Wick.FermionVertex κ, s.1 = v ∧ B.1.1 (.inl 0) = .inr s) ↔
      e.target.1 = v := by
    refine ⟨fun ⟨s,hs,h⟩ => ?_, fun h => ⟨_,h,e.leave⟩⟩
    rwa [Sum.inr.inj (e.leave.symm.trans h)]
  rw [map_smul,hf.conserved]
  simp only [externalMomentum,Fin.sum_univ_one,hin,hout,map_sub,map_add,map_sum,
    apply_ite (residual u),hq,ho,hi,map_zero,ite_self,Finset.sum_const_zero,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul,delta]
  split_ifs <;> ring

end
end QED.PowerCounting
end
