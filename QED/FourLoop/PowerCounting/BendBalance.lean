/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting a balanced energy assignment to the repository's chosen loop momenta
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

def project (u : Space) : Space →ₗ[ℝ] ℝ where
  toFun v := ∑ i, u i * v i
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum,mul_left_comm]

def residual (u : Space) : Vec →ₗ[ℝ] ℝ where
  toFun p := p 0 - project u (Fin.tail p)
  map_add' p q := by
    have he : Fin.tail (p+q) = Fin.tail p + Fin.tail q := rfl
    simp only [Pi.add_apply,he,map_add]
    ring
  map_smul' a p := by
    have he : Fin.tail (a • p) = a • Fin.tail p := rfl
    simp only [Pi.smul_apply,he,map_smul,RingHom.id_apply,smul_eq_mul]
    ring

theorem project_read (a : Row L) (u : Space) (v : Spaces L) :
    reading a (fun i => project u (v i)) = project u (reading a v) := by
  simp [reading,map_sum]

theorem drain_map (f : Line C → Vec) (u : Space) (v : Fin N) :
    drain C (fun i => residual u (f i)) v = residual u (inflow f v) := by
  simp only [drain,LinearMap.coe_mk,AddHom.coe_mk,inflow,map_sum,map_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem free_coordinates (w : Line C → ℝ) (h : drain C w = 0) :
    ∃ s, evaluate C s = w := by
  let f (i : Line C) (_ : Fin 4) := w i
  have hf : IsConserved C 0 0 0 f := by
    intro v
    rw [vanish, add_zero]
    ext j
    have hh := congrFun h v
    simpa only [inflow,Finset.sum_apply,Pi.sub_apply,ite_apply,f,Pi.zero_apply,drain,
      LinearMap.coe_mk,AddHom.coe_mk] using hh
  let y := chordValues (C:=C) (L:=n C) rfl f
  have hy : ∀ i : Line C, IsChord i → f i = chordMomentum y i :=
    fun _ hi => (chordMomentum_chordValues rfl f hi).symm
  let s (i : Fin (n C)) := y i 0
  have he : y = fun i _ => s i := rfl
  rw [he] at hy
  refine ⟨s,funext fun i => ?_⟩
  have ie := eq_lineMomentum₂_of_isConserved hf hy i
  rw [diagonal] at ie
  exact (congrFun ie 0).symm

variable (po pi : Fin nf → Vec) (q : Fin na → Vec)

def supplies (C : Contraction nf na κ) (u : Space) (w : Line C → ℝ) :=
  ∀ v, drain C w v + residual u (externalMomentum C po pi q v) = 0

theorem supply_origin (hc : External C) (hm : ∑ i, po i = ∑ i, pi i + ∑ i, q i)
    (u : Space) : supplies po pi q C u (fun i => residual u (extPart C po pi q i)) := by
  have hs : ∑ v, externalMomentum C po pi q v = 0 := by
    rw [sum_externalMomentum hc.attached,hm,sub_self]
  have he : lineMomentum₂ C po pi q (0 : Loops (n C)) = extPart C po pi q := by
    funext i
    rw [momentum_eq]
    simp [momentum]
  intro v
  have hh := isConserved_lineMomentum₂ hc.connected hs (0 : Loops (n C)) v
  rw [he] at hh
  rw [drain_map (extPart C po pi q),← map_add, hh,map_zero]

end
end QED.PowerCounting
end
