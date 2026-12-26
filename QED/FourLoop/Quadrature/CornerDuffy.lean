/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerGate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two triangular substitutions at the common singular corner
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

def upper (f : Plane) (z : ℝ × ℝ) := (Ioo 0 z.1).indicator (fun t => f (z.1,t)) z.2

theorem triangle_pull {f g : Plane} {x : ℝ} (hf : Measurable f)
    (hg : Has square g x) (he : ∀ r ∈ J, ∀ t ∈ J, r*f (r,r*t) = g (r,t)) :
    Has square (upper f) x := by
  have hu : Measurable (upper f) := by
    have hm : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioo 0 z.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    exact Measurable.ite hm hf measurable_const
  apply lift_second hu hg
  intro r hr hi
  have hp := hr.1
  have h₀ : ∀ t ∈ J, HasDerivWithinAt (fun u => r*u) r J t := by
    intro t _
    refine HasDerivAt.hasDerivWithinAt ?_
    simpa using (hasDerivAt_id' t).const_mul r
  have h₁ : InjOn (fun u => r*u) J := fun _ _ _ _ h => mul_left_cancel₀ hp.ne' h
  have h₂ : (fun u => r*u) '' J = Ioo 0 r := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨mul_pos hp ht.1,mul_lt_of_lt_one_right hp ht.2⟩
    · intro ht
      exact ⟨u/r,⟨div_pos ht.1 hp,(div_lt_one hp).mpr ht.2⟩,mul_div_cancel₀ _ hp.ne'⟩
  have hu := reparam (f:=fun u => f (r,u)) h₀ h₁ h₂ (by
    intro t ht;rw [abs_of_pos hp];exact he r hr t ht) hi
  exact hu.gate measurableSet_Ioo (Ioo_subset_Ioo_right hr.2.le)

theorem both_triangles {f g h : Plane} {x y : ℝ} (hf : Measurable f)
    (hg : Has square g x) (hh : Has square h y)
    (he : ∀ r ∈ J, ∀ t ∈ J, r*f (r,r*t) = g (r,t))
    (hk : ∀ r ∈ J, ∀ t ∈ J, r*f (r*t,r) = h (r,t)) :
    Has square f (x+y) := by
  have ha := triangle_pull hf hg he
  have hb := triangle_pull (hf.comp measurable_swap) hh hk
  refine (ha.add hb.swap).of_ae ?_ rfl
  filter_upwards [both,off_diag] with z hz hd
  rcases lt_or_gt_of_ne hd with hu|hu
  · simp only [upper,indicator_of_notMem (show z.2 ∉ Ioo 0 z.1 from fun h =>
      hu.not_ge h.2.le),indicator_of_mem (show z.1 ∈ Ioo 0 z.2 from ⟨hz.1.1,hu⟩),
      Prod.fst_swap,Prod.snd_swap,Function.comp_apply,zero_add,Prod.swap_prod_mk,Prod.mk.eta]
  · have hn : z.1 ∉ Ioo 0 z.2 := fun h => hu.not_ge h.2.le
    have hm : z.2 ∈ Ioo 0 z.1 := ⟨hz.2.1,hu⟩
    simp [upper,hn,hm]

end
end QFT.Corner
end
