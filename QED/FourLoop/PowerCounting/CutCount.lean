/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.CutClear
public import QED.FourLoop.PowerCounting.BendPhoton
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two crossing lines on a nontrivial cut of a proper graph
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Network
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
variable {po pi : Fin nf → Vec} {q : Fin na → Vec} {S : Finset (Fin N)}

theorem path_crosses {T : Set (Line C)} {x y : Fin N} {f : Line C → ℝ}
    (h : UnitPath T x y f) (hb : bit S x ≠ bit S y) :
    ∃ i : Line C, i ∉ T ∧ sign Line.ends S i ≠ 0 := by
  have he : ∑ i, sign Line.ends S i * f i = bit S y - bit S x := by
    calc
      _ = ∑ v ∈ S, drain C f v := by
        simp only [drain_sign]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul,boundary]
      _ = _ := by rw [h.1]; simp [delta,bit,Finset.sum_sub_distrib]
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he ▸
    (sub_ne_zero.mpr hb.symm) : ∑ i, sign Line.ends S i * f i ≠ 0)
  refine ⟨i,fun ht => hi ?_,fun hz => hi ?_⟩
  · rw [h.2.1 i ht,mul_zero]
  · rw [hz,zero_mul]

theorem lower_mass (P : Params) (i : Line C) : lightRadius P ≤ threshold P i := by
  rcases i with f|g
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem extra_line (hp : Regulated P) (hc : IsOnePI C) {e : Line C}
    (he : sign Line.ends S e ≠ 0) : threshold P e + lightRadius P ≤ rest P C S := by
  have hb : bit S e.ends.1 ≠ bit S e.ends.2 := fun h => he (sub_eq_zero.mpr h.symm)
  obtain ⟨f,hf⟩ := detour hc e e.ends.1 e.ends.2
  obtain ⟨i,hi,hs⟩ := path_crosses hf hb
  have hn : e ≠ i := Ne.symm hi
  have hl := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {e,i}) (f:=
    fun j => |sign Line.ends S j| * threshold P j) (fun j _ _ =>
      mul_nonneg (abs_nonneg _) (threshold_pos hp j).le)
  rw [Finset.sum_pair hn,abs_eq he (cases_sign _ _ _),abs_eq hs (cases_sign _ _ _),
    one_mul,one_mul] at hl
  exact (add_le_add le_rfl (lower_mass _ _)).trans hl

theorem pair_bound (hp : Regulated P) (hc : IsOnePI C) {x y : Fin N}
    (h : bit S x ≠ bit S y) : 2 * lightRadius P ≤ rest P C S := by
  obtain ⟨f,hf⟩ := path (hc.2.1 x y)
  obtain ⟨i,_,hi⟩ := path_crosses hf h
  rw [two_mul]
  exact (add_le_add (lower_mass _ i) le_rfl).trans (extra_line hp hc hi)

theorem spin_bound {B : Contraction 1 na κ} (hp : Regulated P) (hc : IsOnePI B)
    (e : Ends B) (h : bit S e.source.1 ≠ bit S e.target.1) :
    P.m + lightRadius P ≤ rest P B S := by
  obtain ⟨f,hf⟩ := spin_path e
  obtain ⟨i,hi,hs⟩ := path_crosses hf h
  rcases i with i|i
  · exact extra_line hp hc hs
  · exact False.elim (hi ⟨i,rfl⟩)

end
end QED.PowerCounting.Network
end
