/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendFermion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributing a small fraction of the open flow over deletion paths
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

theorem spin_card (B : Contraction 1 na κ) : Fintype.card (FermionLine B) ≤ N := by
  simpa using Fintype.card_le_of_injective _ (start_inj (C:=B))

structure SplitFlow (e : Ends B) (r : ℝ) (g : Line B → ℝ) : Prop where
  conserved : drain B g = delta e.target.1 - delta e.source.1
  charged : ∀ f, |g (.inl f)| ≤ 1 - r
  neutral : ∀ u, |g (.inr u)| ≤ N * r

theorem average (hc : IsOnePI B) (e : Ends B) {r : ℝ} (hr : 0 < r)
    (hN : (N:ℝ)*r ≤ 1) : ∃ g, SplitFlow e r g := by
  obtain ⟨f,hf⟩ := spin_path e
  choose w hw using fun i : FermionLine B => detour hc (.inl i) e.source.1 e.target.1
  let n := Fintype.card (FermionLine B)
  have hn : (n:ℝ) ≤ N := by exact_mod_cast spin_card B
  have hc₁ : 0 ≤ 1 - (n:ℝ)*r :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hn hr.le).trans hN)
  let g := (1-(n:ℝ)*r) • f + r • ∑ i, w i
  have h (l : Line B) : |g l| ≤ (1-(n:ℝ)*r)*|f l| + r * ∑ i, |w i l| := by
    simp only [g,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hc₁,abs_of_pos hr]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hr.le) _
  refine ⟨g,?_,?_,?_⟩
  · unfold g
    rw [map_add,map_smul,map_smul,map_sum,hf.1]
    simp only [fun i => (hw i).1,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul,← add_smul]
    rw [show 1-(n:ℝ)*r+r*(n:ℝ) = 1 by ring,one_smul]
  · intro j
    have hz := (hw j).2.1 (.inl j) (Set.mem_singleton _)
    have hu : ∑ i, |w i (.inl j)| ≤ (n:ℝ)-1 := by
      have hle (i : FermionLine B) : |w i (.inl j)| ≤ 1 - (if i=j then 1 else 0 : ℝ) := by
        by_cases he : i = j
        · subst i; simp [hz]
        · simpa [he] using (hw i).2.2 (.inl j)
      simpa [Finset.sum_sub_distrib,n] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hle i)
    refine (h _).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hu hr.le,
      mul_le_mul_of_nonneg_left (hf.2.2 (.inl j)) hc₁]
  · intro u
    have hz := hf.2.1 (.inr u) ⟨u,rfl⟩
    have hu : ∑ i, |w i (.inr u)| ≤ (n:ℝ) := by
      simpa [n] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hw i).2.2 (.inr u))
    refine (h _).trans ?_
    rw [hz, abs_zero, mul_zero, zero_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (hu.trans hn) hr.le

end
end QED.PowerCounting
end
