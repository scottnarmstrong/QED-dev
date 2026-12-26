/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An arbitrary distribution of the four additional powers on each closed fermion loop
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem four {ι : Type} [Fintype ι] (h : Nonempty ι) (v : ι → ℝ) (hv : ∀ i, 1 ≤ v i)
    (e : ι → ℕ) (he : 4 ≤ ∑ i, e i) : ∃ i, v i ^ 4 ≤ ∏ j, v j ^ e j := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ v (Finset.univ_nonempty)
  have hn := zero_le_one.trans (hv i)
  refine ⟨i,(pow_le_pow_right₀ (hv i) he).trans ?_⟩
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hn _)
    fun j hj => pow_le_pow_left₀ hn (hi j hj) _

def picked (c : Choice C) (x : Fin (n C) → E) :=
  ∏ z : ClosedLoop C, size x (.inl (c z).1)

theorem extra (C : Contraction nf na κ) (x : Fin (n C) → E)
    {e : Line C → ℕ} (he : Enough e) :
    ∃ c : Choice C, picked c x ^ 4 ≤
      ∏ f : FermionLine C, size x (.inl f) ^ (e (.inl f) - atSpin f) := by
  let cost (f : FermionLine C) := size x (.inl f) ^ (e (.inl f) - atSpin f)
  choose c hc using fun z : ClosedLoop C =>
    four (circuit z) (fun i : Circuit z => size x (.inl i.1)) (fun _ => large _ _)
      (fun i => e (.inl i.1)-atSpin i.1) (he.pv z)
  refine ⟨c,?_⟩
  rw [picked,← Finset.prod_pow,← Fintype.prod_fiberwise cycleOf cost,Fintype.prod_option]
  refine (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (nu_pos _).le _)
    (fun z _ => hc z)).trans (le_mul_of_one_le_left ?_ ?_)
  · exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
      pow_nonneg (nu_pos _).le _
  · exact Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (large _ _)

theorem spin_bound (C : Contraction nf na κ) (x : Fin (n C) → E)
    {e : Line C → ℕ} (he : Enough e) :
    ∃ c : Choice C, product (spinRows C) x * picked c x ^ 4 ≤
      ∏ f : FermionLine C, size x (.inl f) ^ e (.inl f) := by
  obtain ⟨c,hc⟩ := extra C x he
  refine ⟨c,(mul_le_mul_of_nonneg_left hc (product_pos _ _).le).trans_eq ?_⟩
  rw [fixed_spin,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun f _ => by rw [← pow_add,Nat.add_sub_of_le (he.spin f)]

theorem reserve (hV : VerticesConnected C) (x : Fin (n C) → E)
    {e : Line C → ℕ} (he : Enough e) :
    ∃ c : Choice C, product (spinRows C) x * product (bothRows c) x ^ 4 ≤
      ∏ l : Line C, size x l ^ e l := by
  obtain ⟨c,hc⟩ := spin_bound C x he
  have hp : product (bothRows c) x = product (lightRows C) x * picked c x :=
    Fintype.prod_sum_type _
  refine ⟨c,?_⟩
  rw [hp,mul_comm (product (lightRows C) x),mul_pow,← mul_assoc,Fintype.prod_sum_type]
  exact mul_le_mul hc (photon_bound hV x he) (pow_nonneg (product_pos _ _).le _)
    (Finset.prod_nonneg fun _ _ => pow_nonneg (nu_pos _).le _)

end
end QED.PowerCounting
end
