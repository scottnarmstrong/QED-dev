/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowExpand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subtract at a reference mass taken from the original spectrum
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

open scoped Classical
variable {ι F : Type} [Fintype ι]

def attach (b : F) (i : ι) (a : Labels ι F) : Labels ι F :=
  fun j => if j = i then b :: a j else a j

theorem attach_count (b : F) (i : ι) (a : Labels ι F) :
    count (attach b i a) = count a + 1 := by
  have h (j : ι) : ((attach b i a) j).length = (a j).length + if j=i then 1 else 0 := by
    unfold attach; split <;> simp
  simp [count,h,Finset.sum_add_distrib]

def nextWeight (b : F) (μ : F → ℝ) (w : F → ℂ) (f : F) : ℂ :=
  -w f * ((μ f:ℂ)^2 - (μ b:ℂ)^2)

theorem inverse_pair {A B c : ℂ} (ha : A ≠ 0) (hb : B ≠ 0) (he : A - B = c) :
    A⁻¹ = B⁻¹ - c * (A⁻¹ * B⁻¹) := by
  rw [← he]
  field_simp
  ring

theorem cut_one {μ : F → ℝ} (b m : F) (i : ι) (S : Finset ι) (hi : i ∉ S)
    (a : Labels ι F) (k : Kernels ι F) (hk : Resolvent μ k) :
    listed (poles b (insert i S) a m) k = listed (poles b S a m) k -
      ((μ m:ℂ)^2 - (μ b:ℂ)^2) * listed (poles b (insert i S) (attach b i a) m) k := by
  let y (a : Labels ι F) (S : Finset ι) (j : ι) := ((poles b S a m j).map (k j)).prod
  let r := Finset.univ.erase i
  have off (c : Labels ι F) (T : Finset ι)
      (h : ∀ j ≠ i, c j = a j ∧ (j ∈ T ↔ j ∈ S)) :
      listed (poles b T c m) k = y c T i * ∏ j ∈ r, y a S j := by
    rw [listed,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => ?_)
    obtain ⟨he,ht⟩ := h j (Finset.mem_erase.mp hj).1
    simp only [y,poles,he,ht]
  rw [off a (insert i S) (by intro j hj; simp [hj]), off a S (by simp),
    off (attach b i a) (insert i S) (by intro j hj; simp [attach,hj])]
  have hm : y a (insert i S) i = k i m * ((a i).map (k i)).prod := by simp [y,poles]
  have hz : y a S i = k i b * ((a i).map (k i)).prod := by simp [y,poles,hi]
  have hd : y (attach b i a) (insert i S) i =
      k i m * (k i b * ((a i).map (k i)).prod) := by simp [y,poles,attach]
  rw [hm,hz,hd]
  linear_combination (((a i).map (k i)).prod * ∏ j ∈ r, y a S j) * hk i m b

theorem reduce [Fintype F] (b : F) (μ : F → ℝ) (w : F → ℂ) (i : ι) (S : Finset ι)
    (hi : i ∉ S) (a : Labels ι F) (k : Kernels ι F) (hk : Resolvent μ k) :
    combination b w (insert i S) a k = combination b w S a k +
      combination b (nextWeight b μ w) (insert i S) (attach b i a) k := by
  unfold combination
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [cut_one _ _ _ _ hi _ _ hk,nextWeight]
  ring

end
end QED.PowerCounting
end
