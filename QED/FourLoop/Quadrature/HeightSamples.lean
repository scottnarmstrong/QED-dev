/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.HeightSparse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A certified height estimate from enclosures at interior nodes
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open MvPolynomial Finset
namespace QFT.Slopes
noncomputable section

variable {n e : ℕ} {p : Terms n} {b : ℕ → ℂ}

theorem part_height (p : Terms n) (s : Finset (Fin (n+1) →₀ ℕ)) :
    ∑ j ∈ s, ‖p.coeff j‖ ≤ height p := by
  suffices ∑ j ∈ s ∩ p.support, ‖p.coeff j‖ = ∑ j ∈ s, ‖p.coeff j‖ by
    rw [← this]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => norm_nonneg _)
  refine sum_subset inter_subset_left (fun j hj nh => ?_)
  rw [show p.coeff j = 0 from not_ne_iff.mp fun he => nh (mem_inter.mpr
    ⟨hj,MvPolynomial.mem_support_iff.mpr he⟩),norm_zero]

theorem combined_height {ι : Type*} (s : Finset ι) (v : ι → ℂ) (M : ι → Terms n)
    (h : ι → ℝ) (hh : ∀ i ∈ s, ‖v i‖ ≤ h i) :
    height (∑ i ∈ s, C (v i) * M i) ≤ ∑ i ∈ s, h i * height (M i) := by
  let S := (∑ i ∈ s, C (v i) * M i).support
  have h₀ : height (∑ i ∈ s, C (v i) * M i) ≤
      ∑ j ∈ S, ∑ i ∈ s, ‖v i * (M i).coeff j‖ := by
    apply sum_le_sum
    intro j _
    rw [MvPolynomial.coeff_sum]
    simp only [coeff_C_mul]
    exact norm_sum_le _ _
  refine h₀.trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  simp only [norm_mul,← mul_sum]
  exact mul_le_mul (hh _ hi) (part_height (M i) S) (sum_nonneg fun _ _ => norm_nonneg _)
    ((norm_nonneg _).trans (hh _ hi))

def envelope (b : ℕ → ℂ) (h : Grid n e → ℝ) :=
  ∑ z ∈ active n e, h z * height (kernel b z)

theorem node_bound (hb : Function.Injective b) (hp : p.totalDegree ≤ e)
    {h : Grid n e → ℝ} (hh : ∀ z ∈ active n e, ‖eval (stock b z) p‖ ≤ h z) :
    height p ≤ envelope b h := by
  have := combined_height (active n e) (fun z => eval (stock b z) p) (kernel b) h hh
  rwa [← restore,recover hb hp] at this

def starts (k : ℕ) := (k:ℂ)+1
def coords (z : Grid n e) : Weights n := fun i => ((z i).val:ℝ)+1

theorem starts_injective : Function.Injective starts := by
  intro i j h
  exact Nat.cast_injective (R:=ℂ) (add_right_cancel h)

theorem coords_pos (z : Grid n e) : Pos (coords z) := fun i => by unfold coords;positivity

theorem coords_cast (z : Grid n e) : castW (coords z) = stock starts z := by
  funext i
  simp [castW,coords,stock,starts]

def datum (g : Point n → ℝ) (f : Point n → ℂ) (z : Grid n e) : ℂ :=
  (mass (coords z) : ℂ)^e * (f (point (coords z)) * g (point (coords z)))

theorem reconstructed {g : Point n → ℝ} {f : Point n → ℂ} (hu : Numerator e g f)
    {h : Grid n e → ℝ} (hh : ∀ z ∈ active n e, ‖datum g f z‖ ≤ h z) :
    ∃ p : Terms n, Identity e g f p ∧ height p ≤ envelope starts h := by
  obtain ⟨p,hp,hi⟩ := hu
  refine ⟨p,hi,node_bound starts_injective hp (fun z hz => ?_)⟩
  rw [← coords_cast,hi _ (coords_pos _)]
  exact hh _ hz

end
end QFT.Slopes
end
