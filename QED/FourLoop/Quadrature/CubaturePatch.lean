/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CubatureSeries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint finite box certificates with exact moments and a single global error
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open MeasureTheory QFT.Slopes
namespace QFT.Cubature
noncomputable section

variable {n k r d e : ℕ} {x y : Point n} {g : Point n → ℝ} {f : Point n → ℂ}
variable {B a C : ℝ} {p q : Terms n}

theorem increasing (hg : Denominator d g) (hx : x ∈ orthant n) (hy : y ∈ orthant n)
    (h : x ≤ y) : raw d g (aug x) ≤ raw d g (aug y) := by
  have hle : ∀ i, aug x i ≤ 1 * aug y i := by
    intro i
    induction i using Fin.lastCases with
    | last => simp [aug_last]
    | cast i => simpa [aug_first] using h i
  simpa using hg.grows _ (aug_pos hy) _ (aug_pos hx) 1 le_rfl hle

def factor (d : ℕ) := 1+1/width d

theorem factor_gt (d : ℕ) : 1 < factor d :=
  lt_add_of_pos_right _ (div_pos one_pos (width_pos d))

namespace Box
variable {S : Box n}

def FitsDegree (d : ℕ) (S : Box n) := ∀ i, S.hi i ≤ factor d * S.lo i

def Valid (d : ℕ) (g : Point n → ℝ) (S : Box n) (c : ℝ) :=
  raw d g (aug S.hi) ≤ c ∧ c ≤ 2 * raw d g (aug S.lo)

theorem valid (hg : Denominator d g) (h : FitsDegree d S) :
    Valid d g S (raw d g (aug S.hi)) := by
  have he : ∀ i, aug S.hi i ≤ factor d * aug S.lo i := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa [aug_last] using (factor_gt d).le
    | cast i => simpa [aug_first] using h i
  refine ⟨le_rfl,(hg.grows _ (aug_pos S.pos) _ (aug_pos S.top) _ (factor_gt d).le he).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (unit_power d) (hg.raw_pos (aug_pos S.pos)).le

theorem accurate {m : ℕ} {c : ℝ} (hx : x ∈ S.region) (hg : Denominator d g)
    (hp : Identity e g f p) (hq : DenIdentity d g q) (hd : d = e+(n+1))
    (hc : Valid d g S c) :
    ‖project f x - read (partialSum m c p q) x‖ ≤ (1/2:ℝ)^m * ‖project f x‖ := by
  obtain ⟨h₁,h₂⟩ := S.bounds hx
  have hv := S.inside hx
  exact relative m hv hp hq hd ((hg.raw_pos (aug_pos S.top)).trans_le hc.1)
    ((increasing hg hv S.top h₂).trans hc.1)
    (hc.2.trans (mul_le_mul_of_nonneg_left (increasing hg S.pos hv h₁) (by norm_num)))

end Box

variable {ι : Type} [Fintype ι] {S : ι → Box n}

/-- Larger boxes are allowed if justified by direct denominator bounds.
This interface permits more than one choice of series length. -/
structure Certificate (k d : ℕ) (a : ℝ) (g : Point n → ℝ) (S : ι → Box n)
    (c : ι → ℝ) (m : ι → ℕ) : Prop where
  separate : ∀ i j x, x ∈ (S i).region → x ∈ (S j).region → i = j
  full : ∀ x ∈ core n k a, ∃ i, x ∈ (S i).region
  scale : ∀ i, Box.Valid d g (S i) (c i)
  depth : ∀ i, (1/2:ℝ) ^ m i ≤ a

def fitPoly (S : ι → Box n) (p : ι → Terms n) (x : Point n) :=
  ∑ i, (S i).region.indicator (read (p i)) x

def output (S : ι → Box n) (p : ι → Terms n) := ∑ i, (S i).value (p i)

theorem fit_integral (S : ι → Box n) (p : ι → Terms n) :
    IntegrableOn (fitPoly S p) (orthant n) ∧
      (∫ x in orthant n, fitPoly S p x) = output S p := by
  have hi (i) : IntegrableOn ((S i).region.indicator (read (p i))) (orthant n) :=
    (integrable_indicator_iff (S i).measurable |>.mpr ((S i).integrable _)).integrableOn
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  unfold fitPoly
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_indicator (S i).measurable,Set.inter_eq_right.mpr (S i).inside,Box.exact]

namespace Certificate
variable {c : ι → ℝ} {m : ι → ℕ}

theorem estimate (H : Certificate k d a g S c m) (hg : Denominator d g)
    (hp : Identity e g f p) (hq : DenIdentity d g q) (hd : d = e+(n+1)) :
    Fits k a f (fitPoly S (fun i => partialSum (m i) (c i) p q)) := by
  classical
  intro x _
  by_cases hx : ∃ i, x ∈ (S i).region
  · obtain ⟨i,hi⟩ := hx
    left
    rw [fitPoly,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Set.indicator_of_mem hi]
    · exact (Box.accurate (m:=m i) hi hg hp hq hd (H.scale i)).trans
        (mul_le_mul_of_nonneg_right (H.depth i) (norm_nonneg _))
    · intro j _ hj
      exact Set.indicator_of_notMem (fun h => hj (H.separate _ _ _ h hi)) _
  · right
    exact ⟨fun hm => hx (H.full x hm),Finset.sum_eq_zero fun i _ =>
      Set.indicator_of_notMem (fun h => hx ⟨i,h⟩) _⟩

theorem result (H : Certificate k d a g S c m) (hk : 0 < k) (ha : 0 < a)
    (he : Edge (pull k f) B) (hf : IntegrableOn f (simplexSet n)) (hg : Denominator d g)
    (hp : Identity e g f p) (hq : DenIdentity d g q) (hd : d = e+(n+1)) :
    ‖(∫ x in simplexSet n, f x) - output S (fun i => partialSum (m i) (c i) p q)‖ ≤ a * B := by
  rw [← (fit_integral _ _).2]
  exact discrepancy hk ha he hf (fit_integral _ _).1 (H.estimate hg hp hq hd)

end Certificate

end
end QFT.Cubature
end
