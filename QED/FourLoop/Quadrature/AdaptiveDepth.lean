/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.AdaptiveProof

/-!
# A finite subdivision exists for every accuracy
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint continuous_simplexPoint ae_simplexPoint_ne_zero)
namespace QFT.PowerSimplex
noncomputable section
variable {n : ℕ}
namespace Adaptive
open Complex
variable {f : Point n → ℂ}

variable {r : ℚ} {m : Fin n → ℕ}
theorem approx (hr : 0 < (r:ℝ)) (z : ℂ) :
    ∃ d : Disc, d.r = r ∧ ‖z-d.center‖ < (r:ℝ)/2 := by
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show z.re - (r:ℝ)/4 < z.re by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show z.im - (r:ℝ)/4 < z.im by linarith)
  refine ⟨⟨a,b,r⟩, rfl, (norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  simp only [Disc.center, sub_re, sub_im, add_re, add_im, ratCast_re, ratCast_im, mul_I_re, mul_I_im,
    neg_zero,add_zero,zero_add, abs_of_pos (sub_pos.mpr ha'),abs_of_pos (sub_pos.mpr hb')]
  linarith

def Resolution (m : Fin n → ℕ) (r : ℚ) (f : Point n → ℂ) :=
  ∀ x ∈ cube n, ∀ y ∈ cube n, (∀ i, |x i - y i| ≤ (1/2:ℝ) ^ m i) →
    ‖f x - f y‖ < (r:ℝ)/2

def reduce (i : Fin n) (m : Fin n → ℕ) := fun j => if j = i then m j - 1 else m j

theorem child (h : Resolution m r f) (i : Fin n) (hi : 0 < m i) (b : Bool) :
    Resolution (reduce i m) r (f ∘ piece i b) := by
  intro x hx y hy hd
  refine h _ (piece_maps _ _ hx) _ (piece_maps _ _ hy) fun j => ?_
  by_cases he : j = i
  · subst j
    have hj := hd i
    simp only [reduce,↓reduceIte] at hj
    simp only [piece,↓reduceIte,← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [show (1/2:ℝ) ^ m i = (1/2:ℝ) ^ (m i-1) * (1/2) by
        rw [← pow_succ,Nat.sub_add_cancel hi]]
    linarith
  · simpa [piece,reduce,he] using hd j

theorem smaller (i : Fin n) (hi : 0 < m i) :
    ∑ j, reduce i m j < ∑ j, m j := by
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · unfold reduce; split <;> omega
  · simp only [reduce,↓reduceIte]; omega

theorem terminal (hr : 0 < (r:ℝ)) (h : Resolution m r f) (hz : ∀ i, m i = 0) :
    ∃ T : Tree n, T.Valid f ∧ T.result.r = r := by
  obtain ⟨d,hd,he⟩ := approx hr (f 0)
  refine ⟨.leaf d, ?_,hd⟩
  intro x hx
  have h0 : (0:Point n) ∈ cube n := ⟨le_rfl,fun i => zero_le_one⟩
  have hh := h x hx _ h0 fun i => by
    simpa [hz,abs_of_nonneg (show 0 ≤ x i from hx.1 i)] using (show x i ≤ 1 from hx.2 i)
  rw [Disc.Covers,hd]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f 0) _).trans (by linarith)

theorem finite {m : Fin n → ℕ} {f : Point n → ℂ} (hr : 0 < (r:ℝ)) (h : Resolution m r f) :
    ∃ T : Tree n, T.Valid f ∧ T.result.r = r := by
  by_cases hi : ∃ i, 0 < m i
  · obtain ⟨i,hi⟩ := hi
    obtain ⟨A,hA,eA⟩ := finite hr (child h i hi false)
    obtain ⟨B,hB,eB⟩ := finite hr (child h i hi true)
    refine ⟨.cut i A B,⟨hA,hB⟩,?_⟩
    simp only [Tree.result,Disc.mid,eA,eB]
    ring
  · exact terminal hr h (fun i => Nat.eq_zero_of_not_pos (fun hh => hi ⟨i,hh⟩))
termination_by ∑ i, m i
decreasing_by all_goals exact smaller _ hi

theorem complete (hf : ContinuousOn f (cube n)) (hr : 0 < (r:ℝ)) :
    ∃ T : Tree n, T.Valid f ∧ T.result.r = r := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous hf) _ (half_pos hr)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hδ (show (1/2:ℝ) < 1 by norm_num)
  apply finite (m:=fun _ => k) hr
  intro x hx y hy hd
  rw [← dist_eq_norm]
  exact h x hx y hy ((dist_pi_lt_iff hδ).2 fun i => by
    rw [Real.dist_eq]; exact (hd i).trans_lt hk)

end Adaptive

end
end QFT.PowerSimplex
end
