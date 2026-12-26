/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.OrderNineTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Arbitrarily sharp enclosures suffice for an exact order-nine coefficient -/

@[expose] public section
open Filter Topology QED.WickModel
namespace QED.OrderNine

theorem monotone {P : Params} {G H : ℂ → Prop}
    (h : eventual P G) (hi : ∀ z, G z → H z) : eventual P H := by
  obtain ⟨R,hR⟩ := h
  refine ⟨R, fun a b c d ha hb hc hd h₁ h₂ => ?_⟩
  obtain ⟨δ,hδ,L,hL⟩ := hR a b c d ha hb hc hd h₁ h₂
  refine ⟨δ,hδ,L,fun m Λ hm hΛ hm' hΛ' => ?_⟩
  obtain ⟨hex,hx⟩ := hL m Λ hm hΛ hm' hΛ'
  refine ⟨hex, fun D hD => ?_⟩
  obtain ⟨Q,hQ,hp⟩ := hx D hD
  refine ⟨Q,hQ,fun p' p hv => ?_⟩
  obtain ⟨he,hg⟩ := hp p' p hv
  exact ⟨he,fun V hV => ⟨(hg V hV).1,fun F hF => hi _ ((hg V hV).2 F hF)⟩⟩

theorem dist_cast (A B : ℝ) : dist (A:ℂ) (B:ℂ) = dist A B := by
  rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,dist_eq_norm]

theorem from_sequence {a r : ℕ → ℝ} (ha : ∀ n, Window (a n) (r n))
    (hr : Tendsto r atTop (𝓝 0)) :
    ∃ A, Target A ∧ Tendsto a atTop (𝓝 A) ∧ ∀ n, dist (a n) A ≤ r n := by
  have hc : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨N,fun m hm n hn => (overlap (ha m) (ha n)).trans_lt
      (by have h := hN m hm; have h' := hN n hn; linarith)⟩
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete hc
  have he (n : ℕ) : dist (a n) A ≤ r n := by
    have h := le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hA)
      (tendsto_const_nhds.add hr) (Eventually.of_forall (fun m => overlap (ha n) (ha m)))
    simpa using h
  refine ⟨A,?_,hA,he⟩
  intro P hp hm η hη
  obtain ⟨n,hn⟩ := (hr.eventually (gt_mem_nhds (show 0 < η/4 by positivity))).exists
  refine monotone (ha n P hp hm (η/2) (half_pos hη)) ?_
  intro z hz
  have hd := dist_triangle z (a n : ℂ) (A:ℂ)
  rw [dist_cast,dist_eq_norm,dist_eq_norm] at hd
  linarith [he n]

theorem from_windows (h : ∀ ε : ℝ, 0 < ε → ∃ a : ℚ, Window a ε) :
    ∃! A, Target A := by
  choose a ha using fun n : ℕ => h (1/(n+1:ℝ)) (by positivity)
  obtain ⟨A,hA,_⟩ := from_sequence (a := fun n => (a n:ℝ))
    ha tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨A,hA,fun _ hB => unique hB hA⟩

theorem rational_windows {A : ℝ} (h : Target A) (ε : ℝ) (he : 0 < ε) :
    ∃ a : ℚ, Window a ε := by
  obtain ⟨a,ha,hε⟩ := exists_rat_btwn (show A < A+ε by linarith)
  refine ⟨a,fun P hp hm η hη => monotone (h P hp hm η hη) ?_⟩
  intro z hz
  have hd := dist_triangle z (A:ℂ) ((a:ℝ):ℂ)
  rw [dist_cast,dist_eq_norm,dist_eq_norm,Real.dist_eq,abs_of_neg (sub_neg.mpr ha)] at hd
  linarith

theorem equivalence :
    (∃! A, Target A) ↔ ∀ ε : ℝ, 0 < ε → ∃ a : ℚ, Window a ε :=
  ⟨fun ⟨_,h,_⟩ => rational_windows h,from_windows⟩

end QED.OrderNine
end
