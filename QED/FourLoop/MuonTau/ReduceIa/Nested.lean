module

public import QED.FourLoop.SetOne.BubbleNested

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory QED.TwoLoop.NestedVPFubiniBound
open QED.WickModel

namespace QED.ChainPilot.Energy

/-- Exchange one spatial bubble variable for a family of independently regulated bubbles. -/
theorem mixed_step {n : ℕ} (B : Fin (n+1) → Params) (hp : ∀ i, Regular (B i))
    (w : Spatial) (a : Fin (n+1) → Pair) (O : ℝ → ℂ) (hO : StronglyMeasurable O)
    (dO : DecaysLike O (4*(n+1)+6)) (v : Fin n → Spatial) :
    (Integrable fun x => ∫ t, O t * ∏ i, slice (B i) w (a i) t ((Fin.cons x v : Fin (n+1) → Spatial) i)) ∧
    (∫ x, ∫ t, O t * ∏ i, slice (B i) w (a i) t ((Fin.cons x v : Fin (n+1) → Spatial) i)) =
    ∫ t, O t * full (B 0) w (a 0) t * ∏ i : Fin n, slice (B i.succ) w (a i.succ) t (v i) := by
  let g := fun (i : Fin n) (t : ℝ) => slice (B i.succ) w (a i.succ) t (v i)
  let R := fun t => O t * ∏ i, g i t
  have hm : StronglyMeasurable R := by
    refine hO.mul (Finset.stronglyMeasurable_fun_prod _ fun i _ => ?_)
    have hi : Measurable fun t : ℝ => (t, v i) := measurable_id.prodMk measurable_const
    simpa only [Function.comp_def,g] using (slice_meas (hp i.succ) w (a i.succ)).comp_measurable hi
  have hd : DecaysLike R 10 :=
    (dO.mul (prod_decay g fun i => slice_decays (hp i.succ) w (a i.succ) (v i))).mono (by omega)
  have hn := mixed_int (hp 0) w (a 0) R hm hd
  have he := integral_integral_swap (f := fun t x => R t * slice (B 0) w (a 0) t x) hn
  have heq (x : Spatial) (t : ℝ) := show O t * ∏ i, slice (B i) w (a i) t ((Fin.cons x v : Fin (n+1) → Spatial) i) =
      R t * slice (B 0) w (a 0) t x by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, R, g]
    ring
  simp_rw [heq]
  refine ⟨hn.integral_prod_right, ?_⟩
  rw [← he]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  rw [integral_const_mul, ← full_eq]
  unfold R g
  ring

/-- Repeated spatial exchanges for a finite sum. Only the spatial integral of the total
energy reading is assumed integrable. -/
theorem mixed_iterated {ι : Type} [Fintype ι] {n : ℕ}
    (B : ι → Fin n → Params) (hp : ∀ j i, Regular (B j i)) (w : Spatial)
    (a : ι → Fin n → Pair) (O : ι → ℝ → ℂ)
    (hO : ∀ j, StronglyMeasurable (O j)) (dO : ∀ j, DecaysLike (O j) (4*n+6))
    (hi : Integrable fun v : Fin n → Spatial => ∑ j, ∫ t, O j t *
      ∏ i, slice (B j i) w (a j i) t (v i)) :
    (∫ v : Fin n → Spatial, ∑ j, ∫ t, O j t * ∏ i, slice (B j i) w (a j i) t (v i)) =
      ∑ j, ∫ t, O j t * ∏ i, full (B j i) w (a j i) t := by
  induction n generalizing O with
  | zero =>
    rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → Spatial), integral_dirac]
    simp
  | succ n ih =>
    obtain ⟨hi', he⟩ := split_succ _ hi
    have ht := hi'.integral_prod_right
    rw [he, integral_prod_symm _ hi']
    have hs (v : Fin n → Spatial) :
        (∫ x, ∑ j, ∫ t, O j t * ∏ i, slice (B j i) w (a j i) t ((Fin.cons x v : Fin (n+1) → Spatial) i)) =
        ∑ j, ∫ t, (O j t * full (B j 0) w (a j 0) t) *
          ∏ i : Fin n, slice (B j i.succ) w (a j i.succ) t (v i) := by
      rw [integral_finsetSum _ fun j _ => (mixed_step (B j) (hp j) w (a j) (O j) (hO j) (dO j) v).1]
      exact Finset.sum_congr rfl fun j _ =>
        (mixed_step (B j) (hp j) w (a j) (O j) (hO j) (dO j) v).2
    simp_rw [hs] at ht ⊢
    rw [ih (fun j i => B j i.succ) (fun j i => hp j i.succ) (fun j i => a j i.succ)
      (fun j t => O j t * full (B j 0) w (a j 0) t)
      (fun j => (hO j).mul (full_meas (hp j 0) w (a j 0)))
      (fun j => ((dO j).mul (full_decays (hp j 0) w (a j 0))).mono (by omega)) ht]
    refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Fin.prod_univ_succ, mul_assoc]

end QED.ChainPilot.Energy
end
end
