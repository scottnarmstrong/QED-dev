/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.BubbleSlices

/-!
# Exchange the spatial bubble variables one at a time

We only assume integrability of the result of doing the energies first.
Absolute integrability of the original integrand over all spacetime
components at once is never postulated.
-/

@[expose] public section
open MeasureTheory QED.TwoLoop.NestedVPFubiniBound QED.ChainProof.RepsIntBB
open QED.WickModel
namespace QED.ChainPilot.Energy
noncomputable section

theorem split_succ {X : Type} [MeasureSpace X] [SigmaFinite (volume : Measure X)] {n : ℕ}
    (f : (Fin (n+1) → X) → ℂ) (hf : Integrable f) :
    Integrable (fun y : X × (Fin n → X) => f (Fin.cons y.1 y.2))
      ((volume : Measure X).prod volume) ∧
    (∫ x, f x) = ∫ y : X × (Fin n → X), f (Fin.cons y.1 y.2) ∂((volume : Measure X).prod volume) := by
  have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm
  rw [← e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)] at hf
  rw [← e.integral_comp' f]
  have h : ∀ y : X × (Fin n → X),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm y =
        Fin.cons y.1 y.2 := by
    intro y
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  simp only [Function.comp_def,h] at hf ⊢
  exact ⟨hf,rfl⟩

theorem prod_decay {n : ℕ} {d : ℤ} (g : Fin n → ℝ → ℂ) (hg : ∀ i, DecaysLike (g i) d) :
    DecaysLike (fun t => ∏ i, g i t) (n*d) := by
  induction n with
  | zero => simpa using DecaysLike.const (1:ℂ)
  | succ n ih =>
    have h := (hg 0).mul (ih (fun i => g i.succ) fun i => hg _)
    rw [show ((↑(n+1:ℕ) : ℤ)*d) = d+n*d by push_cast; ring]
    exact h.congr fun t => (Fin.prod_univ_succ (fun i => g i t)).symm

theorem time_int {g : ℝ → ℂ} (hg : StronglyMeasurable g) (hd : DecaysLike g 6) :
    Integrable g := by
  obtain ⟨C,hC⟩ := hd.mono (n':=2) (by decide)
  have hi : Integrable axis := integrable_inv_one_add_abs_pow (by decide)
  refine (hi.const_mul C).mono' hg.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  simpa only [axis,zpow_neg,zpow_two, sq] using hC t

variable {P : Params} (hp : Regular P) (w : Spatial)
include hp

theorem remaining (n : ℕ) (a : Fin n → Pair) (O : ℝ → ℂ) (hO : StronglyMeasurable O)
    (dO : DecaysLike O (4*n+6)) :
    Integrable fun t => O t * ∏ i, full P w (a i) t := by
  have h := prod_decay (fun i => full P w (a i)) (fun i => full_decays hp w (a i))
  exact time_int (hO.mul (Finset.stronglyMeasurable_fun_prod _ fun i _ => full_meas hp w (a i)))
    ((dO.mul h).mono (by omega))

theorem step (n : ℕ) (a : Fin (n+1) → Pair) (O : ℝ → ℂ) (hO : StronglyMeasurable O)
    (dO : DecaysLike O (4*(n+1)+6)) (v : Fin n → Spatial) :
    (∫ x, ∫ t, O t * ∏ i, slice P w (a i) t (Fin.cons x v i)) =
    ∫ t, O t * full P w (a 0) t * ∏ i : Fin n, slice P w (a i.succ) t (v i) := by
  let g := fun (i : Fin n) (t : ℝ) => slice P w (a i.succ) t (v i)
  let R := fun t => O t * ∏ i, g i t
  have hm : StronglyMeasurable R := by
    refine hO.mul (Finset.stronglyMeasurable_fun_prod _ fun i _ => ?_)
    have hi : Measurable fun t : ℝ => (t, v i) := measurable_id.prodMk measurable_const
    simpa only [Function.comp_def,g] using (slice_meas hp w (a i.succ)).comp_measurable hi
  have hd : DecaysLike R 10 :=
    (dO.mul (prod_decay g fun i => slice_decays hp w (a i.succ) (v i))).mono (by omega)
  have hn := mixed_int hp w (a 0) R hm hd
  have he := integral_integral_swap (f:=fun t x => R t * slice P w (a 0) t x) hn
  calc
    _ = ∫ x, ∫ t, R t * slice P w (a 0) t x := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,R,g]
      ring
    _ = _ := by
      rw [← he]
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      dsimp only
      rw [integral_const_mul,← full_eq]
      unfold R g
      ring

theorem iterated (n : ℕ) (a : Fin n → Pair) (O : ℝ → ℂ) (hO : StronglyMeasurable O)
    (dO : DecaysLike O (4*n+6))
    (hi : Integrable fun v : Fin n → Spatial => ∫ t, O t * ∏ i, slice P w (a i) t (v i)) :
    (∫ v : Fin n → Spatial, ∫ t, O t * ∏ i, slice P w (a i) t (v i)) =
    ∫ t, O t * ∏ i, full P w (a i) t := by
  induction n generalizing O with
  | zero =>
    rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → Spatial),integral_dirac]
    simp
  | succ n ih =>
    obtain ⟨hi',he⟩ := split_succ _ hi
    have ht := hi'.integral_prod_right
    rw [he,integral_prod_symm _ hi']
    have hs := step hp w n a O hO (dO.mono (by omega))
    simp_rw [hs] at ht ⊢
    rw [ih (fun i => a i.succ) (fun t => O t * full P w (a 0) t)
      (hO.mul (full_meas hp w (a 0))) ((dO.mul (full_decays hp w (a 0))).mono (by omega)) ht]
    exact integral_congr_ae (ae_of_all _ fun t => by dsimp only; rw [Fin.prod_univ_succ, mul_assoc])

end
end QED.ChainPilot.Energy
end
