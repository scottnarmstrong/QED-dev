/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7Analytic
import QED.Integration.SimplexMerge
import QED.TwoLoop.UnitXGraphChengWuSet

/-!
# The dotted I7 moments in the gauge b + c = 1

The density and its logarithmic moment both have homogeneity degree -6.
Cheng–Wu with the constraint on the two corresponding coordinates gives a
product chart with one bounded parameter.
-/

public section

open MeasureTheory Set Real QED.Integration.Feynman
open QED.Integration.TwoLoop QED.Integration.ChengWu QED.Integration.SimplexMerge
open QED.TwoLoop.UnitXGraph

namespace QED.ThreeLoopE

private def i7CoordsEquiv : (Fin 5 → ℝ) ≃ᵐ I4Coords :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr
          ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
            ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ => ℝ)))))))

private theorem measurePreserving_i7CoordsEquiv : MeasurePreserving i7CoordsEquiv := by
  unfold i7CoordsEquiv
  exact ((((MeasurePreserving.id volume).prod
    ((((MeasurePreserving.id volume).prod
      ((((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ => ℝ)))).comp
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)))).comp
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)))).comp
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0))

private theorem i7CoordsEquiv_apply (x : Fin 5 → ℝ) :
    i7CoordsEquiv x = (x 0, x 1, x 2, x 3, x 4) := by
  rfl

private theorem preimage_i4Dom :
    i7CoordsEquiv ⁻¹' i4Dom = QED.Integration.ChengWu.openSimplex 5 := by
  ext x
  simp [i7CoordsEquiv_apply, i4Dom, QED.Integration.ChengWu.mem_openSimplex,
    Fin.forall_fin_succ, Fin.sum_univ_succ, add_assoc, and_assoc]

private theorem measurableSet_i4Dom : MeasurableSet i4Dom := by
  unfold i4Dom
  simp only [Set.ofPred_and]
  exact (measurableSet_lt measurable_const (by fun_prop)).inter
    ((measurableSet_lt measurable_const (by fun_prop)).inter
      ((measurableSet_lt measurable_const (by fun_prop)).inter
        ((measurableSet_lt measurable_const (by fun_prop)).inter
          ((measurableSet_lt measurable_const (by fun_prop)).inter
            (measurableSet_lt (by fun_prop) measurable_const)))))

/-- The projective density, weighted by a power of its regulator logarithm. -/
@[expose] noncomputable def i7ParamMoment (k : ℕ) (a b c l m n : ℝ) : ℝ :=
  (4 * log (i7U a b c l m n) - 3 * log (i7F a b c l m n)) ^ k *
    (a / (i7U a b c l m n * i7F a b c l m n))

private theorem i7ParamMoment_smul (k : ℕ) {a b c l m n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) :
    i7ParamMoment k (t * a) (t * b) (t * c) (t * l) (t * m) (t * n) =
      (t ^ 6)⁻¹ * i7ParamMoment k a b c l m n := by
  have hu : i7U (t * a) (t * b) (t * c) (t * l) (t * m) (t * n) =
      t ^ 3 * i7U a b c l m n := by unfold i7U; ring
  have hf : i7F (t * a) (t * b) (t * c) (t * l) (t * m) (t * n) =
      t ^ 4 * i7F a b c l m n := by unfold i7F; ring
  have hu0 : 0 < i7U a b c l m n := by unfold i7U; positivity
  have hf0 : 0 < i7F a b c l m n := by unfold i7F; positivity
  unfold i7ParamMoment
  rw [hu, hf, Real.log_mul (by positivity) hu0.ne', Real.log_mul (by positivity) hf0.ne',
    Real.log_pow, Real.log_pow]
  push_cast
  rw [show 4 * (3 * log t + log (i7U a b c l m n)) -
    3 * (4 * log t + log (i7F a b c l m n)) =
      4 * log (i7U a b c l m n) - 3 * log (i7F a b c l m n) by ring]
  field_simp

private noncomputable def i7MomentFin (k : ℕ) (z : Fin 6 → ℝ) : ℝ :=
  i7ParamMoment k (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)

private theorem i7MomentFin_chart (k : ℕ) (x : Fin 5 → ℝ) :
    i7LogWeight (i7CoordsEquiv x) ^ k * i7Density (i7CoordsEquiv x) =
      i7MomentFin k (simplexPoint x) := by
  simp only [i7CoordsEquiv_apply, i7LogWeight, i7Density, i4Last, i7MomentFin, i7ParamMoment,
    show (0 : Fin 6) = (0 : Fin 5).castSucc from rfl,
    show (1 : Fin 6) = (1 : Fin 5).castSucc from rfl,
    show (2 : Fin 6) = (2 : Fin 5).castSucc from rfl,
    show (3 : Fin 6) = (3 : Fin 5).castSucc from rfl,
    show (4 : Fin 6) = (4 : Fin 5).castSucc from rfl,
    show (5 : Fin 6) = Fin.last 5 from rfl, simplexPoint_castSucc, simplexPoint_last]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

private noncomputable def i7GaugeMomentFin (k : ℕ) (z : Fin 6 → ℝ) : ℝ :=
  i7MomentFin k (z ∘ Equiv.swap 2 5)

private theorem i7GaugeMomentFin_smul (k : ℕ) (z : Fin 6 → ℝ) (hz : ∀ i, 0 < z i)
    (t : ℝ) (ht : 0 < t) :
    i7GaugeMomentFin k (t • z) = (t ^ 6)⁻¹ • i7GaugeMomentFin k z := by
  unfold i7GaugeMomentFin i7MomentFin
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  exact i7ParamMoment_smul _ (hz _) (hz _) (hz _) (hz _) (hz _) (hz _) ht

/-- Gauge chart in order (a, b, n, l, m), with c = 1 - b. -/
@[expose] def i7GaugeDom : Set I4Coords :=
  Ioi 0 ×ˢ (Ioo 0 1 ×ˢ (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)))

/-- The density of the moment on the gauge chart. -/
@[expose] noncomputable def i7GaugeMoment (k : ℕ) (x : I4Coords) : ℝ :=
  i7ParamMoment k x.1 x.2.1 (1 - x.2.1) x.2.2.2.1 x.2.2.2.2 x.2.2.1

private theorem i7GaugeDom_preimage :
    i7CoordsEquiv ⁻¹' i7GaugeDom = cwSet ({1} : Finset (Fin 5)) := by
  ext x
  simp only [mem_preimage, i7CoordsEquiv_apply, i7GaugeDom, mem_prod, mem_Ioi, mem_Ioo,
    mem_cwSet, Finset.sum_singleton, Fin.forall_fin_succ, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.forall_iff]
  tauto

private theorem i7GaugeMomentFin_chart (k : ℕ) (x : Fin 5 → ℝ) :
    i7GaugeMomentFin k (Fin.snoc x (1 - ∑ i ∈ ({1} : Finset (Fin 5)), x i)) =
      i7GaugeMoment k (i7CoordsEquiv x) := by
  have hsnoc (r : ℝ) (i : Fin 5) : (Fin.snoc (α := fun _ : Fin 6 => ℝ) x r) i.castSucc = x i :=
    Fin.snoc_castSucc (α := fun _ : Fin 6 => ℝ) r x i
  simp only [i7GaugeMomentFin, i7MomentFin, Function.comp_apply,
    show Equiv.swap (2 : Fin 6) 5 0 = (0 : Fin 5).castSucc from by decide,
    show Equiv.swap (2 : Fin 6) 5 1 = (1 : Fin 5).castSucc from by decide,
    show Equiv.swap (2 : Fin 6) 5 2 = Fin.last 5 from by decide,
    show Equiv.swap (2 : Fin 6) 5 3 = (3 : Fin 5).castSucc from by decide,
    show Equiv.swap (2 : Fin 6) 5 4 = (4 : Fin 5).castSucc from by decide,
    show Equiv.swap (2 : Fin 6) 5 5 = (2 : Fin 5).castSucc from by decide,
    Fin.snoc_last, hsnoc, Finset.sum_singleton, i7GaugeMoment, i7CoordsEquiv_apply]

/-- The integral of each moment agrees with the integral in the gauge chart. -/
theorem integral_i7_moment_gauge (k : ℕ) :
    (∫ x in i4Dom, i7LogWeight x ^ k * i7Density x) =
      ∫ x in i7GaugeDom, i7GaugeMoment k x := by
  rw [← measurePreserving_i7CoordsEquiv.setIntegral_preimage_emb
      i7CoordsEquiv.measurableEmbedding, preimage_i4Dom,
    ← setIntegral_congr_set (simplexSet_ae_eq_openSimplex (0 : Fin 5)),
    ← (measurePreserving_i7CoordsEquiv.setIntegral_preimage_emb
      i7CoordsEquiv.measurableEmbedding (i7GaugeMoment k) i7GaugeDom), i7GaugeDom_preimage]
  calc
    _ = ∫ x in simplexSet 5, i7MomentFin k (simplexPoint x) :=
      setIntegral_congr_fun (measurableSet_simplexSet _) fun x _ => i7MomentFin_chart k x
    _ = ∫ x in simplexSet 5, i7GaugeMomentFin k (simplexPoint x) :=
      (integral_simplex_comp_perm (Equiv.swap 2 5) (i7MomentFin k)).symm
    _ = ∫ x in cwSet ({1} : Finset (Fin 5)),
        i7GaugeMomentFin k (Fin.snoc x (1 - ∑ i ∈ ({1} : Finset (Fin 5)), x i)) :=
      integral_simplex_chengWuSet (by decide) _ _ (i7GaugeMomentFin_smul k)
    _ = _ := setIntegral_congr_fun (measurableSet_cwSet _) fun x _ => i7GaugeMomentFin_chart k x

/-- The first two moments are integrable in the gauge chart. -/
theorem integrableOn_i7_moment_gauge {k : ℕ} (hk : k ≤ 1) :
    IntegrableOn (i7GaugeMoment k) i7GaugeDom := by
  have h := integrableOn_i7_moment hk
  rw [← measurePreserving_i7CoordsEquiv.integrableOn_comp_preimage
      i7CoordsEquiv.measurableEmbedding, preimage_i4Dom,
    IntegrableOn, ← Measure.restrict_congr_set (simplexSet_ae_eq_openSimplex (0 : Fin 5)),
    ← IntegrableOn] at h
  have h' := (integrableOn_congr_fun (fun x _ => i7MomentFin_chart k x)
    (measurableSet_simplexSet 5)).mp h
  have h'' := (integrableOn_simplex_comp_perm_iff (Equiv.swap 2 5) (i7MomentFin k)).mpr h'
  rw [← measurePreserving_i7CoordsEquiv.integrableOn_comp_preimage
    i7CoordsEquiv.measurableEmbedding, i7GaugeDom_preimage]
  exact (integrableOn_congr_fun (fun x _ => i7GaugeMomentFin_chart k x)
    (measurableSet_cwSet _)).mp
    ((integrableOn_simplex_chengWuSet_iff (by decide) _ _ (i7GaugeMomentFin_smul k)).mp h'')

end QED.ThreeLoopE
