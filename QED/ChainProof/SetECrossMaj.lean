/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal
public import QED.ThreeLoopE.SetESep
public import QED.ThreeLoopE.SetEPCRay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Majorants in the photon parameters

`PhDom g`: near `d = 4`, `d > 4`, the functions `g d` of the photon parameters have one integrable
majorant, at almost every point and there for all `d` at once.

* `PhDom.of_sepDom`: a density with one integrable majorant in all parameters gives such a function
  when it is integrated over the electron parameters.
* `PhDom.prod`: products of functions of separate photon parameters.
* `sepDom_perm`: renaming of all parameters of a dominated density.
* `PhDom.perm`, `PhDom.add`, `PhDom.sum`, `PhDom.coeff`: renaming of the photons, sums, and
  coefficients that are continuous at `d = 4`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open QED.DimReg.DilVal QED.ThreeLoopE.SetESep

namespace QED.ChainProof.SetECrossMaj

variable {m n p : ℕ}

/-! ### Two groups of parameters -/

/-- Joining two groups of parameters, as a measurable equivalence. -/
noncomputable def appendE (m n : ℕ) : (Fin m → ℝ) × (Fin n → ℝ) ≃ᵐ (Fin (m + n) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin m ⊕ Fin n => ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)

theorem appendE_apply (x : (Fin m → ℝ) × (Fin n → ℝ)) : appendE m n x = Fin.append x.1 x.2 := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  rw [appendE, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  cases j <;> simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

theorem mp_appendE (m n : ℕ) : MeasurePreserving (appendE m n)
    ((volume.restrict (orth (Fin m))).prod (volume.restrict (orth (Fin n))))
    (volume.restrict (orth (Fin (m + n)))) := by
  have h : MeasurePreserving (appendE m n) (volume.prod volume) volume :=
    (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : Fin m ⊕ Fin n => ℝ).trans
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv)
  have h1 := h.restrict_preimage_emb (appendE m n).measurableEmbedding (orth (Fin (m + n)))
  have e : appendE m n ⁻¹' orth (Fin (m + n)) = orth (Fin m) ×ˢ orth (Fin n) := by
    ext x
    rw [mem_preimage, appendE_apply, mem_orth, mem_prod, mem_orth, mem_orth, Fin.forall_fin_add]
    simp
  rwa [e, ← Measure.prod_restrict] at h1

/-- A property of almost every joint point, in two groups of parameters. -/
theorem ae_append {P : (Fin (m + n) → ℝ) → Prop} :
    (∀ᵐ a ∂volume.restrict (orth (Fin (m + n))), P a) ↔
      ∀ᵐ x ∂(volume.restrict (orth (Fin m))).prod (volume.restrict (orth (Fin n))),
        P (Fin.append x.1 x.2) := by
  rw [← (mp_appendE m n).map_eq, (appendE m n).measurableEmbedding.ae_map_iff]
  simp only [appendE_apply]

theorem integrableOn_append {Q : (Fin (m + n) → ℝ) → ℝ} : IntegrableOn Q (orth (Fin (m + n))) ↔
    Integrable (fun x : (Fin m → ℝ) × (Fin n → ℝ) => Q (Fin.append x.1 x.2))
      ((volume.restrict (orth (Fin m))).prod (volume.restrict (orth (Fin n)))) := by
  rw [IntegrableOn, ← (mp_appendE m n).integrable_comp_emb (appendE m n).measurableEmbedding]
  simp only [Function.comp_def, appendE_apply]

/-- Renaming of the parameters preserves the measure on the orthant. -/
theorem mp_perm (s : Equiv.Perm (Fin p)) : MeasurePreserving (fun a : Fin p → ℝ => a ∘ s)
    (volume.restrict (orth (Fin p))) (volume.restrict (orth (Fin p))) := by
  have hm := (volume_measurePreserving_piCongrLeft (fun _ : Fin p => ℝ) s).symm
  have hf : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin p => ℝ) s).symm = fun a => a ∘ s := by
    funext a i
    exact Equiv.piCongrLeft_symm_apply (P := fun _ : Fin p => ℝ) s a i
  have h1 := hm.restrict_preimage_emb (MeasurableEquiv.measurableEmbedding _) (orth (Fin p))
  have hs : (fun a : Fin p → ℝ => a ∘ s) ⁻¹' orth (Fin p) = orth (Fin p) := by
    ext a
    rw [mem_preimage, mem_orth, mem_orth]
    exact s.forall_congr_right (q := fun j => 0 < a j)
  rwa [hf, hs] at h1

theorem integrableOn_perm (s : Equiv.Perm (Fin p)) {Q : (Fin p → ℝ) → ℝ}
    (hQ : IntegrableOn Q (orth (Fin p))) : IntegrableOn (fun a => Q (a ∘ s)) (orth (Fin p)) :=
  (mp_perm s).integrable_comp_of_integrable hQ

/-- Renaming of the parameters of a dominated density. -/
theorem sepDom_perm (s : Equiv.Perm (Fin p)) {f : ℂ → (Fin p → ℝ) → ℂ} {N : Set ℂ}
    (h : SepDom volume (orth (Fin p)) N f) :
    SepDom volume (orth (Fin p)) N fun d α => f d (α ∘ s) := by
  obtain ⟨g, hg, b⟩ := h
  exact ⟨fun α => g (α ∘ s), integrableOn_perm s hg, fun d hd α hα =>
    b d hd _ (mem_orth.2 fun i => mem_orth.1 hα (s i))⟩

/-! ### Majorants -/

/-- **One integrable majorant in the photon parameters** for all `d` in an interval `(4, 4 + r)`, at
almost every point `a`, the same points for all `d`. -/
def PhDom (g : ℂ → (Fin p → ℝ) → ℂ) : Prop :=
  ∃ r > 0, ∃ Q : (Fin p → ℝ) → ℝ, IntegrableOn Q (orth (Fin p)) ∧
    ∀ᵐ a ∂volume.restrict (orth (Fin p)), ∀ d : ℝ, 4 < d → d < 4 + r → ‖g d a‖ ≤ Q a

/-- A density integrated over the last `q` parameters, the electron parameters. -/
noncomputable def partInt {q : ℕ} (f : (Fin (p + q) → ℝ) → ℂ) (a : Fin p → ℝ) : ℂ :=
  ∫ y in orth (Fin q), f (Fin.append a y)

theorem eventually_real {N : Set ℂ} (hN : N ∈ 𝓝 (4 : ℂ)) :
    ∃ r > 0, ∀ d : ℝ, 4 < d → d < 4 + r → (d : ℂ) ∈ N := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨r, hr, fun d h1 h2 => h ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, show (d : ℂ) - 4 = ((d - 4 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

/-- **From all parameters to the photon parameters.** -/
theorem PhDom.of_sepDom {q : ℕ} {f : ℂ → (Fin (p + q) → ℝ) → ℂ} {N : Set ℂ} (hN : N ∈ 𝓝 (4 : ℂ))
    (h : SepDom volume (orth (Fin (p + q))) N f) : PhDom fun d => partInt (f d) := by
  obtain ⟨r, hr, hd⟩ := eventually_real hN
  obtain ⟨g, hg, b⟩ := h
  have h1 := integrableOn_append.1 hg
  refine ⟨r, hr, fun a => ∫ y in orth (Fin q), g (Fin.append a y), h1.integral_prod_left, ?_⟩
  filter_upwards [h1.prod_right_ae, ae_restrict_mem measurableSet_orth] with a h2 ha d h3 h4
  refine norm_integral_le_of_norm_le h2 ((ae_restrict_mem measurableSet_orth).mono fun y hy => ?_)
  refine b d (hd d h3 h4) _ (mem_orth.2 ((Fin.forall_fin_add _).2 ⟨fun i => ?_, fun i => ?_⟩))
  exacts [by simpa using mem_orth.1 ha i, by simpa using mem_orth.1 hy i]

namespace PhDom

variable {g g' : ℂ → (Fin p → ℝ) → ℂ}

theorem mono (h : PhDom g) {r : ℝ} (hr : 0 < r) (e : ∀ᵐ a ∂volume.restrict (orth (Fin p)),
    ∀ d : ℝ, 4 < d → d < 4 + r → ‖g' d a‖ ≤ ‖g d a‖) : PhDom g' := by
  obtain ⟨s, hs, Q, hQ, b⟩ := h
  refine ⟨min r s, lt_min hr hs, Q, hQ, ?_⟩
  filter_upwards [b, e] with a b e d h1 h2
  have h3 := min_le_left r s
  have h4 := min_le_right r s
  exact (e d h1 (by linarith)).trans (b d h1 (by linarith))

theorem zero : PhDom fun _ (_ : Fin p → ℝ) => 0 :=
  ⟨1, one_pos, fun _ => 0, integrableOn_zero, by simp⟩

theorem add (h : PhDom g) (h' : PhDom g') : PhDom fun d a => g d a + g' d a := by
  obtain ⟨r, hr, Q, hQ, b⟩ := h
  obtain ⟨s, hs, Q', hQ', b'⟩ := h'
  refine ⟨min r s, lt_min hr hs, fun a => Q a + Q' a, hQ.add hQ', ?_⟩
  filter_upwards [b, b'] with a b b' d h1 h2
  have h3 := min_le_left r s
  have h4 := min_le_right r s
  exact (norm_add_le _ _).trans (add_le_add (b d h1 (by linarith)) (b' d h1 (by linarith)))

theorem list {ι : Type*} (L : List ι) (f : ι → ℂ → (Fin p → ℝ) → ℂ) (h : ∀ i ∈ L, PhDom (f i)) :
    PhDom fun d a => (L.map fun i => f i d a).sum := by
  induction L with
  | nil => simpa using zero
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- A coefficient that is continuous at `d = 4`. -/
theorem coeff (h : PhDom g) {c : ℂ → ℂ} (hc : ContinuousAt c 4) : PhDom fun d a => c d * g d a := by
  obtain ⟨s, hs, hd⟩ := eventually_real
    (hc.norm.eventually (gt_mem_nhds (lt_add_one ‖c 4‖)))
  obtain ⟨r, hr, Q, hQ, b⟩ := h
  refine ⟨min r s, lt_min hr hs, fun a => (‖c 4‖ + 1) * Q a, hQ.const_mul _, ?_⟩
  filter_upwards [b] with a b d h1 h2
  have h3 := min_le_left r s
  have h4 := min_le_right r s
  rw [norm_mul]
  exact mul_le_mul (hd d h1 (by linarith)).le (b d h1 (by linarith)) (norm_nonneg _) (by positivity)

/-- **Products of functions of separate photon parameters.** -/
theorem prod {g₁ : ℂ → (Fin m → ℝ) → ℂ} {g₂ : ℂ → (Fin n → ℝ) → ℂ} (h₁ : PhDom g₁) (h₂ : PhDom g₂) :
    PhDom (p := m + n) fun d a => g₁ d (a ∘ Fin.castAdd n) * g₂ d (a ∘ Fin.natAdd m) := by
  obtain ⟨r, hr, Q, hQ, b⟩ := h₁
  obtain ⟨s, hs, Q', hQ', b'⟩ := h₂
  have e1 (x : Fin m → ℝ) (y : Fin n → ℝ) : Fin.append x y ∘ Fin.castAdd n = x := by ext; simp
  have e2 (x : Fin m → ℝ) (y : Fin n → ℝ) : Fin.append x y ∘ Fin.natAdd m = y := by ext; simp
  refine ⟨min r s, lt_min hr hs, fun a => Q (a ∘ Fin.castAdd n) * Q' (a ∘ Fin.natAdd m), ?_, ?_⟩
  · rw [integrableOn_append]
    simp only [e1, e2]
    exact Integrable.mul_prod hQ hQ'
  · rw [ae_append]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae b,
      Measure.quasiMeasurePreserving_snd.ae b'] with x b b' d h1 h2
    have h3 := min_le_left r s
    have h4 := min_le_right r s
    have b := b d h1 (by linarith)
    rw [e1, e2, norm_mul]
    exact mul_le_mul b (b' d h1 (by linarith)) (norm_nonneg _) ((norm_nonneg _).trans b)

/-- **Renaming of the photons.** -/
theorem perm (h : PhDom g) (s : Equiv.Perm (Fin p)) : PhDom fun d a => g d (a ∘ s) := by
  obtain ⟨r, hr, Q, hQ, b⟩ := h
  refine ⟨r, hr, fun a => Q (a ∘ s), integrableOn_perm s hQ, ?_⟩
  exact (mp_perm s).quasiMeasurePreserving.ae b

end PhDom

/-! ### Densities with an explicit majorant -/

/-- A pointwise bound by the majorant of Theorem R is a domination on the orthant. -/
theorem sepDom_of_pMaj {f : ℂ → (Fin n → ℝ) → ℂ} {ρ δ : ℝ} (hδ : 0 < δ)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ ρ → ∀ α : Fin n → ℝ, (∀ i, 0 < α i) →
      ‖f d α‖ ≤ K * QED.ThreeLoopE.SetEPC.pMaj δ α) :
    SepDom volume (orth (Fin n)) (Metric.closedBall 4 ρ) f := by
  obtain ⟨K, -, h⟩ := h
  have e : orth (Fin n) = {α : Fin n → ℝ | ∀ i, 0 < α i} := Set.ext fun _ => mem_orth
  refine ⟨fun α => K * QED.ThreeLoopE.SetEPC.pMaj δ α, ?_, fun d hd α hα =>
    h d (mem_closedBall_iff_norm.1 hd) α (mem_orth.1 hα)⟩
  rw [e]
  exact (QED.ThreeLoopE.SetEPC.integrableOn_pMaj hδ).const_mul K

end QED.ChainProof.SetECrossMaj
