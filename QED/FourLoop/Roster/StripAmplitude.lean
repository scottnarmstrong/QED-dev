/-
Adapted from QED-dev by Scott Armstrong.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripFactor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factoring charge insertions out of each preserved flavouring
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
namespace QED.OrderNine.VertexReduction
noncomputable section

variable {nf na N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {F : Type} {C : Contraction nf na κ} {g : Grading κ}


variable (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (C : Contraction nf na κ)

def multiplier (e : ℝ) (D : Counterterms F) (g : Grading κ) (f : F) :=
  ∏ t, multiple e D f g t

def Constant (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) : Prop :=
  ∀ φ, Graded.Preserves Φ C φ → ∀ t, κ t = .gaugeCt →
    D.d₁ (source Φ φ t) (level g t) = D.d₁ Φ.openLine (level g t)

open scoped Classical in
theorem contraction (φ : Graded.Flavoring F κ) (g : Grading κ)
    (h : Constant Φ D C g) (hφ : Graded.Preserves Φ C φ)
    (pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (k' : Line (toGK C) → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    Graded.contractionAmplitude P Φ D C φ g pIn kIn ((corrGK C).pull k') αOut βIn μ =
      multiplier P.e D g Φ.openLine *
        Graded.contractionAmplitude P Φ D (toGK C) (flavors φ) (erase g)
          pIn kIn k' αOut βIn μ := by
  unfold Graded.contractionAmplitude
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr fvGK (Equiv.refl (Fin 4))) _ _ fun α => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr fvGK (Equiv.refl (Fin 4))) _ _ fun β => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr psGK (Equiv.refl (Fin 4))) _ _ fun lor => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.id_comp]
  have hα : (∀ i t, C.1.1 (.inl i) = .inr t → α t = αOut i) ↔
      (∀ i t, (toGK C).1.1 (.inl i) = .inr t → (α ∘ fvGK.symm) t = αOut i) := by
    simp only [toGK_fst_inl, extFGK_eq_inr_iff, Function.comp_apply]
    exact forall_congr' fun i => (fvGK.symm.forall_congr_right
      (q := fun t => C.1.1 (.inl i) = .inr t → α t = αOut i)).symm
  have hβ : (∀ t i, C.1.1 (.inr t) = .inl i → β t = βIn i) ↔
      (∀ t i, (toGK C).1.1 (.inr t) = .inl i → (β ∘ fvGK.symm) t = βIn i) := by
    simp only [toGK_fst_inr, extFGK_eq_inl_iff, Function.comp_apply]
    exact (fvGK.symm.forall_congr_right
      (q := fun t => ∀ i, C.1.1 (.inr t) = .inl i → β t = βIn i)).symm
  have hlor : (∀ j a, C.1.2 (.inl j) = .inr a → lor a = μ j) ↔
      (∀ j a, (toGK C).1.2 (.inl j) = .inr a → (lor ∘ psGK.symm) a = μ j) := by
    simp only [toGK_snd_inl, extPGK_eq_inr_iff, Function.comp_apply]
    exact forall_congr' fun j => (psGK.symm.forall_congr_right
      (q := fun a => C.1.2 (.inl j) = .inr a → lor a = μ j)).symm
  refine QED.ChainProof.SetCPauli.amp_toGK_aux
    (if_congr (and_congr hα (and_congr hβ hlor)) rfl rfl) ?_ ?_ ?_
  · rw [psiMomentum₂_toGK_eq,photonMomentum₂_toGK_eq]
    unfold multiplier
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    have he : multiple P.e D Φ.openLine g t = multiple P.e D (source Φ φ t) g t := by
      by_cases ht : κ t = .gaugeCt
      · simp only [multiple,delta,ht,h φ hφ _ ht]
      · simp [multiple,ht]
    rw [he]
    exact factor P Φ D φ g α β lor _ _ t
  · refine Fintype.prod_equiv (fermionLineGK C) _ _ fun f => ?_
    simp only [Function.comp_apply,flavors_apply,tail_fermionLineGK,fermionLineGK_val,
      Equiv.symm_apply_apply,corrGK_pull]
    rfl
  · refine Fintype.prod_equiv (photonLineGK C) _ _ fun g => ?_
    simp only [Function.comp_apply,head_photonLineGK,photonLineGK_val,Equiv.symm_apply_apply,
      corrGK_pull]
    rfl

theorem regulated [Fintype F] [DecidableEq F] (g : Grading κ)
    (h : Constant Φ D C g)
    (pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (k' : Line (toGK C) → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    Graded.regulatedAmplitude P Φ D C g pIn kIn ((corrGK C).pull k') αOut βIn μ =
      multiplier P.e D g Φ.openLine *
        Graded.regulatedAmplitude P Φ D (toGK C) (erase g) pIn kIn k' αOut βIn μ := by
  classical
  unfold Graded.regulatedAmplitude
  rw [Finset.sum_filter,Finset.sum_filter,Finset.mul_sum]
  refine Fintype.sum_equiv flavors _ _ fun φ => ?_
  by_cases hφ : Graded.Preserves Φ C φ
  · rw [ite_eq_left hφ,ite_eq_left ((preserves Φ C φ).mpr hφ),
      contraction P Φ D C φ g h hφ,weight Φ C hφ]
    ring
  · simp only [preserves,hφ,ite_false,mul_zero]

end
end QED.OrderNine.VertexReduction
end
