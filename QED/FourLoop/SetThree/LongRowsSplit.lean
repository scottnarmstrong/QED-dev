/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardContour
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The integral over separate blocks

If the factors of a product of Dirac matrices depend on separate groups of photon momenta, then the
integral over all momenta is the product of the integrals, in the same order.

* `matInt_equiv`: the integral does not depend on the numbering of the photons; no integrability is
  assumed;
* `matInt_sumType`, `matInt_split`: two factors, with the momenta numbered by a disjoint union or by
  `Fin (m + n)`;
* `matInt_blocks`: any finite number of factors, with the momenta numbered by pairs of a factor and
  a photon of this factor. `matInt_equiv` gives every other numbering.
-/

@[expose] public section

open MeasureTheory

namespace QED.FourLoop.SetThree.Ward

/-- **The numbering of the photons does not matter.** -/
theorem matInt_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (F : (ι → Pt) → Matrix (Fin 4) (Fin 4) ℂ) :
    (MatIntegrable volume (fun y : κ → Pt => F fun i => y (e i)) ↔ MatIntegrable volume F) ∧
      matInt volume (fun y : κ → Pt => F fun i => y (e i)) = matInt volume F := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : κ => Pt) e).symm
  exact ⟨forall₂_congr fun a b =>
      h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := fun x => F x a b),
    Matrix.ext fun a b =>
      h.integral_comp (MeasurableEquiv.measurableEmbedding _) fun x => F x a b⟩

/-- **Two blocks**, with the momenta numbered by a disjoint union. -/
theorem matInt_sumType {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : (ι → Pt) → Matrix (Fin 4) (Fin 4) ℂ} {G : (κ → Pt) → Matrix (Fin 4) (Fin 4) ℂ}
    (hF : MatIntegrable volume F) (hG : MatIntegrable volume G) :
    MatIntegrable volume (fun y : ι ⊕ κ → Pt =>
        F (fun i => y (.inl i)) * G fun j => y (.inr j)) ∧
      matInt volume (fun y : ι ⊕ κ → Pt => F (fun i => y (.inl i)) * G fun j => y (.inr j)) =
        matInt volume F * matInt volume G := by
  have h := volume_measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ => Pt)
  have hi (a b s : Fin 4) : Integrable fun y : ι ⊕ κ → Pt =>
      F (fun i => y (.inl i)) a s * G (fun j => y (.inr j)) s b :=
    (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
      ((hF a s).mul_prod (hG s b))
  refine ⟨fun a b => ?_, Matrix.ext fun a b => ?_⟩
  · simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun s _ => hi a b s
  · simp only [matInt, Matrix.of_apply, Matrix.mul_apply]
    rw [integral_finsetSum _ fun s _ => hi a b s]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact (h.integral_comp (MeasurableEquiv.measurableEmbedding _)
      fun z : (ι → Pt) × (κ → Pt) => F z.1 a s * G z.2 s b).trans
        (integral_prod_mul (L := ℂ) (μ := volume) (ν := volume) (fun x => F x a s) fun x => G x s b)

/-- **Two blocks**, with the momenta of the second after those of the first. -/
theorem matInt_split {m n : ℕ} {F : (Fin m → Pt) → Matrix (Fin 4) (Fin 4) ℂ}
    {G : (Fin n → Pt) → Matrix (Fin 4) (Fin 4) ℂ} (hF : MatIntegrable volume F)
    (hG : MatIntegrable volume G) :
    MatIntegrable volume (fun y : Fin (m + n) → Pt =>
        F (fun i => y (Fin.castAdd n i)) * G fun j => y (Fin.natAdd m j)) ∧
      matInt volume (fun y : Fin (m + n) → Pt =>
          F (fun i => y (Fin.castAdd n i)) * G fun j => y (Fin.natAdd m j)) =
        matInt volume F * matInt volume G := by
  have h := matInt_equiv finSumFinEquiv fun y : Fin m ⊕ Fin n → Pt =>
    F (fun i => y (.inl i)) * G fun j => y (.inr j)
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at h
  exact ⟨h.1.2 (matInt_sumType hF hG).1, h.2.trans (matInt_sumType hF hG).2⟩

/-- The photons of `r + 1` blocks are those of the first block and those of the others. -/
def blocksCons {r : ℕ} (κ : Fin (r + 1) → Type*) :
    κ 0 ⊕ (Σ i : Fin r, κ i.succ) ≃ Σ i, κ i where
  toFun := Sum.elim (fun a => ⟨0, a⟩) fun s => ⟨s.1.succ, s.2⟩
  invFun s := Fin.cases (motive := fun i => κ i → κ 0 ⊕ (Σ i : Fin r, κ i.succ)) .inl
    (fun i a => .inr ⟨i, a⟩) s.1 s.2
  left_inv := by rintro (a | ⟨i, a⟩) <;> rfl
  right_inv := by
    rintro ⟨i, a⟩
    induction i using Fin.cases <;> rfl

/-- **Any number of blocks.** The momenta are numbered by pairs of a block and a photon of this
block; the factors stand in the order of the blocks. -/
theorem matInt_blocks : ∀ {r : ℕ} {κ : Fin r → Type*} [∀ i, Fintype (κ i)]
    {F : ∀ i, (κ i → Pt) → Matrix (Fin 4) (Fin 4) ℂ}, (∀ i, MatIntegrable volume (F i)) →
      MatIntegrable volume (fun y : (Σ i, κ i) → Pt =>
          (List.ofFn fun i => F i fun a => y ⟨i, a⟩).prod) ∧
        matInt volume (fun y : (Σ i, κ i) → Pt => (List.ofFn fun i => F i fun a => y ⟨i, a⟩).prod) =
          (List.ofFn fun i => matInt volume (F i)).prod
  | 0, κ, _, F, _ => by
    simp only [List.ofFn_zero, List.prod_nil]
    refine ⟨fun a b => ?_, Matrix.ext fun a b => ?_⟩
    · rw [volume_pi, Measure.pi_of_empty]
      exact integrable_dirac (by simp)
    · change ∫ _, (1 : Matrix (Fin 4) (Fin 4) ℂ) a b = _
      rw [volume_pi, Measure.pi_of_empty, integral_dirac]
  | r + 1, κ, _, F, hF => by
    have ih := matInt_blocks fun i : Fin r => hF i.succ
    have h2 := matInt_sumType (hF 0) ih.1
    have h := matInt_equiv (blocksCons κ) fun y : κ 0 ⊕ (Σ i : Fin r, κ i.succ) → Pt =>
      F 0 (fun a => y (.inl a)) *
        (List.ofFn fun i : Fin r => F i.succ fun a => y (.inr ⟨i, a⟩)).prod
    simp only [List.ofFn_succ, List.prod_cons]
    exact ⟨h.1.2 h2.1, h.2.trans (h2.2.trans (congrArg _ ih.2))⟩

end QED.FourLoop.SetThree.Ward

end
