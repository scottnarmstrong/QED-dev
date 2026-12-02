/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDNestRoute
public import QED.GradedProof.X0ClosedFlavor
public import QED.GradedProof.X0ClosedEnum
import QED.ChainProof.SetANestVA
import QED.ChainProof.SetALinkIntVTerm

/-! # Wick factorization of the six set (d) representatives -/

public section

namespace QED.ChainProof.SetDNest

open Complex QED.WickModel QED.ChainProof.SetDLink QED.ChainProof.SetANest
open QED.GradedProof.X0
open QED.OneLoop (electronPropagator photonPropagator)
open QED.TwoLoop.Enumeration (gauges)

private theorem sdWick_data (i : Fin 6) :
    (sdFermion i 0).tail = fvSD 1 ∧ (sdFermion i 1).tail = fvSD 2 ∧
    (sdFermion i 2).tail = fvSD 4 ∧ (sdFermion i 3).tail = fvSD 5 ∧
    (sdFermion i 4).tail = fvSD 6 ∧ (sdFermion i 5).tail = fvSD 3 ∧
    ∀ j, (sdPhoton i j).1 = psSD (j.castLE (by decide)) ∧
      (sdPhoton i j).head = psSD (partnersSD i j) := by
  revert i
  decide +kernel

private theorem sdWick_cond (i : Fin 6) (α β : Wick.FermionVertex (gauges 7) → Fin 4)
    (lor : Wick.PhotonSlot (gauges 7) → Fin 4) (αOut βIn μ : Fin 1 → Fin 4) :
    ((∀ j t, (repSD i).1.1 (.inl j) = .inr t → α t = αOut j) ∧
        (∀ t j, (repSD i).1.1 (.inr t) = .inl j → β t = βIn j) ∧
        (∀ j a, (repSD i).1.2 (.inl j) = .inr a → lor a = μ j)) ↔
      (lor (psSD 3) = μ 0 ∧ (α (fvSD 0) = αOut 0 ∧ β (fvSD 2) = βIn 0)) := by
  have ha : ∀ i t, (repSD i).1.1 (.inl 0) = .inr t ↔ t = fvSD 0 := by decide +kernel
  have hb : ∀ i t, (repSD i).1.1 (.inr t) = .inl 0 ↔ t = fvSD 2 := by decide +kernel
  have hl : ∀ i a, (repSD i).1.2 (.inl 0) = .inr a ↔ a = psSD 3 := by decide +kernel
  simp only [Fin.forall_fin_one, ha, hb, hl, forall_eq]
  tauto

private noncomputable def sdWick_split : Wick.FermionVertex (gauges 7) ≃ Fin 3 ⊕ Fin 4 :=
  Equiv.ofBijective (fun t =>
    (![.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3] : Fin 7 → _) t.1)
    (by decide +kernel)

/-- The photon propagators and the open fermion chain. -/
@[expose] noncomputable def sdOpen (P : Params) (m : ℝ) (i : Fin 6)
    (k : Line (repSD i) → Fin 4 → ℝ) (l : Fin 7 → Fin 4) (a b : Fin 4) : ℂ :=
  (∏ j : Fin 3, photonPropagator P.mγ P.Λ P.ε (k (.inr (sdPhoton i j)))
      (l (j.castLE (by decide))) (l (partnersSD i j))) *
    (Dirac.gamma (l 0) * electronPropagator m P.ε (k (.inl (sdFermion i 0))) *
      Dirac.gamma (l 1) * electronPropagator m P.ε (k (.inl (sdFermion i 1))) *
      Dirac.gamma (l 2)) a b

/-- The trace of the closed fermion chain, starting at the external photon. -/
@[expose] noncomputable def sdTrace (M ε : ℝ) (i : Fin 6)
    (k : Line (repSD i) → Fin 4 → ℝ) (l : Fin 7 → Fin 4) : ℂ :=
  (Dirac.gamma (l 3) * electronPropagator M ε (k (.inl (sdFermion i 2))) *
    Dirac.gamma (l 4) * electronPropagator M ε (k (.inl (sdFermion i 3))) *
    Dirac.gamma (l 5) * electronPropagator M ε (k (.inl (sdFermion i 4))) *
    Dirac.gamma (l 6) * electronPropagator M ε (k (.inl (sdFermion i 5)))).trace

private theorem sdWick_flav (i : Fin 6) (j : Fin 6) {F : Type} (Φ : Lepton.Flavors F) (f : F) :
    closedFlavoring Φ (zOf (repSD i)) f (sdFermion i j).1 =
      if j.val < 2 then Φ.openLine else f := by
  have hz : ∀ (i j : Fin 6), zOf (repSD i) (sdFermion i j).1 ↔ ¬ j.val < 2 := by decide +kernel
  simp only [closedFlavoring, hz, ite_not]

private theorem sdWick_sum_lor (g : (Wick.PhotonSlot (gauges 7) → Fin 4) → ℂ) :
    ∑ lor, g lor = ∑ a1, ∑ a4, ∑ a3, ∑ a0, ∑ a2, ∑ a6, ∑ a5,
      g (fun s => ![a0, a1, a2, a3, a4, a5, a6] s.1) := by
  let e : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃
      (Wick.PhotonSlot (gauges 7) → Fin 4) :=
    { toFun := fun q s => ![q.2.2.2.1, q.1, q.2.2.2.2.1, q.2.2.1, q.2.1, q.2.2.2.2.2.2,
        q.2.2.2.2.2.1] s.1
      invFun := fun lor => (lor (psSD 1), lor (psSD 4), lor (psSD 3), lor (psSD 0),
        lor (psSD 2), lor (psSD 6), lor (psSD 5))
      left_inv := fun _ => rfl
      right_inv := fun lor => by
        funext s
        obtain ⟨j, b⟩ := s
        fin_cases j <;>
        · have hb : b = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp b.2)
          subst hb
          rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem sdWick_vertex (e δ₁ δ₂ δm δ₃ m : ℝ)
    (α β : Wick.FermionVertex (gauges 7) → Fin 4)
    (lor : Wick.PhotonSlot (gauges 7) → Fin 4)
    (kψ : Wick.FermionVertex (gauges 7) → Fin 4 → ℝ)
    (kA : Wick.PhotonSlot (gauges 7) → Fin 4 → ℝ) (t : Fin 7) :
    Wick.vertexFactor e δ₁ δ₂ δm δ₃ m α β lor kψ kA t =
      I * e * Dirac.gamma (lor (psSD t)) (α (fvSD t)) (β (fvSD t)) :=
  QED.TwoLoop.Relabel.vertexFactor_eq_of_gauge e δ₁ δ₂ δm δ₃ m α β lor kψ kA rfl

private theorem sdWick_fixLor (K : ℂ) (A : (Fin 7 → Fin 4) → ℂ) (μ : Fin 4) :
    K * (∑ l1, ∑ l4, ∑ l0, ∑ l2, ∑ l6, ∑ l5, A ![l0, l1, l2, μ, l4, l5, l6]) =
      ∑ lor : Wick.PhotonSlot (gauges 7) → Fin 4,
        (if lor (psSD 3) = μ then 1 else 0) * (K * A (fun s => lor (psSD s))) := by
  rw [sdWick_sum_lor]
  change K * _ = ∑ a1, ∑ a4, ∑ a3, ∑ a0, ∑ a2, ∑ a6, ∑ a5,
    (if a3 = μ then 1 else 0) * (K * A ![a0, a1, a2, a3, a4, a5, a6])
  simp only [Finset.mul_sum]
  symm
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a4 _ => ?_
  rw [Finset.sum_eq_single (μ)
    (fun b _ hb => by simp only [hb, ite_false, zero_mul, Finset.sum_const_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true, one_mul]

/-- Wick factorization at fixed loop flavour, with six free Lorentz indices. -/
theorem sd_amplitude (P : Params) {F : Type} (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (i : Fin 6) (f : F) (pIn kIn : Fin 1 → Fin 4 → ℝ)
    (k : Line (repSD i) → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    Graded.contractionAmplitude P Φ D (repSD i) (closedFlavoring Φ (zOf (repSD i)) f) 0
        pIn kIn k αOut βIn μ =
      (I * P.e) ^ 7 * (1 / I) ^ 9 *
        ∑ l1, ∑ l4, ∑ l0, ∑ l2, ∑ l6, ∑ l5,
          sdOpen P (Φ.mass Φ.openLine) i k ![l0, l1, l2, μ 0, l4, l5, l6] (αOut 0) (βIn 0) *
          sdTrace (Φ.mass f) P.ε i k ![l0, l1, l2, μ 0, l4, l5, l6] := by
  obtain ⟨t0, t1, t2, t3, t4, t5, ht⟩ := sdWick_data i
  let K : ℂ := (I * P.e) ^ 7 * (1 / I) ^ 9
  let A (l : Fin 7 → Fin 4) :=
    sdOpen P (Φ.mass Φ.openLine) i k l (αOut 0) (βIn 0) * sdTrace (Φ.mass f) P.ε i k l
  change _ = K * ∑ l1, ∑ l4, ∑ l0, ∑ l2, ∑ l6, ∑ l5, A ![l0, l1, l2, μ 0, l4, l5, l6]
  rw [sdWick_fixLor]
  unfold Graded.contractionAmplitude
  rw [show (∑ α : Wick.FermionVertex (gauges 7) → Fin 4,
      ∑ β : Wick.FermionVertex (gauges 7) → Fin 4,
      ∑ lor : Wick.PhotonSlot (gauges 7) → Fin 4, _) = ∑ lor, ∑ α, ∑ β, _ from
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm]
  refine Finset.sum_congr rfl fun lor _ => ?_
  simp only [sdWick_cond, ite_and_eq_mul_ite]
  by_cases hL : lor (psSD 3) = μ 0
  · simp only [hL, ite_true, one_mul, A, sdOpen, sdTrace]
    let G (j : Fin 7) := Dirac.gamma (lor (psSD j))
    let S (j : Fin 6) := electronPropagator (Φ.mass Φ.openLine) P.ε (k (.inl (sdFermion i j)))
    let T (j : Fin 6) := electronPropagator (Φ.mass f) P.ε (k (.inl (sdFermion i j)))
    let C := K * ∏ j : Fin 3, photonPropagator P.mγ P.Λ P.ε (k (.inr (sdPhoton i j)))
      (lor (psSD (j.castLE (by decide)))) (lor (psSD (partnersSD i j)))
    have h := sum_spinor_chain3_loop4 sdWick_split (x₁ := fvSD 0) (x₂ := fvSD 1) (x₃ := fvSD 2)
      (y₁ := fvSD 3) (y₂ := fvSD 4) (y₃ := fvSD 5) (y₄ := fvSD 6) rfl rfl rfl rfl rfl rfl rfl
      C (G 0) (G 1) (G 2) (S 0) (S 1) (G 3) (G 4) (G 5) (G 6)
      (T 2) (T 3) (T 4) (T 5) (αOut 0) (βIn 0)
    refine Eq.trans ?_ (h.trans ?_)
    · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [← (Equiv.ofBijective _ (sdFermion_bijective i)).prod_comp,
        ← (Equiv.ofBijective _ (sdPhoton_bijective i)).prod_comp]
      simp only [Equiv.ofBijective_apply, sdWick_flav, Fin.prod_univ_seven, Fin.prod_univ_six,
        Fin.prod_univ_three, t0, t1, t2, t3, t4, t5, (ht _).1, (ht _).2, G, S, T, C, K]
      simp only [sdWick_vertex]
      by_cases ha : α (fvSD 0) = αOut 0 <;> by_cases hb : β (fvSD 2) = βIn 0 <;>
        simp only [ha, hb, and_true, and_false, ite_true, ite_false, one_mul, zero_mul];
        simp [sdFermion, fvSD, psSD]; ring
    · simp only [G, S, T, C, hL]
      ring
  · simp only [hL, ite_false, zero_mul, Finset.sum_const_zero]

/-- The box factorization summed with the closed-loop flavour weights of the model. -/
theorem sd_regulatedAmplitude (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (i : Fin 6) (pIn kIn : Fin 1 → Fin 4 → ℝ)
    (k : Line (repSD i) → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    Graded.regulatedAmplitude P Φ D (repSD i) 0 pIn kIn k αOut βIn μ =
      ∑ f, (Φ.coeff f : ℂ) * ((I * P.e) ^ 7 * (1 / I) ^ 9 *
        ∑ l1, ∑ l4, ∑ l0, ∑ l2, ∑ l6, ∑ l5,
          sdOpen P (Φ.mass Φ.openLine) i k ![l0, l1, l2, μ 0, l4, l5, l6] (αOut 0) (βIn 0) *
          sdTrace (Φ.mass f) P.ε i k ![l0, l1, l2, μ 0, l4, l5, l6]) := by
  have hs : ∀ i, ShapeOK (repSD i) (zOf (repSD i)) := by decide +kernel
  obtain ⟨s1, s2, s3⟩ := hs i
  have hC : ClosedShape (repSD i) (zOf (repSD i)) :=
    ⟨s1, fun t ht => s2 t ht not_false, s3⟩
  rw [regulatedAmplitude_eq_closed Φ P D hC]
  simp only [sd_amplitude]

end QED.ChainProof.SetDNest

end
