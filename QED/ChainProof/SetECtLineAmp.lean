/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TwoLoop.CountertermInsertionBasic

/-!
# The amplitude of an open electron line as an ordered matrix product

For a contraction without `photonCt` vertices whose electron line runs through the vertices
`0, 1, …, n` in this order, the two spinor sums of the amplitude (T₇) are the product
`G_n E_{n-1} G_{n-1} ⋯ E_0 G_0` (`lineProd`) of the vertex matrices `vMat` and the electron
propagators (`contractionAmplitude₂_openLine`). The Lorentz sum and the photon propagators remain.
-/

@[expose] public section

open Complex Matrix
open QED.WickModel

namespace QED.ChainProof.SetECtLine

open QED.TwoLoop.Insertion (zeroFlavoring)

/-- `G_n E_{n-1} G_{n-1} ⋯ E_0 G_0`. -/
def lineProd : (n : ℕ) → (Fin (n + 1) → Matrix (Fin 4) (Fin 4) ℂ) →
    (Fin n → Matrix (Fin 4) (Fin 4) ℂ) → Matrix (Fin 4) (Fin 4) ℂ
  | 0, G, _ => G 0
  | n + 1, G, E => lineProd n (fun i => G i.succ) (fun i => E i.succ) * E 0 * G 0

/-- **The spinor sum of an open line** with fixed outgoing index `a` and incoming index `b`. -/
theorem sum_lineProd (n : ℕ) (G : Fin (n + 1) → Matrix (Fin 4) (Fin 4) ℂ)
    (E : Fin n → Matrix (Fin 4) (Fin 4) ℂ) (a b : Fin 4) :
    ∑ α : Fin (n + 1) → Fin 4, ∑ β : Fin (n + 1) → Fin 4,
      (if α (Fin.last n) = a then (1 : ℂ) else 0) * (if β 0 = b then (1 : ℂ) else 0) *
        ((∏ t, G t (α t) (β t)) * ∏ i : Fin n, E i (β i.succ) (α i.castSucc)) =
      lineProd n G E a b := by
  induction n generalizing b with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
    simp only [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
    simp [lineProd]
  | succ n ih =>
    have key : ∀ (α₀ β₀ : Fin 4) (α β : Fin (n + 1) → Fin 4),
        (if (Fin.cons α₀ α : Fin (n + 2) → Fin 4) (Fin.last (n + 1)) = a then (1 : ℂ) else 0) *
          (if (Fin.cons β₀ β : Fin (n + 2) → Fin 4) 0 = b then (1 : ℂ) else 0) *
          ((∏ t, G t ((Fin.cons α₀ α : Fin (n + 2) → Fin 4) t)
              ((Fin.cons β₀ β : Fin (n + 2) → Fin 4) t)) *
            ∏ i : Fin (n + 1), E i ((Fin.cons β₀ β : Fin (n + 2) → Fin 4) i.succ)
              ((Fin.cons α₀ α : Fin (n + 2) → Fin 4) i.castSucc)) =
        (if β₀ = b then (1 : ℂ) else 0) * (∑ c, ((if α (Fin.last n) = a then (1 : ℂ) else 0) *
          (if β 0 = c then (1 : ℂ) else 0) * ((∏ t, G t.succ (α t) (β t)) *
            ∏ i : Fin n, E i.succ (β i.succ) (α i.castSucc))) * E 0 c α₀) * G 0 α₀ β₀ := by
      intro α₀ β₀ α β
      have p1 : (∏ t, G t ((Fin.cons α₀ α : Fin (n + 2) → Fin 4) t)
          ((Fin.cons β₀ β : Fin (n + 2) → Fin 4) t)) = G 0 α₀ β₀ * ∏ t, G t.succ (α t) (β t) :=
        Fin.prod_univ_succ _
      have p2 : (∏ i : Fin (n + 1), E i ((Fin.cons β₀ β : Fin (n + 2) → Fin 4) i.succ)
          ((Fin.cons α₀ α : Fin (n + 2) → Fin 4) i.castSucc)) =
          E 0 (β 0) α₀ * ∏ i : Fin n, E i.succ (β i.succ) (α i.castSucc) :=
        Fin.prod_univ_succ _
      have p3 : (Fin.cons α₀ α : Fin (n + 2) → Fin 4) (Fin.last (n + 1)) = α (Fin.last n) := rfl
      rw [p1, p2, p3, Fin.cons_zero]
      simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      split_ifs <;> ring
    rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => Fin 4)).sum_comp]
    simp only [← (Fin.consEquiv (fun _ : Fin (n + 2) => Fin 4)).sum_comp, Fintype.sum_prod_type,
      Fin.consEquiv_apply, key]
    simp only [lineProd, Matrix.mul_apply, ← ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α₀ _ => ?_
    calc _ = ∑ α : Fin (n + 1) → Fin 4, ∑ β : Fin (n + 1) → Fin 4, (∑ c,
          ((if α (Fin.last n) = a then (1 : ℂ) else 0) * (if β 0 = c then (1 : ℂ) else 0) *
            ((∏ t, G t.succ (α t) (β t)) * ∏ i : Fin n, E i.succ (β i.succ) (α i.castSucc))) *
              E 0 c α₀) * G 0 α₀ b := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = _ := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]

/-! ### The amplitude -/

variable {n : ℕ} {κ : Fin (n + 1) → Wick.VertexKind}

/-- The vertex factor (V₁₉) of vertex `t` as a matrix in the spinor indices of its `Ψ̄`, `Ψ`. -/
noncomputable def vMat (Q : Params) (κ : Fin (n + 1) → Wick.VertexKind)
    (lor : Wick.PhotonSlot κ → Fin 4) (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (t : Fin (n + 1)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun a b => Wick.vertexFactor Q.e Q.δ₁ Q.δ₂ Q.δm Q.δ₃ Q.m (fun _ => a) (fun _ => b) lor
    kψ 0 t

theorem vertexFactor_eq_vMat (Q : Params) (α β : Wick.FermionVertex κ → Fin 4)
    (lor : Wick.PhotonSlot κ → Fin 4) (kψ : Wick.FermionVertex κ → Fin 4 → ℝ)
    (kA : Wick.PhotonSlot κ → Fin 4 → ℝ) (t : Fin (n + 1)) (h : κ t ≠ .photonCt) :
    Wick.vertexFactor Q.e Q.δ₁ Q.δ₂ Q.δm Q.δ₃ Q.m α β lor kψ kA t =
      vMat Q κ lor kψ t (α ⟨t, h⟩) (β ⟨t, h⟩) := by
  simp only [vMat, Matrix.of_apply]
  unfold Wick.vertexFactor
  split
  · rfl
  · rfl
  · rfl
  · rename_i h'
    exact absurd h' h

/-- **The amplitude of an open electron line** through the vertices `0, …, n`: the fermion line
`line i` runs from `i` to `i + 1`. -/
theorem contractionAmplitude₂_openLine (Q : Params) (C : Contraction 1 1 κ)
    (hκ : ∀ t, κ t ≠ .photonCt) (line : Fin n → FermionLine C) (hb : Function.Bijective line)
    (hhead : ∀ i, (line i).1.1 = i.succ) (htail : ∀ i, (line i).tail.1 = i.castSucc)
    (hout : ∀ t : Wick.FermionVertex κ, C.1.1 (.inl 0) = .inr t ↔ t.1 = Fin.last n)
    (hin : ∀ t : Wick.FermionVertex κ, C.1.1 (.inr t) = .inl 0 ↔ t.1 = 0)
    (pIn kIn : Fin 1 → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    contractionAmplitude₂ Q C (zeroFlavoring κ) pIn kIn k αOut βIn μ =
      ∑ lor : Wick.PhotonSlot κ → Fin 4,
        (if ∀ a, C.1.2 (.inl 0) = .inr a → lor a = μ 0 then (1 : ℂ) else 0) *
          (∏ g : PhotonLine C, (1 / I) *
            QED.OneLoop.photonPropagator Q.mγ Q.Λ Q.ε (k (.inr g)) (lor g.1) (lor g.head)) *
          lineProd n (vMat Q κ lor (psiMomentum₂ C pIn k))
            (fun i => (1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε (k (.inl (line i))))
            (αOut 0) (βIn 0) := by
  classical
  let e : Wick.FermionVertex κ ≃ Fin (n + 1) := Equiv.subtypeUnivEquiv hκ
  let E := Equiv.arrowCongr e (Equiv.refl (Fin 4))
  have ho : ∀ α : Wick.FermionVertex κ → Fin 4,
      (∀ (i : Fin 1) t, C.1.1 (.inl i) = .inr t → α t = αOut i) ↔ E α (Fin.last n) = αOut 0 := by
    intro α
    constructor
    · intro h
      exact h 0 ⟨Fin.last n, hκ _⟩ ((hout _).2 rfl)
    · intro h i t ht
      obtain rfl := Subsingleton.elim i 0
      have ht' := (hout t).1 ht
      obtain rfl : t = ⟨Fin.last n, hκ _⟩ := Subtype.ext ht'
      exact h
  have hi : ∀ β : Wick.FermionVertex κ → Fin 4,
      (∀ t (i : Fin 1), C.1.1 (.inr t) = .inl i → β t = βIn i) ↔ E β 0 = βIn 0 := by
    intro β
    constructor
    · intro h
      exact h ⟨0, hκ _⟩ 0 ((hin _).2 rfl)
    · intro h t i ht
      obtain rfl := Subsingleton.elim i 0
      obtain rfl : t = ⟨0, hκ _⟩ := Subtype.ext ((hin t).1 ht)
      exact h
  have hx : ∀ lor : Wick.PhotonSlot κ → Fin 4,
      (∀ (j : Fin 1) a, C.1.2 (.inl j) = .inr a → lor a = μ j) ↔
        ∀ a, C.1.2 (.inl 0) = .inr a → lor a = μ 0 := fun lor =>
    ⟨fun h => h 0, fun h j => by obtain rfl := Subsingleton.elim j 0; exact h⟩
  unfold contractionAmplitude₂
  rw [(Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm]
  refine Finset.sum_congr rfl fun lor _ => ?_
  rw [← sum_lineProd, Finset.mul_sum, ← E.sum_comp]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum, ← E.sum_comp]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hv : ∏ t, Wick.vertexFactor Q.e Q.δ₁ Q.δ₂ Q.δm Q.δ₃ Q.m α β lor (psiMomentum₂ C pIn k)
      (photonMomentum₂ C kIn k) t =
      ∏ t, vMat Q κ lor (psiMomentum₂ C pIn k) t (E α t) (E β t) :=
    Finset.prod_congr rfl fun t _ => vertexFactor_eq_vMat Q α β lor _ _ t (hκ t)
  have hl : ∏ f : FermionLine C, (1 / I) * QED.OneLoop.electronPropagator
      (Q.mass ((zeroFlavoring κ).1 f.1)) Q.ε (k (.inl f)) (β f.1) (α f.tail) =
      ∏ i, ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε (k (.inl (line i))))
        (E β i.succ) (E α i.castSucc) := by
    rw [← (Equiv.ofBijective _ hb).prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (line i).1 = ⟨i.succ, hκ _⟩ := Subtype.ext (hhead i)
    have h2 : (line i).tail = ⟨i.castSucc, hκ _⟩ := Subtype.ext (htail i)
    simp only [Equiv.ofBijective_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h2]
    congr 2
    rw [h1]
    rfl
  rw [hv, hl]
  simp only [ho, hi, hx]
  by_cases h1 : E α (Fin.last n) = αOut 0 <;> by_cases h2 : E β 0 = βIn 0 <;>
    by_cases h3 : ∀ a, C.1.2 (.inl 0) = .inr a → lor a = μ 0 <;> simp [h1, h2, h3]
  ring_nf

end QED.ChainProof.SetECtLine

end
