/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.Leptons

/-!
# Graphs with a single fermion loop split into one copy for each lepton

If all fermion vertices of a graph without external fermions lie on one closed loop, then a
flavouring that the graph preserves is constant. So the regulated amplitude in a theory with several
leptons is the sum over the leptons of the amplitudes in the theories of one lepton each
(`regulatedAmplitude_split`).
-/

@[expose] public section

open QED.WickModel QED.Graded

namespace QED.LeptonFamilies

noncomputable section

variable {na N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- All fermion vertices lie on one closed loop, and there is at least one. -/
def OnOneLoop (C : Contraction 0 na κ) : Prop :=
  (∃ a : Fin 0 ⊕ Wick.FermionVertex κ, a = a) ∧
    ∀ a b : Fin 0 ⊕ Wick.FermionVertex κ, ∃ i : Fin (N + 1), (C.1.1)^[i] a = b

instance (C : Contraction 0 na κ) : Decidable (OnOneLoop C) := by
  unfold OnOneLoop
  infer_instance

/-- The counterterms of the flavours `j g`. -/
def pulled {F G : Type} (D : Counterterms F) (j : G → F) : Counterterms G :=
  ⟨fun g => D.d₁ (j g), fun g => D.d₂ (j g), fun g => D.dm (j g), D.d₃⟩

variable {F G B : Type}

theorem fermionFlavor_inr {Φ : Lepton.Flavors F} (φ : Flavoring F κ)
    (a : Fin 0 ⊕ Wick.FermionVertex κ) :
    fermionFlavor Φ φ a = φ (a.elim (fun i => i.elim0) id) := by
  rcases a with i | t
  · exact i.elim0
  · rfl

theorem constant_of_preserves {C : Contraction 0 na κ} (hC : OnOneLoop C)
    {Φ : Lepton.Flavors F} {φ : Flavoring F κ} (h : Preserves Φ C φ)
    (s t : Wick.FermionVertex κ) : φ s = φ t := by
  obtain ⟨i, hi⟩ := hC.2 (.inr s) (.inr t)
  have hh (n : ℕ) : fermionFlavor Φ φ ((C.1.1)^[n] (.inr s)) = φ s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', h, ih]
  have := hh i
  rw [hi] at this
  exact this.symm

/-- A vertex factor does not read the fermion data at a photon counterterm. -/
theorem vertexFactor_congr (e : ℝ) {a₁ a₂ am b₁ b₂ bm d₃ m m' : ℝ}
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ) (t : Fin N)
    (h : κ t ≠ .photonCt → a₁ = b₁ ∧ a₂ = b₂ ∧ am = bm ∧ m = m') :
    Wick.vertexFactor e a₁ a₂ am d₃ m α β lor kψ kA t =
      Wick.vertexFactor e b₁ b₂ bm d₃ m' α β lor kψ kA t := by
  by_cases hk : κ t = .photonCt
  · unfold Wick.vertexFactor
    split <;> simp_all
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h hk
    rfl

variable {P : Params} {Φ : Lepton.Flavors F} {Ψ : B → Lepton.Flavors G} {D : Counterterms F}
variable {C : Contraction 0 na κ} {e : B × G ≃ F}

theorem contractionAmplitude_split (hm : ∀ b x, Φ.mass (e (b, x)) = (Ψ b).mass x)
    (b : B) (φ : Flavoring G κ) (g : Grading κ) (pIn : Fin 0 → Fin 4 → ℝ)
    (kIn : Fin na → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ) (αOut βIn : Fin 0 → Fin 4)
    (μ : Fin na → Fin 4) :
    contractionAmplitude P Φ D C (fun v => e (b, φ v)) g pIn kIn k αOut βIn μ =
      contractionAmplitude P (Ψ b) (pulled D fun x => e (b, x)) C φ g pIn kIn k αOut βIn μ := by
  unfold Graded.contractionAmplitude
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  congr 1
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    refine vertexFactor_congr _ _ _ _ _ _ _ fun ht => ?_
    simp only [ht, dite_false, pulled, hm, and_self]
  · refine Finset.prod_congr rfl fun f _ => ?_
    rw [hm]

theorem loopWeight_split (hc : ∀ b x, Φ.coeff (e (b, x)) = (Ψ b).coeff x)
    (b : B) (φ : Flavoring G κ) :
    loopWeight Φ C (fun v => e (b, φ v)) = loopWeight (Ψ b) C φ := by
  unfold Graded.loopWeight
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [fermionFlavor_inr, fermionFlavor_inr, hc]

theorem preserves_split (b : B) (φ : Flavoring G κ) :
    Preserves Φ C (fun v => e (b, φ v)) ↔ Preserves (Ψ b) C φ := by
  unfold Graded.Preserves
  refine forall_congr' fun a => ?_
  simp only [fermionFlavor_inr, e.apply_eq_iff_eq, Prod.mk.injEq, true_and]

variable [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] [Fintype B]

/-- **A graph with a single fermion loop is a sum over the leptons.** -/
theorem regulatedAmplitude_split (hC : OnOneLoop C)
    (hm : ∀ b x, Φ.mass (e (b, x)) = (Ψ b).mass x)
    (hc : ∀ b x, Φ.coeff (e (b, x)) = (Ψ b).coeff x) (g : Grading κ) (pIn : Fin 0 → Fin 4 → ℝ)
    (kIn : Fin na → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ) (αOut βIn : Fin 0 → Fin 4)
    (μ : Fin na → Fin 4) :
    regulatedAmplitude P Φ D C g pIn kIn k αOut βIn μ =
      ∑ b, regulatedAmplitude P (Ψ b) (pulled D fun x => e (b, x)) C g pIn kIn k αOut βIn μ := by
  classical
  obtain ⟨v₀⟩ : Nonempty (Wick.FermionVertex κ) := by
    obtain ⟨a, _⟩ := hC.1
    exact a.elim (fun i => i.elim0) fun t => ⟨t⟩
  unfold Graded.regulatedAmplitude
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => fun v => e (x.1, x.2 v)) ?_ ?_ ?_ ?_
  · rintro ⟨b, φ⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (preserves_split b φ).mpr hx
  · rintro ⟨b, φ⟩ _ ⟨b', φ'⟩ _ h
    have h' (v) : b = b' ∧ φ v = φ' v := by simpa using congrFun h v
    obtain rfl := (h' v₀).1
    obtain rfl : φ = φ' := funext fun v => (h' v).2
    rfl
  · intro φ hφ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    have hh : (fun v => e ((e.symm (φ v₀)).1, (e.symm (φ v)).2)) = φ := by
      funext v
      rw [constant_of_preserves hC hφ v₀ v, Prod.mk.eta, e.apply_symm_apply]
    refine ⟨⟨(e.symm (φ v₀)).1, fun v => (e.symm (φ v)).2⟩, ?_, hh⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← preserves_split (Φ := Φ) (Ψ := Ψ) (e := e), hh]
    exact hφ
  · rintro ⟨b, φ⟩ _
    rw [contractionAmplitude_split hm, loopWeight_split hc]

end

end QED.LeptonFamilies

end
