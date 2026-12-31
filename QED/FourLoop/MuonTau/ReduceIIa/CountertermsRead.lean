module

public import QED.FourLoop.MuonTau.ReduceIIa.PolarizationRead

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open QED.WickModel (Params)
open QED.Lepton (Flavors HeavyLepton leptonFlavors)
open QED.Graded
open QED.OrderNine (Ct flavors lower noHeavy)
open QED.GradedProof.GEx2 (contractionValue_params_congr vertexPart_params_congr)
open QED.GradedProof.RPi4
open QED.TotalProof.LeptonE (EntriesEq entriesEq_zero)

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- Identify a regulator copy of one physical species in the full flavour table. -/
def blockCopy : Option (Fin n) → Fin 3 → Flavour n
  | none, j => .inl j
  | some i, j => .inr (i,j)

theorem block_rep (i : Option (Fin n)) (j : Fin 3) :
    leptonRep (blockCopy i j) = blockCopy i 0 := by cases i <;> rfl

theorem block_mass (i : Option (Fin n)) (j : Fin 3) :
    (leptonFlavors P H).mass (blockCopy i j) =
      (flavors (blockParamsIIa P H i)).mass (.inl j) := by cases i <;> rfl

theorem block_coeff (i : Option (Fin n)) (j : Fin 3) :
    (leptonFlavors P H).coeff (blockCopy i j) =
      (flavors (blockParamsIIa P H i)).coeff (.inl j) := by cases i <;> rfl

/-- The graded shell conditions read only the common charge and photon cutoffs
of the two parameter records. -/
theorem orderOne_params {F : Type} [Fintype F] [DecidableEq F]
    {P Q : Params} (he : P.e = Q.e) (hγ : P.mγ = Q.mγ) (hΛ : P.Λ = Q.Λ)
    (Φ : Flavors F) (D : Counterterms F) (f : F) :
    (IsOnShellAt P Φ D f 1 ∧ IsChargeNormalizedAt P Φ D f 1) ↔
      (IsOnShellAt Q Φ D f 1 ∧ IsChargeNormalizedAt Q Φ D f 1) := by
  have hs (ε : ℝ) : selfEnergyPart {P with ε} Φ D f 1 = selfEnergyPart {Q with ε} Φ D f 1 := by
    unfold selfEnergyPart onePIPart selectedPart
    simp only [contractionValue_params_congr (P := {P with ε}) (Q := {Q with ε}) he rfl hγ hΛ]
  have hv (ε : ℝ) : vertexPart {P with ε} Φ D f 1 = vertexPart {Q with ε} Φ D f 1 :=
    vertexPart_params_congr (P := {P with ε}) (Q := {Q with ε}) he rfl hγ hΛ _ _ _ _
  simp only [IsOnShellAt, IsChargeNormalizedAt, hs, hv]

/-- The first-level charge, kinetic, and mass counterterms of each regulator
copy are the ones of its physical block, independently of the other species. -/
theorem block_levelZero (hp : Physical P H) (hd : Lower P H D)
    (i : Option (Fin n)) (E : Ct) (hE : lower (blockParamsIIa P H i) E) (j : Fin 3) :
    D.d₁ (blockCopy i j) 0 = E.d₁ (.inl j) 0 ∧
      D.d₂ (blockCopy i j) 0 = E.d₂ (.inl j) 0 ∧
      D.dm (blockCopy i j) 0 = E.dm (.inl j) 0 := by
  let Q := blockParamsIIa P H i
  let Φ := leptonFlavors P H
  let Ψ := {Φ with openLine := blockCopy i 0}
  have hm : Ψ.mass Ψ.openLine = (flavors Q).mass (flavors Q).openLine := block_mass i 0
  have hpos : 0 < Ψ.mass Ψ.openLine := hm ▸ (block_physical hp i).hm
  have hD := (hd.2 1 le_rfl (by decide)).1 (blockCopy i 0) (block_rep i 0)
  have hE' := (hE.2 1 le_rfl (by decide)).1 (.inl 0) rfl
  have hparams : P.e = Q.e ∧ P.mγ = Q.mγ ∧ P.Λ = Q.Λ := by cases i <;> exact ⟨rfl,rfl,rfl⟩
  have hE'' := (orderOne_params hparams.1 hparams.2.1 hparams.2.2 (flavors Q) E (.inl 0)).mpr hE'
  have h0 : EntriesEq Ψ (flavors Q) D E 0 :=
    entriesEq_zero P hm hp.he hpos hp.photon (hp.photon.trans hp.ordered) hD hE''
  have hb := hd.1 (blockCopy i j) 0 (by decide)
  rw [block_rep] at hb
  have he := hE.1 (.inl j) 0 (by decide)
  exact ⟨hb.1.trans (h0.1.trans he.1.symm), hb.2.1.trans (h0.2.1.trans he.2.1.symm),
    hb.2.2.trans (h0.2.2.trans he.2.2.symm)⟩

/-- The order-four photon subtraction is the zero-momentum class sum. -/
theorem photon_ct_pair {F : Type} [Fintype F] [DecidableEq F]
    (P : Params) (Φ : Flavors F) (D : Counterterms F) (rep : F → F) (m : ℝ)
    (hm : 0 < m) (hmass : ∀ g, m ≤ Φ.mass g) (he : P.e ≠ 0)
    (hγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (hB : LeptonFamilies.Blocks Φ rep)
    (hd : IsRenormalizedThrough P Φ D rep 2) :
    ((P.e ^ 4 * D.d₃ 1 : ℝ) : ℂ) = qPair Φ rep P.e P.mγ P.Λ 0 := by
  obtain ⟨pol, hpol⟩ := exists_pol P Φ D rep m hm hmass hγ hΛ hB.idem hB.charge hB.mass hd
  have hz := pol_zero P Φ D (by positivity) hpol (hd.2 2 (by decide) le_rfl).2
  have h := e4d₃_eq_qSum_zero P Φ D rep hm hmass hB.idem hB.charge hB.mass
    (hD_of_renormalized P Φ D hd) hγ hΛ
    (d₁_eq_d₂_of_renormalized P Φ D (by decide) he (fun f => hm.trans_le (hmass f)) hγ hΛ hB.idem hd) hpol
  rw [hz, sub_zero, qSum_eq_qPair Φ rep hm hmass hB.idem hB.charge hB.mass P D he hγ hΛ hd
    (neg_lt_zero.mpr (by positivity) : -(4 * m ^ 2) < 0)] at h
  exact h

/-- The order-four photon subtraction distributes over the complete physical blocks. -/
theorem photon_ct_blocks (hp : Physical P H) (hd : Lower P H D)
    (E : Option (Fin n) → Ct) (hE : ∀ i, lower (blockParamsIIa P H i) (E i)) :
    D.d₃ 1 = ∑ i, (E i).d₃ 1 := by
  have hm := le_leptonFlavors_mass P H hp.electron.first hp.electron.second hp.heavy
    (fun i => (hp.pairs i).first) (fun i => (hp.pairs i).second)
  have h := photon_ct_pair P (leptonFlavors P H) D leptonRep P.m hp.hm hm hp.he
    hp.photon (hp.photon.trans hp.ordered) hp.blocks hd
  rw [qPair_blocksIIa hp (neg_lt_zero.mpr (by have := hp.hm; positivity))] at h
  have hq (i : Option (Fin n)) : qPair (flavors (blockParamsIIa P H i)) leptonRep P.e P.mγ P.Λ 0 =
      ((P.e ^ 4 * (E i).d₃ 1 : ℝ) : ℂ) := by
    let Q := blockParamsIIa P H i
    have p := (block_physical hp i).toRegulated
    have hB : LeptonFamilies.Blocks (flavors Q) leptonRep :=
      ⟨leptonRep_idem, leptonFlavors_blockPV₁ Q noHeavy p.ha fun j => j.elim0,
        leptonFlavors_blockPV₂ Q noHeavy p.hb fun j => j.elim0⟩
    have hmass := le_leptonFlavors_mass Q noHeavy p.h₁ p.h₂ (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0)
    have h := (photon_ct_pair Q (flavors Q) (E i) leptonRep Q.m p.hm hmass p.he p.hγ p.hΛ hB
      (hE i)).symm
    cases i <;> exact h
  simp only [hq, ← Complex.ofReal_sum] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hp.he) (by
    rw [Finset.mul_sum]
    exact Complex.ofReal_inj.mp h)

end QED.FourLoop.MuonTau

end
end
