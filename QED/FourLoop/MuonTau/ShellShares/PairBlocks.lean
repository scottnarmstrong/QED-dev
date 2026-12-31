module

public import QED.FourLoop.MuonTau.ShellShares.ChainInsertion
public import QED.FourLoop.MuonTau.Polarization
public import QED.GradedProof.RPi4DecLin

/-! Additivity of the projected two-loop polarization over complete regulator blocks. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical

namespace QED.FourLoop.MuonTau

open Graded (leptonRep)
open GradedProof.RPi4
open Lepton (HeavyLepton leptonFlavors)
open LeptonFamilies (own sorted mass_sorted coeff_sorted rep_sorted)
open WickModel (Params)

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

private def blockCoeff (P : Params) (H : Fin n → HeavyLepton) (b : Option (Fin n)) (f : Flavour n) : ℝ :=
  if species f = b then (leptonFlavors P H).coeff f else 0

private theorem species_rep (f : Flavour n) : species (leptonRep f) = species f := by
  rcases f with i | ⟨j,i⟩ <;> rfl

private theorem species_sorted (b : Option (Fin n)) (f : OrderNine.Fields) : species (sorted (b, f)) = b := by
  rcases b with _ | i <;> rcases f with j | j
  · rfl
  · exact j.1.elim0
  · rfl
  · exact j.1.elim0

private theorem blockCoeff_pv (hp : Physical P H) (b : Option (Fin n)) :
    DecPV (leptonFlavors P H) leptonRep (blockCoeff P H b) := by
  have hf := hp.toFermions.config
  constructor
  · intro g hg
    by_cases h : species g = b
    · calc
        _ = ∑ f ∈ Finset.univ.filter (fun f => leptonRep f = g), (leptonFlavors P H).coeff f := by
          apply Finset.sum_congr rfl
          intro f hf
          have he := (species_rep f).symm.trans (congrArg species (Finset.mem_filter.mp hf).2)
          simp [blockCoeff, he, h]
        _ = 0 := hf.pv₁ g hg
    · apply Finset.sum_eq_zero
      intro f hf
      have he := (species_rep f).symm.trans (congrArg species (Finset.mem_filter.mp hf).2)
      simp [blockCoeff, he, h]
  · intro g hg
    by_cases h : species g = b
    · calc
        _ = ∑ f ∈ Finset.univ.filter (fun f => leptonRep f = g),
          (leptonFlavors P H).coeff f * (leptonFlavors P H).mass f ^ 2 := by
          apply Finset.sum_congr rfl
          intro f hf
          have he := (species_rep f).symm.trans (congrArg species (Finset.mem_filter.mp hf).2)
          simp [blockCoeff, he, h]
        _ = 0 := hf.pv₂ g hg
    · apply Finset.sum_eq_zero
      intro f hf
      have he := (species_rep f).symm.trans (congrArg species (Finset.mem_filter.mp hf).2)
      simp [blockCoeff, he, h]

private theorem blockCoeff_measure (b : Option (Fin n)) :
    DecSameMeas (decWith (leptonFlavors P H) (blockCoeff P H b)) leptonRep
      (OrderNine.flavors (own P H b)) leptonRep := by
  intro g
  change (∑ f, (blockCoeff P H b f : ℂ) * g ((leptonFlavors P H).mass f)
    ((leptonFlavors P H).mass (leptonRep f))) = _
  rw [← sorted.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp only [blockCoeff, species_sorted, ite_true, rep_sorted, mass_sorted, coeff_sorted]
  · intro j _ hj
    simp [blockCoeff, species_sorted, hj]
  · simp

/-- The projected class sum of the full theory is the sum of the class sums of
the individual physical lepton blocks. The same photon parameters are used. -/
theorem qPair_blocks (hp : Physical P H) {K : ℝ} (hK : -(4 * P.m ^ 2) < K) :
    qPair (leptonFlavors P H) leptonRep P.e P.mγ P.Λ K =
      ∑ b : Option (Fin n), qPair (OrderNine.flavors (own P H b)) leptonRep P.e P.mγ P.Λ K := by
  let Φ := leptonFlavors P H
  have hf := hp.toFermions.config
  have hsum (s : Finset (Option (Fin n))) :
      qPair (decWith Φ (fun f => ∑ b ∈ s, blockCoeff P H b f)) leptonRep P.e P.mγ P.Λ K =
        ∑ b ∈ s, qPair (decWith Φ (blockCoeff P H b)) leptonRep P.e P.mγ P.Λ K := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hz := dec_qPair_lin (Φ := Φ) (rep := leptonRep) hp.hm hf.mass hf.repr P hp.he
        (DecPV.zero (Φ := Φ) (rep := leptonRep)) DecPV.zero 1 hp.photon
        (hp.photon.trans hp.ordered) hK
      simp only [mul_zero, add_zero, Complex.ofReal_one, one_mul] at hz
      linear_combination -hz
    | @insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      have h := dec_qPair_lin (Φ := Φ) (rep := leptonRep) hp.hm hf.mass hf.repr P hp.he
        (blockCoeff_pv hp b) (DecPV.sum s fun b _ => blockCoeff_pv hp b) 1
        hp.photon (hp.photon.trans hp.ordered) hK
      simp only [one_mul, Complex.ofReal_one] at h
      rw [h, ih]
  have hfull : decWith Φ (fun f => ∑ b, blockCoeff P H b f) = Φ := by
    have he (f : Flavour n) : (∑ b, blockCoeff P H b f) = Φ.coeff f := by
      rw [Finset.sum_eq_single (species f)]
      · simp [blockCoeff, Φ]
      · intro b _ hb
        simp [blockCoeff, Ne.symm hb]
      · simp
    unfold decWith
    simp only [he]
  change qPair Φ leptonRep P.e P.mγ P.Λ K = _
  rw [← hfull, hsum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact dec_qPair_congr (blockCoeff_measure (P := P) (H := H) b) P.e P.mγ P.Λ K

end
end QED.FourLoop.MuonTau

end
