module

public import QED.FourLoop.MuonTau.PhotonIIa.Blocks
public import QED.FourLoop.SetTwo.HostMixRadial

/-! Analytic witnesses for a finite sum of complete polarization blocks. -/

@[expose] public section

noncomputable section
open Filter Topology Set Complex
namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open Graded (leptonRep)
open GradedProof.RPi4
open OrderNine (flavors Regulated)
open ChainPilot.Marked.Coil.Panel.Ports.Single
open ChainPilot.Marked.Coil
open TraceLine SpectralLift

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

theorem fits_sum {ι : Type} (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, Resolvent.Fits P (f i)) :
    Resolvent.Fits P (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Resolvent.Fits.constant P 0
  | insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i S)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem rule_sum {ι : Type} (S : Finset ι) (f : ι → ℂ → ℂ)
    {G : (ℂ → ℂ) → ℝ} (hG : Resolvent.Rule P G)
    (hf : ∀ i ∈ S, Resolvent.Fits P (f i)) :
    G (fun z => ∑ i ∈ S, f i z) = ∑ i ∈ S, G (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hG.zero
  | insert i S hi ih =>
    have hS : ∀ j ∈ S, Resolvent.Fits P (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [hG.plus (hf i (Finset.mem_insert_self i S)) (fits_sum S f hS), ih hS]

theorem Fermions.species_mass (hf : Fermions P H) (i : Option (Fin n)) :
    P.m ≤ (speciesParams P H i).m := by
  cases i with
  | none => exact le_rfl
  | some i => exact (hf.heavy i).le

theorem Fermions.species_physical (hf : Fermions P H) (ha : 0 < P.mγ)
    (ham : P.mγ < P.m) (hab : P.mγ < P.Λ) (i : Option (Fin n)) :
    ChainPilot.KS.Physical (speciesParams P H i) := by
  have hb := ha.trans hab
  cases i with
  | none =>
    exact ⟨⟨hf.he,hf.hm,ha,hb,hf.electron.first,hf.electron.second,
      hf.electron.charge,hf.electron.mass⟩,hab,by change P.mγ < 2*P.m; linarith [hf.hm]⟩
  | some i =>
    have hm := hf.hm.trans (hf.heavy i)
    exact ⟨⟨hf.he,hm,ha,hb,(hf.pairs i).first,(hf.pairs i).second,
      (hf.pairs i).charge,(hf.pairs i).mass⟩,hab,by
        change P.mγ < 2*(H i).m
        linarith [hf.heavy i]⟩

theorem Fermions.species_zone (hf : Fermions P H) (ham : P.mγ < P.m)
    (hab : P.mγ < P.Λ) (i : Option (Fin n)) :
    zone (speciesParams P H i) = zone P := by
  have h := hf.species_mass i
  have ha : (speciesParams P H i).mγ = P.mγ := by cases i <;> rfl
  have hb : (speciesParams P H i).Λ = P.Λ := by cases i <;> rfl
  simp only [zone, Tube.Second.threshold, ha, hb, min_eq_left hab.le,
    min_eq_right (ham.le.trans h), min_eq_right ham.le]

/-- The subtracted polarization at fixed photon cutoffs has a holomorphic
extension on the electron domain with the same growth bound. -/
theorem Fermions.actual_fits (hf : Fermions P H) (ha : 0 < P.mγ)
    (ham : P.mγ < P.m) (hab : P.mγ < P.Λ) :
    ∃ f : ℂ → ℂ, Resolvent.Fits P f ∧ ∀ K : ℝ, 0 ≤ K →
      f ↑K = Damped.Ray.subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ K := by
  classical
  have hp := hf.species_physical ha ham hab
  choose f hf' using fun i => exists_valid (hp i)
  have hfit (i : Option (Fin n)) : Resolvent.Fits P (f i) := by
    obtain ⟨⟨C,hC⟩,hA⟩ := valid_fit (hp i).toRegulated (hf' i)
    have e := hf.species_zone ham hab i
    exact ⟨⟨C,⟨hC.positive,e ▸ hC.cont,fun z hz => hC.bound z (e.symm ▸ hz)⟩⟩, e ▸ hA⟩
  refine ⟨fun z => ∑ i, f i z, fits_sum Finset.univ f (fun i _ => hfit i), fun K hK => ?_⟩
  have e (i : Option (Fin n)) : f i ↑K =
      Damped.Ray.subQ (flavors (speciesParams P H i)) leptonRep P.e P.mγ P.Λ K := by
    have ht := Tube.Second.threshold_pos (hp i).toRegulated
    rw [(hf' i).2 K ((neg_lt_zero.mpr (sq_pos_of_pos ht)).trans_le hK),
      Tube.Second.form, Damped.Ray.form_pair (hp i) hK]
    cases i <;> rfl
  simp only [e, Damped.Ray.subQ]
  rw [hf.qPair_species ha (ha.trans hab) hK, hf.qPair_species ha (ha.trans hab) (K := 0) le_rfl,
    Finset.sum_sub_distrib]

end QED.FourLoop.MuonTau

end

end
