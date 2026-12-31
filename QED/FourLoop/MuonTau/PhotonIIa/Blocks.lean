module

public import QED.FourLoop.MuonTau.Polarization
public import QED.FourLoop.SetTwo.RayErrorPhysical

/-! Linearity of the finite polarization on complete lepton blocks. -/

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
open ChainPilot.KS

/-- The finite class sum is additive on PV-closed coefficient vectors. -/
theorem qPair_sum {P : Params} {F : Type} [Fintype F] [DecidableEq F]
    {Φ : Lepton.Flavors F} {rep : F → F} {m : ℝ}
    (w : TraceLine.SpectralLift.Damped.Ray.Config P Φ rep m)
    {ι : Type} [DecidableEq ι] (S : Finset ι) {v : ι → F → ℝ}
    (hv : ∀ i ∈ S, DecPV Φ rep (v i)) {a b K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : -(4*m^2) < K) :
    qPair (decWith Φ fun f => ∑ i ∈ S, v i f) rep P.e a b K =
      ∑ i ∈ S, qPair (decWith Φ (v i)) rep P.e a b K := by
  induction S using Finset.induction_on with
  | empty =>
    have h := dec_qPair_lin w.hm w.mass w.repr P w.he (DecPV.zero (Φ := Φ) (rep := rep)) DecPV.zero 1 ha hb hK
    simp only [mul_zero, add_zero, Complex.ofReal_one, one_mul] at h
    have hz : qPair (decWith Φ fun _ => 0) rep P.e a b K = 0 := by
      linear_combination -h
    simpa using hz
  | insert i S hi ih =>
    have hvS : ∀ j ∈ S, DecPV Φ rep (v j) := fun j hj => hv j (Finset.mem_insert_of_mem hj)
    have e : (fun f => ∑ j ∈ insert i S, v j f) =
        fun f => 1 * v i f + ∑ j ∈ S, v j f := by
      funext f
      rw [Finset.sum_insert hi, one_mul]
    rw [e, dec_qPair_lin w.hm w.mass w.repr P w.he (hv i (Finset.mem_insert_self i S))
      (DecPV.sum S hvS) 1 ha hb hK, ih hvS, Finset.sum_insert hi, Complex.ofReal_one, one_mul]

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}


theorem species_rep (f : Flavour n) : species (leptonRep f) = species f := by
  cases f <;> rfl

/-- Reuse a one-species polarization theory for a complete heavy block. -/
def speciesParams (P : Params) (H : Fin n → HeavyLepton) : Option (Fin n) → Params
  | none => P
  | some i => { P with m := (H i).m, M₁ := (H i).M₁, M₂ := (H i).M₂, c₁ := (H i).c₁, c₂ := (H i).c₂ }

def speciesCoeff (P : Params) (H : Fin n → HeavyLepton) (i : Option (Fin n)) (f : Flavour n) :=
  if species f = i then (leptonFlavors P H).coeff f else 0

theorem speciesCoeff_pv (hf : Fermions P H) (i : Option (Fin n)) :
    DecPV (leptonFlavors P H) leptonRep (speciesCoeff P H i) := by
  have h := hf.config
  constructor <;> intro b hb
  · by_cases hi : species b = i
    · refine (Finset.sum_congr rfl fun f hf' => ?_).trans (h.pv₁ b hb)
      have e := congrArg species (Finset.mem_filter.mp hf').2
      simp only [species_rep] at e
      simp [speciesCoeff, e, hi]
    · refine Finset.sum_eq_zero fun f hf' => ?_
      have e := congrArg species (Finset.mem_filter.mp hf').2
      simp only [species_rep] at e
      simp [speciesCoeff, e, hi]
  · by_cases hi : species b = i
    · refine (Finset.sum_congr rfl fun f hf' => ?_).trans (h.pv₂ b hb)
      have e := congrArg species (Finset.mem_filter.mp hf').2
      simp only [species_rep] at e
      simp [speciesCoeff, e, hi]
    · refine Finset.sum_eq_zero fun f hf' => ?_
      have e := congrArg species (Finset.mem_filter.mp hf').2
      simp only [species_rep] at e
      simp [speciesCoeff, e, hi]

theorem speciesCoeff_sum (P : Params) (H : Fin n → HeavyLepton) :
    decWith (leptonFlavors P H) (fun f => ∑ i, speciesCoeff P H i f) =
      leptonFlavors P H := by
  have e : (fun f => ∑ i, speciesCoeff P H i f) = (leptonFlavors P H).coeff := by
    funext f
    simp [speciesCoeff]
  rw [e]
  rfl

theorem species_measure (P : Params) (H : Fin n → HeavyLepton) (i : Option (Fin n)) :
    DecSameMeas (decWith (leptonFlavors P H) (speciesCoeff P H i)) leptonRep
      (flavors (speciesParams P H i)) leptonRep := by
  classical
  intro g
  cases i with
  | none =>
    simp [decWith, speciesCoeff, speciesParams, flavors, leptonFlavors,
      leptonRep, species, Fintype.sum_sum_type]
  | some i =>
    simp only [decWith, speciesCoeff, speciesParams, flavors, leptonFlavors,
      leptonRep, species, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
      Sum.elim_inr]
    simp only [Params.mass, Params.loopCoeff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

/-- The polarization is evaluated on the same complete blocks as the shell subtraction. -/
theorem Fermions.qPair_species (hf : Fermions P H) {a b K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K) :
    qPair (leptonFlavors P H) leptonRep P.e a b K =
      ∑ i : Option (Fin n), qPair (flavors (speciesParams P H i)) leptonRep P.e a b K := by
  classical
  rw [← speciesCoeff_sum P H, qPair_sum hf.config Finset.univ
    (fun i _ => speciesCoeff_pv hf i) ha hb (by nlinarith [hf.hm])]
  exact Finset.sum_congr rfl fun i _ => dec_qPair_congr (species_measure P H i) _ _ _ _

end QED.FourLoop.MuonTau

end

end
