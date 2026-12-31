module

public import QED.FourLoop.MuonTau.ReduceIIa.OpenShare
public import QED.FourLoop.SetTwo.RayErrorPhysical
public import QED.GradedProof.RPi4DecLin

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Complex
open QED.WickModel (Params)
open QED.Lepton (Flavors HeavyLepton leptonFlavors)
open QED.Graded (leptonRep)
open QED.GradedProof.RPi4
open QED.OrderNine (flavors noHeavy)
open QED.ChainPilot.Dispersion (Density)
open QED.ChainPilot.Dispersion.Continuation (Expansion atom)
open QED.ChainProof.SetANestedAt (exists_isPol setAPol_eq regFlavors_mass_ge)
open QED.ChainProof.SetAPauli (SetAAdm)
open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (subQ form_pair)

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

/-- A finite sum of Pauli–Villars closed coefficient vectors remains linear at
both the fixed invariant and the charge subtraction point. -/
theorem qPair_sumIIa {F ι : Type} [Fintype F] [DecidableEq F] [DecidableEq ι]
    (Φ : Flavors F) (rep : F → F) (m : ℝ) (hm : 0 < m)
    (hmass : ∀ f, m ≤ Φ.mass f) (hrep : ∀ f, rep (rep f) = rep f)
    {P : Params} (he : P.e ≠ 0) {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : -(4 * m ^ 2) < s) (S : Finset ι) (v : ι → F → ℝ)
    (hv : ∀ i ∈ S, DecPV Φ rep (v i)) :
    qPair (decWith Φ fun f => ∑ i ∈ S, v i f) rep P.e a b s =
      ∑ i ∈ S, qPair (decWith Φ (v i)) rep P.e a b s := by
  induction S using Finset.induction_on with
  | empty =>
    have hz := dec_qPair_lin hm hmass hrep P he (DecPV.zero (Φ := Φ) (rep := rep))
      DecPV.zero 1 ha hb hs
    simp only [mul_zero, add_zero, Complex.ofReal_one, one_mul] at hz
    simp only [Finset.sum_empty]
    linear_combination -hz
  | insert i S hi ih =>
    have hS : ∀ j ∈ S, DecPV Φ rep (v j) := fun j hj => hv j (Finset.mem_insert_of_mem hj)
    have e : (fun f => ∑ j ∈ insert i S, v j f) = fun f => 1 * v i f + ∑ j ∈ S, v j f := by
      funext f
      rw [Finset.sum_insert hi, one_mul]
    rw [e, dec_qPair_lin hm hmass hrep P he (hv i (Finset.mem_insert_self i S))
      (DecPV.sum S hS) 1 ha hb hs, ih hS, Finset.sum_insert hi, Complex.ofReal_one, one_mul]

/-- A complete physical block, with all photon and charge parameters retained. -/
def blockParamsIIa (P : Params) (H : Fin n → HeavyLepton) : Option (Fin n) → Params
  | none => P
  | some i =>
    { P with m := (H i).m, M₁ := (H i).M₁, M₂ := (H i).M₂, c₁ := (H i).c₁, c₂ := (H i).c₂ }

theorem block_physical (hp : Physical P H) (i : Option (Fin n)) :
    ChainPilot.KS.Physical (blockParamsIIa P H i) := by
  cases i with
  | none => exact hp.electronPhysicalIIa
  | some i =>
    exact ⟨⟨hp.he, hp.hm.trans (hp.heavy i), hp.photon, hp.photon.trans hp.ordered,
      (hp.pairs i).first, (hp.pairs i).second, (hp.pairs i).charge, (hp.pairs i).mass⟩,
      hp.ordered, hp.small.trans (by have := hp.heavy i; dsimp [blockParamsIIa]; linarith)⟩

/-- A block mask does not disturb the two cancellations. -/
def blockMask (P : Params) (H : Fin n → HeavyLepton) (i : Option (Fin n))
    (f : Flavour n) : ℝ :=
  if species f = i then (leptonFlavors P H).coeff f else 0

theorem species_repIIa (f : Flavour n) : species (leptonRep f) = species f := by
  cases f <;> rfl

theorem mask_pv (hp : Physical P H) (i : Option (Fin n)) :
    DecPV (leptonFlavors P H) leptonRep (blockMask P H i) := by
  have hB := hp.blocks
  constructor <;> intro b hb
  · by_cases hi : species b = i
    · refine (Finset.sum_congr rfl fun f hf => ?_).trans (hB.charge b hb)
      have hf' := congrArg species (Finset.mem_filter.mp hf).2
      rw [species_repIIa] at hf'
      simp [blockMask, hf'.trans hi]
    · exact Finset.sum_eq_zero fun f hf => by
        have hf' := congrArg species (Finset.mem_filter.mp hf).2
        rw [species_repIIa] at hf'
        simp [blockMask, hf', hi]
  · by_cases hi : species b = i
    · refine (Finset.sum_congr rfl fun f hf => ?_).trans (hB.mass b hb)
      have hf' := congrArg species (Finset.mem_filter.mp hf).2
      rw [species_repIIa] at hf'
      simp [blockMask, hf'.trans hi]
    · exact Finset.sum_eq_zero fun f hf => by
        have hf' := congrArg species (Finset.mem_filter.mp hf).2
        rw [species_repIIa] at hf'
        simp [blockMask, hf', hi]

/-- A masked block has the same measure on copy mass and representative mass
as the one-physical-lepton theory at that block's parameters. -/
theorem mask_measure (i : Option (Fin n)) :
    DecSameMeas (decWith (leptonFlavors P H) (blockMask P H i)) leptonRep
      (flavors (blockParamsIIa P H i)) leptonRep := by
  intro g
  cases i with
  | none =>
    simp [decWith, blockMask, species, Fintype.sum_sum_type,
      flavors, blockParamsIIa, leptonFlavors, leptonRep]
  | some i =>
    simp [decWith, blockMask, species, Fintype.sum_sum_type, Fintype.sum_prod_type,
      flavors, blockParamsIIa, leptonFlavors, leptonRep, Params.mass, Params.loopCoeff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp

/-- The un-subtracted class sum is the sum over the complete physical blocks. -/
theorem qPair_blocksIIa (hp : Physical P H) {s : ℝ} (hs : -(4 * P.m ^ 2) < s) :
    qPair (leptonFlavors P H) leptonRep P.e P.mγ P.Λ s =
      ∑ i : Option (Fin n), qPair (flavors (blockParamsIIa P H i)) leptonRep P.e P.mγ P.Λ s := by
  have hm := le_leptonFlavors_mass P H hp.electron.first hp.electron.second hp.heavy
    (fun i => (hp.pairs i).first) (fun i => (hp.pairs i).second)
  have hv : (fun f => ∑ i : Option (Fin n), blockMask P H i f) = (leptonFlavors P H).coeff := by
    funext f
    simp [blockMask]
  have h := qPair_sumIIa (leptonFlavors P H) leptonRep P.m hp.hm hm leptonRep_idem hp.he
    hp.photon (hp.photon.trans hp.ordered) hs Finset.univ (blockMask P H)
    (fun i _ => mask_pv hp i)
  rw [hv] at h
  change qPair (leptonFlavors P H) leptonRep P.e P.mγ P.Λ s = _ at h
  exact h.trans (Finset.sum_congr rfl fun i _ => dec_qPair_congr (mask_measure i) _ _ _ _)

/-- The subtracted form factor is the sum of the physical blocks for the same
photon pair; no division by the gap in a regulator pair is involved. -/
theorem subQ_blocks (hp : Physical P H) {s : ℝ} (hs : -(4 * P.m ^ 2) < s) :
    subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ s =
      ∑ i : Option (Fin n), subQ (flavors (blockParamsIIa P H i)) leptonRep P.e P.mγ P.Λ s := by
  unfold subQ
  rw [qPair_blocksIIa hp hs, qPair_blocksIIa hp (neg_lt_zero.mpr (by have := hp.hm; positivity)),
    Finset.sum_sub_distrib]

/-- Lowering the mass threshold of an analytic expansion keeps the same atoms. -/
theorem expansion_mono {m M : ℝ} {k : ℕ} {f : ℂ → ℂ} (hm : m ≤ M)
    (h : Expansion M k f) : Expansion m k f := by
  induction h with
  | @line Ω _ μ _ d r j hj =>
    let d' : Density m μ := ⟨d.M, d.x, d.w, d.mass, d.arg,
      d.lo.mono fun _ h => hm.trans h, d.mem, d.majorant, d.lim⟩
    exact Expansion.line d' r hj
  | add _ _ ih ih' => exact ih.add ih'
  | scale c _ ih => exact ih.scale c

/-- The common analytic threshold can be used for any heavier block. -/
theorem block_threshold (hp : Physical P H) (i : Option (Fin n)) :
    Tube.Second.threshold P ≤ Tube.Second.threshold (blockParamsIIa P H i) := by
  cases i with
  | none => rfl
  | some i => exact min_le_min (hp.heavy i).le le_rfl

/-- The spectral form of a one-block theory agrees with the class sum throughout
its real domain of analyticity. -/
theorem form_pair_region {Q : Params} (hp : ChainPilot.KS.Physical Q) {s : ℝ}
    (hs : -(4 * Q.m ^ 2) < s) :
    Tube.Second.form Q s = subQ (flavors Q) leptonRep Q.e Q.mγ Q.Λ s := by
  obtain ⟨D, hd⟩ := hp.toRegulated.lower_exists
  have ha : SetAAdm Q Q.M₁ Q.M₂ Q.c₁ Q.c₂ Q.mγ Q.Λ D :=
    ⟨hp.h₁, hp.h₂, hp.ha, hp.hb, hp.hγ, hp.hΛ, hp.hL, hp.ht, hd⟩
  obtain ⟨A, hA⟩ := exists_isPol hp.hm ha
  rw [Tube.Second.form, setAPol_eq hp.he hp.hm ha hA hs]
  exact pol_eq_qPair_sub (flavors Q) leptonRep hp.hm (regFlavors_mass_ge ha) leptonRep_idem
    (leptonFlavors_blockPV₁ Q noHeavy hp.ha fun i => i.elim0)
    (leptonFlavors_blockPV₂ Q noHeavy hp.hb fun i => i.elim0)
    Q D hp.he hp.hγ hp.hΛ hd hA hs

/-- The fixed-regulator polarization has a finite analytic expansion on the
common electron domain. Each term is a complete Pauli–Villars block. -/
theorem exists_iia_expansion (hp : Physical P H) :
    ∃ f : ℂ → ℂ, Expansion (Tube.Second.threshold P) 1 f ∧
      f 0 = 0 ∧ (∀ s : ℝ, 0 < s → ((f s).re : ℂ) = f s) ∧
      ∀ s : ℝ, -(Tube.Second.threshold P ^ 2) < s →
        f s = subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ s := by
  classical
  choose f hf using fun i : Option (Fin n) => exists_valid (block_physical hp i)
  have hE (i : Option (Fin n)) : Expansion (Tube.Second.threshold P) 1 (f i) :=
    expansion_mono (block_threshold hp i) (hf i).1
  have h0 : Expansion (Tube.Second.threshold P) 1 (fun _ => 0) := by
    simpa using (hE none).scale 0
  have hsum (S : Finset (Option (Fin n))) :
      Expansion (Tube.Second.threshold P) 1 (fun z => ∑ i ∈ S, f i z) := by
    induction S using Finset.induction_on with
    | empty => simpa using h0
    | insert i S hi ih => simpa only [Finset.sum_insert hi] using (hE i).add ih
  refine ⟨fun z => ∑ i, f i z, hsum Finset.univ, ?_, ?_, ?_⟩
  · exact Finset.sum_eq_zero fun i _ => (hf i).zero (block_physical hp i)
  · intro s hs
    rw [Complex.re_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => Resolvent.real_axis (block_physical hp i) (hf i) s hs
  · intro s hs
    have ht := Tube.Second.threshold_pos hp.electronPhysicalIIa.toRegulated
    have hsmall := ChainPilot.Dispersion.Continuation.above hp.electronPhysicalIIa.toRegulated hs
    rw [subQ_blocks hp hsmall]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hts : -(Tube.Second.threshold (blockParamsIIa P H i) ^ 2) < s :=
      (neg_le_neg (pow_le_pow_left₀ ht.le (block_threshold hp i) 2)).trans_lt hs
    rw [(hf i).2 s hts, form_pair_region (block_physical hp i)
      (ChainPilot.Dispersion.Continuation.above (block_physical hp i).toRegulated hts)]
    cases i <;> rfl

/-- The radial line associated to a subtracted-pair witness is exactly the
line installed by the fixed-regulator statement. -/
theorem radial_eq_lineA {f : ℂ → ℂ}
    (h : ∀ s : ℝ, 0 < s → f s = subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ s) :
    radial P f = lineA P H := by
  funext K
  by_cases hk : 0 < K
  · simp only [radial, lineA, ite_eq_left hk, max_eq_left hk.le, h K hk, units, subQ, regulatedQ]
  · simp [radial, lineA, hk, max_eq_right (not_lt.mp hk)]

end QED.FourLoop.MuonTau

end
end
