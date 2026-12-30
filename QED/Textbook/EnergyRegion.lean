/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.EnergyAmplitude
public import QED.GradedProof.LeptonFamilies.OpenLine
public import QED.GradedProof.LeptonFamilies.LeptonSplit
public import QED.GradedProof.LeptonFamilies.Covariance
public import QED.Frozen.FourLoop.ElectronFlavors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The subthreshold region of the pure electron theory
-/

@[expose] public section

open MeasureTheory Filter Topology Complex
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.TwoLoop QED.TwoLoop.Routing
open QED.GradedProof.X0 QED.TwoLoop.Relabel
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.LeptonFamilies
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

/-- A four-momentum with components in the stated scalar field. -/
abbrev FourMomentum (𝕜 : Type) := Fin 4 → 𝕜

/-- Outgoing fermion momenta, incoming fermion momenta, and incoming photon momenta. -/
abbrev ExternalMomenta (𝕜 : Type) (nf na : ℕ) :=
  (Fin nf → FourMomentum 𝕜) × (Fin nf → FourMomentum 𝕜) × (Fin na → FourMomentum 𝕜)

/-- A subthreshold region containing the mass shell of the electron, with spacelike transfer,
and a neighbourhood of zero within the momentum conservation subspace. -/
def momentumRegion (P : Params) (nf na : ℕ) : Set (ExternalMomenta ℝ nf na) :=
  {p | (∑ i, p.1 i) = (∑ i, p.2.1 i) + (∑ j, p.2.2 j) ∧
    (∀ i, -(P.m + lightRadius P) ^ 2 < Minkowski.dot (p.1 i) (p.1 i)) ∧
    (∀ i, -(P.m + lightRadius P) ^ 2 < Minkowski.dot (p.2.1 i) (p.2.1 i)) ∧
    (∀ i, -(if nf = 0 then lightRadius P else 2 * lightRadius P) ^ 2 <
      Minkowski.dot (p.2.2 i) (p.2.2 i))}

/-- A spatially dependent real translation of each loop energy. -/
abbrev EnergyOffsets (L : ℕ) := Shift L

variable {P : Params} {nf na N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ} {D : Ct}

private theorem admissible (hp : Regulated P) :
    Admissible P (electronFlavors P) leptonRep :=
  admissible_one hp

/-- At the orders in the electron vertex, self-energy, and vacuum polarization, all
counterterms used on fermion loops agree within the Pauli–Villars flavour block. -/
theorem electron_blocked (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3)
    (hc : IsOnePI C) (horder : (0 < nf ∧ gradedOrder κ g ≤ 9) ∨ gradedOrder κ g ≤ 6) :
    Blocked (electronFlavors P) D g leptonRep C := by
  intro φ hp t ht
  by_cases he : φ t = (electronFlavors P).openLine
  · rw [he]
    exact ⟨rfl, rfl, rfl⟩
  apply hD.1
  rcases horder with ⟨hn, hk⟩ | hk
  · have h₁ := four_ports (electronFlavors P) hc hn hp t he
    have h₂ := slot_bound g t ht
    omega
  · exact level_lt (l := 3) (by omega) ht

/-- The lightest mass on each line of the pure electron theory is one of the masses carried
by the line. -/
theorem electron_lineMass_carried (i : Line C) :
    Carried P (electronFlavors P) i (lineMass P (electronFlavors P) i) := by
  rcases i with f | u
  · refine ⟨(electronFlavors P).openLine, fun _ => rfl, ?_⟩
    simp only [lineMass, Sum.elim_inl]
    split <;> rfl
  · change min P.mγ P.Λ = P.mγ ∨ min P.mγ P.Λ = P.Λ
    rcases le_total P.mγ P.Λ with h | h
    · exact .inl (min_eq_left h)
    · exact .inr (min_eq_right h)

/-- Staying uniformly between the energy poles of the lightest mass on every line. -/
def energyOffsetsOK (P : Params) (C : Contraction nf na κ) (p : ExternalMomenta ℝ nf na)
    (θ : EnergyOffsets (loopCount C)) : Prop :=
  Continuous θ ∧ ∀ i : Line C, ∃ δ,
    Gap (coefficients C i) (extPart C p.1 p.2.1 p.2.2 i) θ
      (lineMass P (electronFlavors P) i) δ

/-- The explicit clearance condition suffices for the rotation of all propagators. -/
theorem energyOffsetsOK_iff (hp : Regulated P) {p : ExternalMomenta ℝ nf na}
    {θ : EnergyOffsets (loopCount C)} :
    energyOffsetsOK P C p θ ↔ LineClear P (electronFlavors P) p.1 p.2.1 p.2.2 C θ := by
  constructor
  · intro h
    refine ⟨h.1, fun i => ?_⟩
    obtain ⟨δ, hδ⟩ := h.2 i
    exact ⟨_, δ, hδ, fun _ hm => (admissible hp).lineMass_le hm⟩
  · intro h
    refine ⟨h.cont, fun i => ?_⟩
    obtain ⟨m, δ, hg, hm⟩ := h.allowance i
    refine ⟨δ, hg.positive, hg.small, fun v => ?_⟩
    have hh := hm _ (electron_lineMass_carried i)
    linarith only [hg.margin v, hh]

/-- In the three physical external-leg configurations, the subthreshold inequalities and
momentum conservation guarantee a continuous displacement clearing all mass poles. -/
theorem region_offsets (hp : Regulated P) (hc : IsOnePI C)
    (hlegs : (nf = 1 ∧ na = 1) ∨ (nf = 1 ∧ na = 0) ∨ (nf = 0 ∧ na = 2))
    {p : ExternalMomenta ℝ nf na} (h : p ∈ momentumRegion P nf na) :
    ∃ θ, energyOffsetsOK P C p θ := by
  rcases p with ⟨po, pi, q⟩
  rcases hlegs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hm, ho, hi, hq⟩ := h
    have hq' : q = fun _ => po 0 - pi 0 := by
      funext j
      rw [Subsingleton.elim j 0]
      have he : po 0 = pi 0 + q 0 := by simpa only [Fin.sum_univ_one] using hm
      exact eq_sub_of_add_eq (by simpa [add_comm] using he.symm)
    have he : po = fun _ => po 0 := funext fun j => congrArg po (Subsingleton.elim j 0)
    have hi' : pi = fun _ => pi 0 := funext fun j => congrArg pi (Subsingleton.elim j 0)
    have hh : VertexCone P (electronFlavors P) (po 0) (pi 0) := by
      refine ⟨ho 0, hi 0, ?_⟩
      have hz := hq 0
      rw [hq'] at hz
      exact hz
    obtain ⟨θ, hθ⟩ := (admissible hp).vertex_clear hc hh
    refine ⟨θ, (energyOffsetsOK_iff hp).2 ?_⟩
    change LineClear P (electronFlavors P) po pi q C θ
    rw [he, hi', hq']
    exact hθ
  · obtain ⟨hm, ho, hi, hq⟩ := h
    have he : po 0 = pi 0 := by simpa using hm
    have hp' : po = ![po 0] := by funext j; fin_cases j; rfl
    have hi' : pi = ![po 0] := by funext j; fin_cases j; exact he.symm
    have hq' : q = ![] := Subsingleton.elim _ _
    obtain ⟨θ, hθ⟩ := (admissible hp).self_clear hc (ho 0)
    refine ⟨θ, (energyOffsetsOK_iff hp).2 ?_⟩
    change LineClear P (electronFlavors P) po pi q C θ
    rw [hp', hi', hq']
    exact hθ
  · obtain ⟨hm, ho, hi, hq⟩ := h
    have he : q 0 + q 1 = 0 := by simpa [Fin.sum_univ_two] using hm.symm
    have hq' : q = ![q 0, -q 0] := by
      funext j
      fin_cases j
      · rfl
      · exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
    obtain ⟨θ, hθ⟩ := (admissible hp).photon_clear hc (hq 0)
    refine ⟨θ, (energyOffsetsOK_iff hp).2 ?_⟩
    change LineClear P (electronFlavors P) po pi q C θ
    rw [show po = ![] from Subsingleton.elim _ _, show pi = ![] from Subsingleton.elim _ _, hq']
    exact hθ

/-- If all external energies are zero, no displacement of the loop energies is needed. -/
theorem spatial_offsets (hp : Regulated P) {p : ExternalMomenta ℝ nf na}
    (ho : ∀ i, p.1 i 0 = 0) (hi : ∀ i, p.2.1 i 0 = 0)
    (hq : ∀ i, p.2.2 i 0 = 0) :
    energyOffsetsOK P C p 0 := by
  refine ⟨continuous_const, fun i => ?_⟩
  have he : extPart C p.1 p.2.1 p.2.2 i 0 = 0 := by
    unfold extPart externalMomentum
    split <;> simp [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, ite_apply, ho, hi, hq]
  apply Network.gap_of_ratio (t := 1/2) ((admissible hp).lineMass_pos i)
    (by norm_num) (by norm_num)
  intro v
  simp [offset, reading, he, Network.energy_nonneg]

private theorem extPart_cont (i : Line C) :
    Continuous (fun p : ExternalMomenta ℝ nf na => cv (extPart C p.1 p.2.1 p.2.2 i)) := by
  apply continuous_pi
  intro j
  apply continuous_ofReal.comp
  unfold extPart externalMomentum
  split
  · exact continuous_const
  · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, ite_apply, Pi.zero_apply]
    apply continuous_finsetSum
    intro v _
    apply Continuous.sub
    · apply Continuous.add
      · apply continuous_finsetSum
        intro i _
        split
        · fun_prop
        · exact continuous_const
      · apply continuous_finsetSum
        intro i _
        split
        · fun_prop
        · exact continuous_const
    · apply continuous_finsetSum
      intro i _
      split
      · fun_prop
      · exact continuous_const

/-- The displacement can be zero for every sufficiently small external momentum, uniformly
in the energy and spatial integration variables. -/
theorem small_offsets (hp : Regulated P) :
    ∀ᶠ p in 𝓝 (0 : ExternalMomenta ℝ nf na), energyOffsetsOK P C p 0 := by
  have h₀ : energyOffsetsOK P C (0 : ExternalMomenta ℝ nf na) 0 :=
    spatial_offsets hp (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  choose δ hδ using h₀.2
  have he := eventually_all.mpr fun (i : Line C) =>
    close_vec (extPart_cont i) (m := lineMass P (electronFlavors P) i) rfl (hδ i).positive
  filter_upwards [he] with p h
  exact ⟨continuous_const, fun i => ⟨δ i / 2, (hδ i).stable (h i)⟩⟩

end

end QED.GradedProof.Bridge

end
