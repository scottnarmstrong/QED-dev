/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertStatement
public import QED.Textbook.ClosedAnalytic

/-!
# The ordinary marked part of the two-photon sum
-/

@[expose] public section

open QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.OrderNine QED.FourLoop QED.TwoLoop.Routing
open Filter Topology MeasureTheory
open QED.Textbook.Insertion
open scoped Classical

namespace QED.Textbook

noncomputable section

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}

/-- A proper two-photon graph with a marked ordinary gauge vertex has more than
one vertex, since its two distinct external photon slots must both be attached. -/
theorem closed_ordinary_nonsingleton (hc : IsOnePI C)
    (hm : markedKind (na := 1) C .gauge true) : 1 < N := by
  obtain ⟨t, a, ha, he, hk, _⟩ := hm
  have hpos : 0 < N := Nat.zero_lt_of_lt t.1.isLt
  by_contra! hn
  obtain ⟨b, hb⟩ := photon_slot hc.1 0
  have ht (v : Fin N) : v = t.1 := Fin.ext (by omega)
  have hab : b = a := by
    apply Sigma.ext (ht b.1 |>.trans ha.symm)
    have hslot : (κ a.1).photonSlots = 1 := by rw [ha, hk]; rfl
    have hbslot : (κ b.1).photonSlots = 1 := by rw [ht b.1, hk]; rfl
    apply (Fin.heq_ext_iff (hbslot.trans hslot.symm)).mpr
    have hbval := b.2.isLt
    have haval := a.2.isLt
    omega
  have h := C.1.2.injective (hb.trans ((congrArg Sum.inr hab).trans he.symm))
  exact (by decide : (0 : Fin 2) ≠ Fin.last 1) (Sum.inl.inj h)

private theorem photon_vertex_zero (v : Fin N) (hk : κ v = .photonCt)
    (e d₁ d₂ dm d₃ m : ℝ) (α β : Wick.FermionVertex κ → Fin 4)
    (lor : Wick.PhotonSlot κ → Fin 4) (p : Wick.FermionVertex κ → Vec)
    (q : Wick.PhotonSlot κ → Vec) (hz : q (first v hk) = 0) :
    Wick.vertexFactor e d₁ d₂ dm d₃ m α β lor p q v = 0 := by
  unfold Wick.vertexFactor
  split
  next h => cases hk.symm.trans h
  next h => cases hk.symm.trans h
  next h => cases hk.symm.trans h
  next h =>
    change q ⟨v, ⟨0, _⟩⟩ = 0 at hz
    rw [hz]
    simp [QED.Minkowski.dot_eq]

/-- At zero external momenta, a photon counterterm attached to an external
photon has zero vertex factor by momentum conservation, so the entire
contraction has zero prescription limit. -/
theorem closed_external_photonCt {g : Grading κ} {P : Params} {D : Ct}
    {k : ℕ} (hp : Regulated P) (hD : BlockedBelow D leptonRep k)
    (hc : IsOnePI C) (hg : gradedOrder κ g < 2*(k+1))
    (a : Wick.PhotonSlot κ) (j : Fin 2) (he : C.1.2 (.inl j) = .inr a)
    (hk : κ a.1 = .photonCt) (μ : Fin 2 → Fin 4) :
    limitValue P (electronFlavors P) D C g 0 0 0 ![] ![] μ = 0 := by
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hlim := limitValue_tendsto ![] ![] μ hA.toBlocks
    (hD.blocked (C := C) hg) (External.of_one hc (by decide))
    ⟨0, closed_lineClear hp⟩
  have hv (ε : ℝ) : Graded.contractionValue {P with ε} (electronFlavors P) D C g
      0 0 0 ![] ![] μ = 0 := by
    rw [show (0 : Fin 0 → Vec) = ![] from Subsingleton.elim _ _]
    unfold Graded.contractionValue
    have hf (ℓ : Loops (loopCount C)) :
        Graded.regulatedAmplitude {P with ε} (electronFlavors P) D C g ![] 0
          (lineMomentum₂ C ![] ![] 0 ℓ) ![] ![] μ = 0 := by
      let w := lineMomentum₂ C ![] ![] 0 ℓ
      have hext (v : Fin N) : externalMomentum C ![] ![] 0 v = 0 := by
        simp [externalMomentum]
      have hs : ∑ v, externalMomentum C ![] ![] 0 v = 0 :=
        Finset.sum_eq_zero fun v _ => hext v
      have hc' := isConserved_lineMomentum₂ (C := C) hc.2.1 hs ℓ
      have hb : Balanced w := balanced _ fun v => by
        simpa only [IsConserved, inflow, hext, add_zero, w] using hc' v
      have hz := external_photon w he
      have hfirst : current w (first a.1 hk) = 0 := by
        rcases pair_slots hk a.2 with eq|eq
        · change current w ⟨a.1, a.2⟩ = 0 at hz
          rwa [eq] at hz
        · change current w ⟨a.1, a.2⟩ = 0 at hz
          rwa [eq, opposite hb hk, neg_eq_zero] at hz
      have hmoment : photonMomentum₂ C 0 w (first a.1 hk) = 0 := by
        simp only [photonMomentum₂, Pi.zero_apply, ite_self, Finset.sum_const_zero, zero_add]
        rw [← current_formula, hfirst]
      unfold Graded.regulatedAmplitude
      refine Finset.sum_eq_zero fun φ _ => mul_eq_zero_of_right _ ?_
      unfold Graded.contractionAmplitude
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ =>
        Finset.sum_eq_zero fun lor _ => ?_
      apply mul_eq_zero_of_right
      apply mul_eq_zero_of_left
      apply mul_eq_zero_of_left
      apply Finset.prod_eq_zero (Finset.mem_univ a.1)
      dsimp only
      apply photon_vertex_zero a.1 hk
      exact hmoment
    simp [QED.TwoLoop.jointEnergyFirstIntegral, hf]
  have hcst : Tendsto (fun ε : ℝ => Graded.contractionValue {P with ε}
      (electronFlavors P) D C g 0 0 0 ![] ![] μ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [hv] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ))
      (𝓝[>] 0) (𝓝 0))
  exact tendsto_nhds_unique hlim hcst

/-- Vacuum polarization of degree zero is absent because two external
photons cannot be attached to a graph with zero vertices. -/
theorem closed_photon_degree_zero {F : Type} [Fintype F] [DecidableEq F]
    (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (p : Vec) (μ ν : Fin 4) : photonLimit P Φ D 0 p μ ν = 0 := by
  unfold photonLimit limitPart
  simp only [Nat.mul_zero, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
  have hf (κ : Fin 0 → Wick.VertexKind) :
      (Finset.univ : Finset (Contraction 0 2 κ)).filter IsOnePI = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro C _ hc
    obtain ⟨a, _⟩ := photon_slot hc.1 0
    exact a.1.elim0
  simp [hf]

/-- For vacuum polarization the ordinary marked sum with singleton graphs
included equals the sum restricted to graphs with at least two vertices. -/
theorem closed_fullOrdinary_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (K : ℕ) (μ : Fin 1 → Fin 4) (ν : Fin 4) :
    fullOrdinaryPart P Φ D K true (0 : Fin 0 → Vec) (0 : Fin 0 → Vec)
      (0 : Fin 1 → Vec) ![] ![] μ ν =
    ordinaryPart P Φ D K true (0 : Fin 0 → Vec) (0 : Fin 0 → Vec)
      (0 : Fin 1 → Vec) ![] ![] μ ν := by
  unfold fullOrdinaryPart ordinaryPart weightedSum
  refine Finset.sum_congr rfl fun N _ => congrArg ((N.factorial : ℂ)⁻¹ * ·) ?_
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun g _ => ?_
  apply Finset.sum_congr
  · ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨closed_ordinary_nonsingleton h.1 h.2, h⟩, fun h => h.2⟩
  · intro C _
    rfl

private theorem closed_tag_true (t : Wick.FermionVertex κ) :
    (tag C (.inr t)).isSome = true := by
  unfold tag classify
  split <;> simp_all

/-- In the two-photon function there are no open fermion paths, so the
part with the ordinary probe on an open fermion path is zero. -/
theorem closed_fullOrdinary_open_zero {F : Type} [Fintype F] [DecidableEq F]
    (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (K : ℕ) (μ : Fin 1 → Fin 4) (ν : Fin 4) :
    fullOrdinaryPart P Φ D K false (0 : Fin 0 → Vec) (0 : Fin 0 → Vec)
      (0 : Fin 1 → Vec) ![] ![] μ ν = 0 := by
  unfold fullOrdinaryPart weightedSum
  refine Finset.sum_eq_zero fun N _ => mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun κ _ => Finset.sum_eq_zero fun g _ => ?_
  refine Finset.sum_eq_zero fun C hc => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  obtain ⟨_, t, a, _, _, _, ht⟩ := hc
  rw [closed_tag_true t] at ht
  cases ht

/-- In the two-photon function there are no open fermion paths, so a
probe at a gauge counterterm on an open fermion path has zero contribution. -/
theorem closed_counterterm_open_zero {F : Type} [Fintype F] [DecidableEq F]
    (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (K j : ℕ) (μ : Fin 1 → Fin 4) (ν : Fin 4) :
    countertermPart P Φ D K j false (0 : Fin 0 → Vec) (0 : Fin 0 → Vec)
      (0 : Fin 1 → Vec) ![] ![] μ ν = 0 := by
  unfold countertermPart weightedSum
  refine Finset.sum_eq_zero fun N _ => mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun κ _ => Finset.sum_eq_zero fun g _ => ?_
  refine Finset.sum_eq_zero fun C hc => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  obtain ⟨_, t, a, _, _, _, _, ht⟩ := hc
  rw [closed_tag_true t] at ht
  cases ht

end

end QED.Textbook

end
