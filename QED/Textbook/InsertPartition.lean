/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertPathRouting
import Mathlib.Tactic.Abel

/-!
# Partitioning the zero-transfer sum according to the marked vertex
-/

@[expose] public section

open Filter Topology Complex QED.WickModel QED.Graded QED.PowerCounting
open QED.TwoLoop.Routing QED.TwoLoop.Relabel QED.LeptonFamilies QED.ChainProof.RepsIntBB
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} [Fintype F] [DecidableEq F]

private theorem photon_momenta_sum (k : Line C → Vec) (po pi : Fin nf → Vec)
    (q : Fin na → Vec) (t : Fin N) (ht : κ t = .photonCt) :
    photonMomentum₂ C q k (first t ht) + photonMomentum₂ C q k (second t ht) =
      inflow k t + externalMomentum C po pi q t := by
  have h₂ : 2 = (κ t).photonSlots := by simp [ht, Wick.VertexKind.photonSlots]
  have hsum :
      (∑ i : Fin (κ t).photonSlots, photonMomentum₂ C q k ⟨t, i⟩) =
        photonMomentum₂ C q k (first t ht) + photonMomentum₂ C q k (second t ht) := by
    rw [← Equiv.sum_comp (finCongr h₂), Fin.sum_univ_two]
    rfl
  rw [← hsum, inflow_fields, (no_spin k ht).1, (no_spin k ht).2, sub_zero, zero_add]
  have hn₁ (i : Fin nf) : ¬ ∃ s : Wick.FermionVertex κ, s.1 = t ∧
      C.1.1 (.inr s) = .inl i := fun ⟨s, hs, _⟩ => s.2 ((congrArg κ hs).trans ht)
  have hn₂ (i : Fin nf) : ¬ ∃ s : Wick.FermionVertex κ, s.1 = t ∧
      C.1.1 (.inl i) = .inr s := fun ⟨s, hs, _⟩ => s.2 ((congrArg κ hs).trans ht)
  simp only [photonMomentum₂, ← current_formula, Finset.sum_add_distrib, flux,
    externalMomentum, hn₁, hn₂, ite_false, Finset.sum_const_zero, zero_add, sub_zero]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ∃ a : Wick.PhotonSlot κ, a.1 = t ∧ C.1.2 (.inl j) = .inr a
  · obtain ⟨⟨v, i⟩, rfl, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left hi, ite_eq_left ⟨_, rfl, hi⟩]
    · intro b _ hbi
      rw [ite_eq_right]
      intro hb
      apply hbi
      exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hb.symm.trans hi))).2
    · simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hi => h ⟨_, rfl, hi⟩)

private theorem probe_photon_momentum_zero (q : Fin na → Vec)
    (k : Line C → Vec) (s : Wick.PhotonSlot κ) (j : Fin na)
    (h : C.1.2 (.inl j) = .inr s) (hq : q j = 0) :
    photonMomentum₂ C q k s = 0 := by
  unfold photonMomentum₂
  rw [← current_formula, external_photon k h, add_zero]
  rw [Finset.sum_eq_single j]
  · simp only [h, ite_true, hq]
  · intro i _ hi
    rw [ite_eq_right]
    exact fun he => hi (Sum.inl.inj (C.1.2.injective (he.trans h.symm)))
  · simp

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

/-- If the zero-momentum external photon attaches to a photon counterterm,
its vertex factor vanishes by momentum conservation. This holds at every
prescription and with arbitrary other external momenta. -/
theorem photonCt_probe_value (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf (na + 1) κ) (g : Grading κ) (po pi : Fin nf → Vec)
    (q : Fin na → Vec) (a b : Fin nf → Fin 4) (μ : Fin (na + 1) → Fin 4)
    (hc : IsOnePI C) (hm : ∑ i, po i = ∑ i, pi i + ∑ j, q j)
    (s : Wick.PhotonSlot κ) (hs : C.1.2 (.inl (Fin.last na)) = .inr s)
    (ht : κ s.1 = .photonCt) :
    Graded.contractionValue P Φ D C g po pi (Fin.snoc q 0) a b μ = 0 := by
  have hm' : ∑ i, po i = ∑ i, pi i + ∑ j, Fin.snoc q 0 j := by
    simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, add_zero] using hm
  have hsum : ∑ v, externalMomentum C po pi (Fin.snoc q 0) v = 0 := by
    rw [sum_externalMomentum hc.1, hm', sub_self]
  have hf (ℓ : Loops (n C)) :
      Graded.regulatedAmplitude P Φ D C g pi (Fin.snoc q 0)
        (lineMomentum₂ C po pi (Fin.snoc q 0) ℓ) a b μ = 0 := by
    let k := lineMomentum₂ C po pi (Fin.snoc q 0) ℓ
    have hb := isConserved_lineMomentum₂ hc.2.1 hsum ℓ s.1
    have hpair := photon_momenta_sum k po pi (Fin.snoc q 0) s.1 ht
    rw [hb] at hpair
    have hz := probe_photon_momentum_zero (Fin.snoc q 0) k s (Fin.last na) hs
      (by simp)
    have hfirst : photonMomentum₂ C (Fin.snoc q 0) k (first s.1 ht) = 0 := by
      rcases pair_slots ht s.2 with h | h
      · rw [← h]
        exact hz
      · rw [← h] at hpair
        rw [hz, add_zero] at hpair
        exact hpair
    unfold Graded.regulatedAmplitude
    refine Finset.sum_eq_zero fun φ _ => mul_eq_zero_of_right _ ?_
    unfold Graded.contractionAmplitude
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ =>
      Finset.sum_eq_zero fun lor _ => ?_
    apply mul_eq_zero_of_right
    apply mul_eq_zero_of_left
    apply mul_eq_zero_of_left
    apply Finset.prod_eq_zero (Finset.mem_univ s.1)
    dsimp only
    exact photon_vertex_zero s.1 ht _ _ _ _ _ _ _ _ _ _ _ hfirst
  simp [Graded.contractionValue, QED.TwoLoop.jointEnergyFirstIntegral, hf]

/-- The photon counterterm attached to the zero-transfer external photon has zero
prescription limit on the graph's pole-clearing contour. -/
theorem photonCt_probe_limit (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf (na + 1) κ) (g : Grading κ) (po pi : Fin nf → Vec)
    (q : Fin na → Vec) (a b : Fin nf → Fin 4) (μ : Fin (na + 1) → Fin 4)
    {rep : F → F} (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C)
    (hc : IsOnePI C) (hm : ∑ i, po i = ∑ i, pi i + ∑ j, q j)
    (hclear : ∃ θ, LineClear P Φ po pi (Fin.snoc q 0) C θ)
    (s : Wick.PhotonSlot κ) (hs : C.1.2 (.inl (Fin.last na)) = .inr s)
    (ht : κ s.1 = .photonCt) :
    limitValue P Φ D C g po pi (Fin.snoc q 0) a b μ = 0 := by
  have he := External.of_one hc (by omega)
  have hlim := limitValue_tendsto a b μ hB hb he hclear
  have hzero (ε : ℝ) := photonCt_probe_value {P with ε} Φ D C g po pi q a b μ hc hm s hs ht
  have hconst : Tendsto (fun ε : ℝ => Graded.contractionValue {P with ε} Φ D C g po pi
      (Fin.snoc q 0) a b μ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ))
      (𝓝[>] 0) (𝓝 0))
  exact tendsto_nhds_unique hlim hconst

private abbrev WickVal (nf na : ℕ) :=
  ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Grading κ → ℂ

private abbrev WickSel (nf na : ℕ) :=
  ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Grading κ → Prop

private def W (K : ℕ) (V : WickVal nf na) :=
  weightedSum nf na K (fun _ _ => True) V

private def sel (S : WickSel nf na) (V : WickVal nf na) : WickVal nf na :=
  fun C g => if S C g then V C g else 0

private theorem weightedSum_to_W (K : ℕ) (S : WickSel nf na) (V : WickVal nf na) :
    weightedSum nf na K S V = W K (sel S V) := by
  simp only [weightedSum, W, sel, Finset.filter_true, Finset.sum_filter, mul_ite, mul_zero]

private theorem W_add (K : ℕ) (V V' : WickVal nf na) :
    W K (fun C g => V C g + V' C g) = W K V + W K V' := by
  simp only [W, weightedSum, mul_add, Finset.sum_add_distrib]

private theorem W_sum {X : Type} (K : ℕ) (T : Finset X) (V : X → WickVal nf na) :
    W K (fun C g => ∑ i ∈ T, V i C g) = ∑ i ∈ T, W K (V i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [W, weightedSum]
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    rw [W_add, ih]

private theorem W_congr (K : ℕ) (V V' : WickVal nf na)
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}
      (C : Contraction nf na κ) (g : Grading κ), gradedOrder κ g = K → V C g = V' C g) :
    W K V = W K V' := by
  unfold W weightedSum
  refine Finset.sum_congr rfl fun N _ => congrArg ((N.factorial : ℂ)⁻¹ * ·) ?_
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun g hg => ?_
  exact Finset.sum_congr rfl fun C _ => congrArg (_ * ·) (h C g (Finset.mem_filter.mp hg).2)

private def ctSelected (C : Contraction nf (na + 1) κ) (g : Grading κ)
    (k : ℕ) (closed : Bool) : Prop :=
  IsOnePI C ∧ ∃ (t : Wick.FermionVertex κ) (s : Wick.PhotonSlot κ),
    s.1 = t.1 ∧ C.1.2 (.inl (Fin.last na)) = .inr s ∧
    κ t.1 = .gaugeCt ∧ level g t.1 = k ∧ (tag C (.inr t)).isSome = closed

private theorem markedKind_at
    {C : Contraction nf (na + 1) κ} (s : Wick.PhotonSlot κ)
    (hs : C.1.2 (.inl (Fin.last na)) = .inr s) (t : Wick.FermionVertex κ)
    (ht : s.1 = t.1) (kind : Wick.VertexKind) (closed : Bool) :
    markedKind C kind closed ↔ κ t.1 = kind ∧ (tag C (.inr t)).isSome = closed := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ => ⟨t, s, ht, hs, h₁, h₂⟩⟩
  rintro ⟨u, v, hv, hv', hk, hc⟩
  have he : v = s := Sum.inr.inj (hv'.symm.trans hs)
  have hu : u = t := Subtype.ext (hv.symm.trans ((congrArg Sigma.fst he).trans ht))
  subst u
  exact ⟨hk, hc⟩

private theorem ctSelected_at
    {C : Contraction nf (na + 1) κ} (g : Grading κ) (s : Wick.PhotonSlot κ)
    (hs : C.1.2 (.inl (Fin.last na)) = .inr s) (t : Wick.FermionVertex κ)
    (ht : s.1 = t.1) (k : ℕ) (closed : Bool) :
    ctSelected C g k closed ↔ IsOnePI C ∧ κ t.1 = .gaugeCt ∧ level g t.1 = k ∧
      (tag C (.inr t)).isSome = closed := by
  refine ⟨?_, fun ⟨hc, h₁, h₂, h₃⟩ => ⟨hc, t, s, ht, hs, h₁, h₂, h₃⟩⟩
  rintro ⟨hc, u, v, hv, hv', hk, hlev, htag⟩
  have he : v = s := Sum.inr.inj (hv'.symm.trans hs)
  have hu : u = t := Subtype.ext (hv.symm.trans ((congrArg Sigma.fst he).trans ht))
  subst u
  exact ⟨hc, hk, hlev, htag⟩

private theorem gaugeCt_level_range {K : ℕ} (g : Grading κ) (t : Fin N)
    (hk : κ t = .gaugeCt) (hg : gradedOrder κ g = K) :
    level g t < (K - 1) / 2 := by
  have hn : κ t ≠ .gauge := by simp [hk]
  have h₁ : 3 ≤ ∑ t, (κ t).order := by
    have h := Finset.single_le_sum (f := fun t => (κ t).order)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    simpa only [hk, Wick.VertexKind.order] using h
  have h₂ : 2 * level g t ≤ ∑ u : CtVertex κ, 2 * g u := by
    rw [level, dite_eq_right hn]
    exact Finset.single_le_sum (f := fun u : CtVertex κ => 2 * g u)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨t, hn⟩ : CtVertex κ))
  unfold gradedOrder at hg
  omega

private theorem point_partition (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (rep : F → F) (K : ℕ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4)
    (hB : Blocks Φ rep) (hD : BlockedBelow D rep (K / 2))
    (hU : Unshifted P Φ nf (na + 1) K po pi (Fin.snoc q 0))
    (hm : ∑ i, po i = ∑ i, pi i + ∑ j, q j)
    (C : Contraction nf (na + 1) κ) (g : Grading κ) (hg : gradedOrder κ g = K) :
    let V := limitValue P Φ D C g po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)
    (if IsOnePI C then V else 0) =
      (if IsOnePI C ∧ markedKind C .gauge true then V else 0) +
      (if IsOnePI C ∧ markedKind C .gauge false then V else 0) +
      ∑ k ∈ Finset.range ((K - 1) / 2),
        ((if ctSelected C g k true then V else 0) +
          (if ctSelected C g k false then V else 0)) := by
  dsimp only
  by_cases hc : IsOnePI C
  · have hs' : ∃ s : Wick.PhotonSlot κ, C.1.2 (.inl (Fin.last na)) = .inr s := by
      cases he : C.1.2 (.inl (Fin.last na)) with
      | inl j => exact (hc.1.2 _ _ he).elim
      | inr s => exact ⟨s, rfl⟩
    obtain ⟨s, hs⟩ := hs'
    cases hk : κ s.1 with
    | gauge =>
      let t : Wick.FermionVertex κ := ⟨s.1, by simp [hk]⟩
      simp only [hc, true_and, markedKind_at s hs t rfl, ctSelected_at g s hs t rfl]
      have ht : κ t.1 = .gauge := hk
      rw [ht]
      cases htag : (tag C (.inr t)).isSome <;>
        simp
    | gaugeCt =>
      let t : Wick.FermionVertex κ := ⟨s.1, by simp [hk]⟩
      simp only [hc, true_and, markedKind_at s hs t rfl, ctSelected_at g s hs t rfl]
      have ht : κ t.1 = .gaugeCt := hk
      rw [ht]
      have hr := gaugeCt_level_range g t.1 ht hg
      cases htag : (tag C (.inr t)).isSome <;>
        simp [Finset.sum_ite_eq, Finset.mem_range, hr]
    | fermionCt =>
      have hi := s.2.isLt
      simp [hk, Wick.VertexKind.photonSlots] at hi
    | photonCt =>
      have hzero := photonCt_probe_limit P Φ D C g po pi q a b (Fin.snoc μ ν) hB
        (hD.blocked (by omega)) hc hm ⟨0, hU C g hc hg⟩ s hs hk
      simp [hzero]
  · simp [hc, ctSelected]

/-- The full zero-transfer Wick sum is the ordinary marked sum and the sum over
the levels of the marked gauge counterterm, split into open paths and closed cycles.
Photon counterterms at the probe contribute zero. -/
theorem probe_partition : ProbePartition (F := F) (nf := nf) (na := na) := by
  intro P Φ D rep K po pi q a b μ ν hB hD hU hm
  let V : WickVal nf (na + 1) := fun C g =>
    limitValue P Φ D C g po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)
  change weightedSum nf (na + 1) K (fun C _ => IsOnePI C) V =
    weightedSum nf (na + 1) K (fun C _ => IsOnePI C ∧ markedKind C .gauge true) V +
    weightedSum nf (na + 1) K (fun C _ => IsOnePI C ∧ markedKind C .gauge false) V +
    ∑ k ∈ Finset.range ((K - 1) / 2),
      (weightedSum nf (na + 1) K (fun C g => ctSelected C g k true) V +
        weightedSum nf (na + 1) K (fun C g => ctSelected C g k false) V)
  simp only [weightedSum_to_W]
  simp_rw [← W_add, ← W_sum]
  rw [← W_add]
  apply W_congr
  intro N κ C g hg
  simpa only [sel, V] using point_partition P Φ D rep K po pi q a b μ ν hB hD hU hm C g hg

end

end QED.Textbook.Insertion

end
